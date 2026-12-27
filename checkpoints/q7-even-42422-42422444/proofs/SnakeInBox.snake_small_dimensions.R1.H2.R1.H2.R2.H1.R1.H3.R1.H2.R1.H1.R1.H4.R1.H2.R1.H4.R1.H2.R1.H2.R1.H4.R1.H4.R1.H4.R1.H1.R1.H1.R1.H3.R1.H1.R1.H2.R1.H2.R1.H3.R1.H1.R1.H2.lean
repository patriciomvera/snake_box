import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 131955623329876) (lf 12148121765) (lf 12148121765)) (node (lf 14161584323) (lf 131948912230472) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 909801896888844296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 1117009263874195540) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 828747003898052630) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1116998268757737479) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1026920777310076982) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8634103170363527299168) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 8191246171619522560036) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1144050654123114616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 9150639005135377612858) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9371954918371161129118) (lf 8781316786604770230280) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 999903577189777470) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 125359358771296) (lf 11745419427) (lf 11745419427)) (node (lf 97926681079912863791333380) (lf 1053967664244621384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774698310208405636) (lf 12483387450) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 98961818452020) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104460) (lf 8855491114249139077204) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122309) (lf 139647037456456) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 1144014369366655030) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9371981942711529554020) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 909828291207708714) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956079) (lf 8855392024062220468288) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181459491) (lf 6125039683181291503624) (lf 7181459491) (lf 7181459491)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 139653681234026) (lf 11879620745) (lf 11879620745)) (node (lf 47834058006599) (lf 8634031101774372962380) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192090831) (lf 675621313334919188) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1026919677798563892) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1080987063388209238) (lf 6375989319) (lf 6375989319)) (node (lf 1144050661371723958) (lf 8191210137324945391642) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10256777031044682629126) (lf 128649974693895) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 9372062982216054931510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 666609718516678668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 1071957878195994672) (lf 3195163) (lf 3195163))) (node (node (lf 15100813457) (lf 112163071557696) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866543) (lf 8855464081656258527296) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789637) (lf 7305658325498614562824) (lf 15369789637) (lf 15369789637)) (lf 3457353))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 1080958476085690412) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101424440460528091144) (lf 9150593979034708475980) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9372026984762097385646) (lf 882806691967041556) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957261) (lf 1008905281637974068) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 9150666023434607001652) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 8486511200076538052698) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310257855) (lf 101165807829024) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1515669) (lf 1053965467167572064) (lf 1515669) (lf 1515669)) (node (lf 2039993) (lf 8412634134196832010298) (lf 2039993) (lf 2039993)) (node (lf 69825498701855) (lf 828739306377019400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 108863999836230) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 15301640264) (lf 15235080355) (lf 15235080355)) (node (lf 175926222913568) (lf 1117004865827602504) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781959) (lf 891813890416492552) (lf 16577781959) (lf 16577781959)) (lf 3375445)))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 15033172054) (lf 15369281669) (lf 15369281669)) (node (lf 15235342531) (lf 1026940568519524424) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 5903624713299868942348) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 100064618266635) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 8855419056655101018196) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 8191048005539336503318) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 5771952135) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 7822338321638029361206) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 8634112177562782056544) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 11543314476) (lf 4228128799) (lf 4228128799)) (node (lf 1581237) (lf 954868679756546112) (lf 1581237) (lf 1581237)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 8781541999571487998020) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 139653010145376) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 1053968763756265544) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574823) (lf 720652911562194956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828891447050372) (lf 589835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243495) (lf 1116991671688036404) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 9372026969911710318676) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800679) (lf 8191210135125922136086) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 1026932874287022156) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578662) (lf 8855446061760190873654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672326) (lf 9150666049822886068324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 7231979454286396899370) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672815) (lf 1026926274868330560) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 7231844327605877866504) (lf 15369789603) (lf 15369789603)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 810742495758942252) (lf 1351817) (lf 1351817)) (node (lf 98531217785703672605851654) (lf 981896874993303628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 720657309608706068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8486484157588052852788) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 1053967664244621398) (lf 14966972619) (lf 14966972619)) (node (lf 25233924212) (lf 828752502127362080) (lf 25233924212) (lf 25233924212))) (node (node (lf 12282224791) (lf 136348502523990) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 8486367067296275890234) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 909820591069544490) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 8191246178216592326704) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 9371981922920320254016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808365639) (lf 8781397851398063046664) (lf 61029808365639) (lf 61029808365639)) (lf 3244363))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 8855464088253328293964) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 1071957876316946452) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 1116991672963498036) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 837769592020877366) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 9371954915616207143002) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204243140798) (lf 891800692518862880) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 9150539925943575281722) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 5534689829625983565832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440941) (lf 1071967774337515594) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 16643981384) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 1008922871206674504) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 1071957875511640072) (lf 16711999717) (lf 16711999717)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 16643981398) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1117012562409111624) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 6493920523659648335884) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217674757) (lf 123154362793995) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318390243469) (lf 819754093060210740) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 8634103163766457532500) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 828752501456273430) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 123154362794056) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 8486457137089800208438) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1531287650685304852) (lf 9150639026026098540640) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1116998268757803072) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 675614716265152520) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 1071978764487606352) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 136354743648356) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276964839618) (lf 1080992560946430024) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438291535) (lf 882806691430170636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8043735278220454035508) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1035947767908483158) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 909809593470238742) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 8855464076158700388406) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843413) (lf 9150666050922397696102) (lf 1843413) (lf 1843413)) (node (lf 3227925) (lf 882798990822244394) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293649) (lf 105565599039546) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117051) (lf 8486484164185122619456) (lf 140200686117051) (lf 140200686117051)) (node (lf 15772442819) (lf 8191075019440519381000) (lf 15772442819) (lf 15772442819)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 9150422824656682041388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126457193447558) (lf 1080976068271849548) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773485263) (lf 828753600833699860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433759) (lf 94562832187399) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 9150593965840568942644) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 1117019159478976598) (lf 16040845519) (lf 16040845519)) (node (lf 2089087) (lf 7305658338692754096160) (lf 2089087) (lf 2089087))) (node (node (lf 10805764233) (lf 1080983766665396314) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 102260353335354) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 104461457031230) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178789) (lf 999903583229689918) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 131954281152576) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588483047582) (lf 954875276826345544) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 765686708812726280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457357))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 8412670155297269645356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 9150621000632472748108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 882786896194338836) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715085) (lf 1080963975187660854) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 864791188845625398) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 9371981937213971415130) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 882806693040783396) (lf 3187075) (lf 3187075))) (node (node (lf 10404369013426501148682) (lf 1117018061242564708) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325099) (lf 8634058113476532584506) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195679) (lf 6493920521460625080328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 7305793463174249873470) (lf 3211569) (lf 3211569))) (node (node (lf 55528894275589) (lf 125358016593996) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194036617376) (lf 1080980466318344264) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040039) (lf 8191210127429340741640) (lf 2040039) (lf 2040039)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 126458467762266) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505183301) (lf 1053965465221333064) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857655943338) (lf 7305577262904345001996) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9887797121270329483274) (lf 11543863340) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1433647) (lf 864790089333997620) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8634112170965712289876) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 828755799991205910) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 128651921014856) (lf 14161240211) (lf 14161240211)) (node (lf 12148170917) (lf 981884780365398070) (lf 12148170917) (lf 12148170917)) (node (lf 117112149942421) (lf 9372063005305799114848) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 882796791798988838) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956091) (lf 9150503900445091135552) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 7305604282303086018568) (lf 7181475939) (lf 7181475939)) (lf 3309887))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 136354877866086) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276964839556) (lf 1144046255204073544) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110621361578709332567638062) (lf 999900281742016524) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150539922645040398388) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1144034160575987798) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 8191120065332397817882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 9150620988537844842550) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 882806693846089776) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 131953878499386) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117039) (lf 8855446067257749012544) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603345245797105732) (lf 6494001586253917896712) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 918828887084433452) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 8855419052257054507084) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017742) (lf 828759098391920660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187857) (lf 1080958477897957420) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 9150611980239078457396) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395977) (lf 1117024657037197398) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563509310) (lf 7305703374689027883040) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1515671) (lf 1026943869403299936) (lf 1515671) (lf 1515671)) (node (lf 16711622837) (lf 1080966172667084858) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 5534653800828964536328) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 107764488208452) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 14227767368) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 1026932871938015304) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 792708306576998408) (lf 15504007335) (lf 15504007335)) (lf 3244369))) (node (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 9371900847131911159852) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 981901273039814740) (lf 113813212455107) (lf 113813212455107)) (node (lf 958547) (lf 8781541973183208931348) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 105557948629003) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 8486367065097252634678) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 9150666044325327929434) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 1117021358502264843) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 8855464078357723643962) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612319) (lf 7305577260705321746440) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 891817185193279550) (lf 3375413) (lf 3375413))) (node (node (lf 12148056227) (lf 119860995244116) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 123151745466440) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 7453376393276635529224) (lf 2040049) (lf 2040049)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 136353669906516) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 136347495612488) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 999873890375827464) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 8412724198492798189612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 1144030862041071700) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 1116998270033264704) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 1080963973643829302) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 8855464099248444571744) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 1581243) (lf 9150666026733141884986) (lf 1581243) (lf 1581243)) (node (lf 1144037465621381278) (lf 5903633718300100444168) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 1071961172301447230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 126458870415456) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 1080989262411497544) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574827) (lf 675616915288408076) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918813498284261508) (lf 12885426187) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 981883680853655604) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920055308) (lf 9150639019429028773972) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147495) (lf 101165136740374) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243022085866012676) (lf 112159246434380) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 8855491123045232099428) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 101166478917674) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 12214403126) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956063) (lf 9150539929242110165056) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023779) (lf 6493974564656153624584) (lf 15504023779) (lf 15504023779)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 136355548954736) (lf 1450149) (lf 1450149)) (node (lf 56630151028807) (lf 8855392030659290234956) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090799) (lf 7305604288900155785236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 15704580202) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1080962874132316212) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 882790194729222170) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256777044239291965446) (lf 128649974693899) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 864793387868880954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 891794097932124180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7231979457584931782704) (lf 3244315) (lf 3244315))) (node (node (lf 15101075617) (lf 116561118134336) (lf 15101075617) (lf 15101075617)) (node (lf 140200551866527) (lf 9150611986836148224064) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 7453232278088559411208) (lf 15369543845) (lf 15369543845)) (lf 3490121))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 1116987273641525292) (lf 129204361715875) (lf 129204361715875)) (node (lf 1477220814650114056) (lf 9371954907919625748556) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9372022478413690945710) (lf 891813891221798932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731785) (lf 1035926879402246196) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 9372062981116543303732) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 8634085152666482901082) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773386943) (lf 855771895499833376) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319049) (lf 1053965467436007520) (lf 1319049) (lf 1319049)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 7231754255613330292744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 999907981276201030) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 15435874376) (lf 12013887651) (lf 12013887651)) (node (lf 12953575609) (lf 1144026463994478664) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 909828288926007304) (lf 15503777959) (lf 15503777959)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3342687) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 15301640278) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 1035947767908483144) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 6051198665889813790732) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 9060286475) (lf 1663115) (lf 1663115)) (node (lf 11611234469) (lf 9150638997438796218412) (lf 11611234469) (lf 11611234469)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 828750302432985110) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 9060401224) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 8412634131997808754742) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 8855473106447699329120) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 119858310889516) (lf 6375612447) (lf 6375612447)) (node (lf 1581229) (lf 105558888218688) (lf 1581229) (lf 1581229)) (node (lf 193520556818512) (lf 828744803935240200) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 909834882237677636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1080990361923141704) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897071) (lf 828753600296828940) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253969) (lf 1138760) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1144013269854912564) (lf 7449468967) (lf 7449468967)) (node (lf 13758972044) (lf 9372062998708729348180) (lf 13758972044) (lf 13758972044)) (node (lf 8523800663) (lf 882787995705966614) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 1080976069815566412) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 9150593966940080570422) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672278) (lf 9372026978707803340900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 855777393057972266) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608856825886) (lf 1053947873035206720) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772475619) (lf 7305631303900850290696) (lf 15772475619) (lf 15772475619)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 1515697) (lf 9150395803058917769260) (lf 1515697) (lf 1515697)) (node (lf 98531217821735768159698950) (lf 1008918473160179788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485287) (lf 828752501322055700) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 8855419039062914973748) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 1080989262411497558) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7305649331493499338784) (lf 2040055) (lf 2040055))) (node (node (lf 819742003734659206) (lf 136348770959446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 9150449853951027707962) (lf 12953526455) (lf 12953526455)) (node (lf 122060489244826) (lf 93466340753450) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 882809992917844030) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 125357211287616) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588751548590) (lf 9150639008433912496192) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61029808365607) (lf 828755799051681800) (lf 61029808365607) (lf 61029808365607)) (lf 3260747))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 9150503889449974857772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174317131) (lf 9150611993433217990732) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317723713584) (lf 7305766418486741418004) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 100064618528822) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 8412553067204515938358) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298487312) (lf 8855464095949909688410) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203706269886) (lf 909815091028377632) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738740763) (lf 1144037459983581280) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 9371900854828492554298) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 5903624711100845686792) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457325) (lf 122058139484240) (lf 3457325) (lf 3457325))) (node (node (lf 55528894275619) (lf 17046683720) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691389089) (lf 1026937269984591944) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 30239724199971) (lf 17046683734) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734143692867) (lf 1144034160575987784) (lf 46734143692867) (lf 46734143692867)) (node (lf 129207851638955) (lf 828743704692031500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9887652990688889487364) (lf 126452897726475) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686285) (lf 9150404814656219037748) (lf 11879686285) (lf 11879686285)) (node (lf 8634058124478159274122) (lf 8855464092651374805076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 738672807629848598) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 123154631229512) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 8855392018564662329398) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 9371999954911015813216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 1144019866924679232) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313184) (lf 5903651732698609958920) (lf 15101313184) (lf 15101313184)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 1368229) (lf 139653278580836) (lf 1368229) (lf 1368229)) (node (lf 954875284410613892) (lf 1117021358502264904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291503) (lf 891813890684928012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 385031) (lf 14228217940) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 1053962166686400598) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 828750302701420570) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670933) (lf 116557292945492) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 9150611981338590085174) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040021) (lf 9372063008604333998182) (lf 2040021) (lf 2040021)) (node (lf 3277077) (lf 891806190077001770) (lf 3277077) (lf 3277077))) (node (node (lf 1297071879269629968) (lf 12482838586) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691372719) (lf 9150566950839874437184) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 8781370829800298774536) (lf 15772442787) (lf 15772442787)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 126457663250566) (lf 1117004865827684428) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203773485231) (lf 7305658332095684329492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695903) (lf 918828891312324652) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9371954894725486215220) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434573) (lf 1144040757645852758) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438225983) (lf 747685504442744864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458903) (lf 1117012563684425818) (lf 12416458903) (lf 12416458903)) (node (lf 16711622839) (lf 981886979388538938) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 999903578733396030) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1071961177267748926) (lf 3195173) (lf 3195173))) (node (node (lf 3422871587) (lf 136352327729216) (lf 3422871587) (lf 3422871587)) (node (lf 9371806279240076607646) (lf 112155958018120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13208400238163494748198) (lf 828759097586614280) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490125))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 8486457131592242069548) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 9150639015030982262860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175186096) (lf 7453376399873705295892) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 7822284278442500816950) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 8855491117547673960538) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 9150566947541339553850) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862863) (lf 828743704423596040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244337) (lf 7453367415764194721854) (lf 3244337) (lf 3244337))) (node (node (lf 10773132750418740527108) (lf 131955086458956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 1117009263874179144) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 8781505937789120135176) (lf 16712081637) (lf 16712081637)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 131956025983066) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 1117015860944044104) (lf 55531042054213) (lf 55531042054213)) (node (lf 129207784521898) (lf 7453151215494289850380) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112709673787525) (lf 12080021515) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 9150449850652492824628) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 8855473099850629562452) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 765694405394120726) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 131950455947336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170901) (lf 1008906378532274230) (lf 12148170901) (lf 12148170901)) (node (lf 14295802005) (lf 8634112179761805312100) (lf 14295802005) (lf 14295802005)) (node (lf 3244301) (lf 891803991053746214) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 8043735284817523802176) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 139653412798566) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 1144050653250650184) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 7231979437793722482700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187979) (lf 15301927012) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 9371900851529957670964) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1026943867054456918) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 891813891624452122) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984211) (lf 1117009265149542484) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 666607519493423112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079))) (node (node (lf 12953329823) (lf 136351925076026) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 9150593972437638709312) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603345245797105700) (lf 828753600028393480) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3342663))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 954857684640268332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 9150566957436944203852) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762366017710) (lf 7305703368091958116372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 9371972909123995729972) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 1144046255204073558) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884026638398) (lf 792721500716531744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805747849) (lf 1026943869671735392) (lf 10805747849) (lf 10805747849)) (node (lf 1581241) (lf 1116994970222919738) (lf 1581241) (lf 1581241)) (node (lf 69825498701911) (lf 5903588682303826657288) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 999906881764573252) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 704584) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028256) (lf 1035940071326974024) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 8781442887394336833544) (lf 16577847527) (lf 16577847527)) (lf 3260753))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1026915279752052780) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 1008922871206690900) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 909808493958610964) (lf 974947) (lf 974947))) (node (node (lf 792721505079361672) (lf 1008911876090232839) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550840499) (lf 9150449851752004452406) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 9372026973210245202010) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 7231979450987862016036) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 1117021359777448042) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911276699) (lf 9150611983537613340730) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479630) (lf 7453151213295266594824) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391797) (lf 8191246185913173721150) (lf 3391797) (lf 3391797))) (node (node (lf 15369281699) (lf 123159530176596) (lf 15369281699) (lf 15369281699)) (node (lf 5570650179) (lf 125351037157448) (lf 5570650179) (lf 5570650179)) (node (lf 136355549855972) (lf 891787498379329544) (lf 136355549855972) (lf 136355549855972)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 139652204838996) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 139646433149000) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 5534689831825006821388) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 7305604289999667413014) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 112159246352456) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 1116992771199664182) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 9150612004428334268512) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 828759099599880230) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 102266124582956) (lf 2214846491) (lf 2214846491)) (node (lf 1532085) (lf 9372062984415078187066) (lf 1532085) (lf 1532085)) (node (lf 1144036915530023070) (lf 6051207670890045292552) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 8781650082664010203198) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 131956428636256) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 1117018059967332424) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929871) (lf 828750301761896460) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046280383705464964) (lf 12886040640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1008905279020531764) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 9371999948313946046548) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678052057092) (lf 1008918475777507404) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638307581975) (lf 9371927874227233570870) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 9150639028225121796196) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244303) (lf 999900283755282474) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148527) (lf 9371900858127027437632) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 828750301493461000) (lf 15772459235) (lf 15772459235)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 139654083887216) (lf 12416491657) (lf 12416491657)) (node (lf 56630687899719) (lf 9150539935839179931724) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735783) (lf 828750302298767380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302667) (lf 16107044875) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 1116991671688151092) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1144037459110920278) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 891797393983979546) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 131950455947350) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 7822284280641524072506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 101166210785318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 882802289357127728) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 12885606464) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551833775) (lf 9371972915721065496640) (lf 140200551833775) (lf 140200551833775)) (node (lf 125909249589412) (lf 747672310303211528) (lf 125909249589412) (lf 125909249589412)) (lf 3162443))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 1144008871808401452) (lf 129205167055019) (lf 129205167055019)) (node (lf 1477224663142154248) (lf 8486529206778466173004) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1974385) (lf 101165002522644) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 1080962875676033076) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 837769591081353270) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192721) (lf 8855446081551400173658) (lf 62128917192721) (lf 62128917192721)) (node (lf 140204243271902) (lf 7305793446681575456800) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1515681) (lf 1080987064931844192) (lf 1515681) (lf 1515681)) (node (lf 34638576050203) (lf 8412670162993851039802) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 7305541231908302716936) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 15704342600) (lf 15235113123) (lf 15235113123)) (node (lf 12953575601) (lf 116554004594760) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 101164197216264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 15435874390) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 1053962166686400584) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 6124985642184786214924) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 112159246352395) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9150666019036560490540) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 8412724220483030745172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 7305631311597431685142) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 5771952139) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9150503894947532996662) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9371981940512506298464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 1482925) (lf 1008911876090298432) (lf 1482925) (lf 1482925)) (node (lf 193520556818464) (lf 7231799291609604079624) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391803) (lf 999906875724660804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3506535) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 128658162139236) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 1117019159478976584) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574767) (lf 828759097855049740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385041) (lf 13691314252) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 9150503893848021368884) (lf 7449600047) (lf 7449600047)) (node (lf 112713499443340) (lf 1008926169741606998) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800631) (lf 891795194960723990) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 1080976070084001868) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 9372063007504822370404) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178773) (lf 8191210146121038413866) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 1116998268757917760) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 7453205256490795139080) (lf 15504007363) (lf 15504007363)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 9150404810258172526636) (lf 1450121) (lf 1450121)) (node (lf 113263053914246) (lf 1026932871938097228) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411994831) (lf 7305649324896429572116) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1117018059967332438) (lf 14966972615) (lf 14966972615)) (node (lf 2039993) (lf 738678305187987488) (lf 2039993) (lf 2039993))) (node (node (lf 10134659209) (lf 139647037456470) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 918836583665827898) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 1071950177655177258) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 126456722931776) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751548574) (lf 9150666030031676768320) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61029808136231) (lf 7231889363602151653384) (lf 61029808136231) (lf 61029808136231)) (lf 3342667))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 8043735273822407524396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 9371972922318135263308) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 855765298430066708) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 100064886964278) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 9150612001129799385178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1148553160883421374) (lf 828753601907441700) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404224882845061103626) (lf 1080989263955099748) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414162721943142426) (lf 1026922976333447226) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 6051198663690790535176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522861) (lf 130854232637520) (lf 3522861) (lf 3522861))) (node (node (lf 29140078338053) (lf 119860458373196) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691323553) (lf 1035944469373550664) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712081639) (lf 7305766411889671651336) (lf 16712081639) (lf 16712081639)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 123159932829786) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530236715075) (lf 1026943867054456904) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857656139978) (lf 7010429357724455305228) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9887797105876965343236) (lf 131950455947275) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611185293) (lf 837768491569725492) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 828753600967917590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 125353386082376) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 9150539923744552026166) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685190164) (lf 9150666047623862812768) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3326217) (lf 7231979452087373643814) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 12080185396) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 7822338327135587500096) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 828747002958528520) (lf 1859683) (lf 1859683)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 128658296356966) (lf 12416589991) (lf 12416589991)) (node (lf 1026932878448541828) (lf 1144042956669141064) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110621361578709332567834702) (lf 909828289194442764) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 385055) (lf 1106006) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1080983764853276758) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 828753601236353050) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136283269) (lf 1035944471588290644) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 9371972910223507357750) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 9150666053121420951658) (lf 2040033) (lf 2040033)) (node (lf 3162391) (lf 999892582073499690) (lf 3162391) (lf 3162391))) (node (node (lf 1297089471455674384) (lf 119859250413626) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 106115691372703) (lf 8412724209487914467392) (lf 106115691372703) (lf 106115691372703)) (node (lf 8634112179769926238370) (lf 828752500516749320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 7822284272944942678060) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177349128326) (lf 1144026463994560588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 747678907372978196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 954857688331354156) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 1117021358502264918) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640414) (lf 828755800662294560) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1319063) (lf 1144034161448697946) (lf 1319063) (lf 1319063)) (node (lf 12953526453) (lf 1008908577555415098) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 1071961172771455038) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 891820490707484740) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 139650862661696) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 981896874993221704) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 7231916385199915925512) (lf 16040911075) (lf 16040911075)) (lf 3178833))) (node (node (node (lf 1188989885118226438) (lf 3473789) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974965) (lf 891794095449096212) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 8265006136212335362102) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 9150639022727563657306) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 101166076264484) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 1117019160754192486) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824107) (lf 8412724206189379584058) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862815) (lf 7010429355525432049672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260721) (lf 882809985938522174) (lf 3260721) (lf 3260721))) (node (node (lf 10773348923200854310916) (lf 136353133035596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294659) (lf 1144030862041055304) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 882780299124572168) (lf 1974501) (lf 1974501)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 136354072559706) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042086981) (lf 1144037459110920264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071985919098699946) (lf 666609716033650700) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 12214951990) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 918833285130944564) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 792716003158392854) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 131950724382792) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 1026920777310191670) (lf 12148056213) (lf 12148056213)) (node (lf 117112082825364) (lf 8855473108646722584676) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260685) (lf 8191246172719034187814) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 8486457142587358347328) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024067) (lf 693629114774667272) (lf 6913024067) (lf 6913024067)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 131957099724906) (lf 1368201) (lf 1368201)) (node (lf 47833655337027) (lf 8412670172889455689804) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192090855) (lf 882782498147827724) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 15301640203) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 981883680853770292) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1035951066443415638) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 101165405175834) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447049751) (lf 123154362794070) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371999931821271629878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 720650715021967368) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 101166881570864) (lf 3293463) (lf 3293463))) (node (node (lf 15100813471) (lf 139650460008506) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309471) (lf 8486529200181396406336) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604253569890156580) (lf 7010510420318724866056) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408201))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 94563771940908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9371927886321861476428) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855513644349823500462) (lf 792714903646765076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 8855473082258443518004) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1144050653250650198) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310388959) (lf 882806692772347936) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319061) (lf 1035951068658057312) (lf 1319061) (lf 1319061)) (node (lf 16711688377) (lf 1144016568389795898) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 6124949611188743929864) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 1071964475802632260) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 14630469704) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 1053954470104891464) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911047) (lf 855785093397463048) (lf 16040911047) (lf 16040911047)) (lf 3293521))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 1116987273641639980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 1026937269984608340) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 999880487445594132) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 1008911878707740736) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 918834384642572342) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9372063002007264231514) (lf 5839151123) (lf 5839151123)) (node (lf 3326211) (lf 855774094523088932) (lf 3326211) (lf 3326211))) (node (node (lf 981886983952621706) (lf 1117024658043895920) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911211163) (lf 9371972912422530613306) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 666607517010395144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 8781541996272953114686) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 126450683002952) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 8191246156226359771144) (lf 1925227) (lf 1925227)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 14630469718) (lf 15369412773) (lf 15369412773)) (node (lf 14161600707) (lf 1008926169741606984) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 5682263784414951669772) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 11879686315) (lf 8855464070661142249516) (lf 11879686315) (lf 11879686315)) (node (lf 129207314800843) (lf 8486484175180238897236) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651122103079349665842) (lf 693636811356061718) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 116557292929096) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1144014369366540342) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 9371972933313251541088) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 105564659515436) (lf 2214846487) (lf 2214846487)) (node (lf 1532077) (lf 918839882200711232) (lf 1532077) (lf 1532077)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 891820483728162884) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 136354475212896) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 1144039658134208584) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929839) (lf 7305631306099873546252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918828891648401546) (lf 1105992) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468971) (lf 1026919677798449204) (lf 7449468971) (lf 7449468971)) (node (lf 13758972100) (lf 9150666041026793046100) (lf 13758972100) (lf 13758972100)) (node (lf 8121147447) (lf 1071957876451164182) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 1008918476045942860) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 8412724203990356328502) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9371999957110039068772) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 1071957877793341482) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 981890277923536960) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 7010483398720960593928) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 139654620758136) (lf 1515685) (lf 1515685)) (node (lf 98530627489893313900199942) (lf 9371900864724097204300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735759) (lf 7305631310497920057364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433739) (lf 16643981319) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 8412697181293080428596) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 1035953265466703958) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 8191264180520473935898) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282159251) (lf 136347495612423) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 8412580091001303466042) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 855777395541000234) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 891809488611885104) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079184) (lf 119859653066816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833759) (lf 8855473088855513284672) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 8191102041038283653128) (lf 1892455) (lf 1892455)) (lf 3195211))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 7822338316140471222316) (lf 129205167022243) (lf 129205167022243)) (node (lf 1477224663142137864) (lf 8634103159368411021388) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856716849) (lf 999900282278887444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1116991672695062580) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 7822257256844736544822) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204243271870) (lf 882793493264105504) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 828750302433935496) (lf 1117015861950873696) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 8855392020763685584954) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 630578719991365640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 111063023091786) (lf 3391789) (lf 3391789))) (node (node (lf 8338730055520019054755) (lf 16107044936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575585) (lf 981901273039798344) (lf 12953575585) (lf 12953575585)) (node (lf 16175128805) (lf 999900281473581064) (lf 16175128805) (lf 16175128805)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 16107044950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1080983764853276744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 6272559594774731063308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217707533) (lf 9060401163) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234445) (lf 9372062976718496792620) (lf 11611234445) (lf 11611234445)) (node (lf 8634058124478226456714) (lf 8486529211176512684116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 720658409120333846) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 119856096297032) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 954863182332723254) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531287650685304900) (lf 8855491120846208843872) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227913) (lf 101166210482214) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 128654404042796) (lf 4228112411) (lf 4228112411)) (node (lf 105565599989932) (lf 1026926274868215872) (lf 105565599989932) (lf 105565599989932)) (node (lf 193520556703776) (lf 7305586267904576503816) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440955) (lf 999910174259544138) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 131956697071716) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 1144040757645852744) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 855785093665898508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 13691347020) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 954862082821095476) (lf 11879702699) (lf 11879702699)) (node (lf 13758922892) (lf 1026940568519524438) (lf 13758922892) (lf 13758922892)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925125) (lf 1117004865827602439) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 8634103147273783115830) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950549) (lf 9150639029324633423974) (lf 16711950549) (lf 16711950549)) (node (lf 3195157) (lf 8781505956480817807402) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251522628260181950494) (lf 8412697187890150195264) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 720650712538939400) (lf 15504007331) (lf 15504007331)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 1515657) (lf 7822257251347178405932) (lf 1515657) (lf 1515657)) (node (lf 1035941177349128326) (lf 1053954470104973388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994799) (lf 738671708118220820) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 17046790270) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 8486511179185817124916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 1144039658134208598) (lf 16040714439) (lf 16040714439)) (node (lf 3113076) (lf 828753601639006240) (lf 3113076) (lf 3113076))) (node (node (lf 1237141) (lf 1008926172627337306) (lf 1237141) (lf 1237141)) (node (lf 1515703) (lf 954865381221662778) (lf 1515703) (lf 1515703)) (node (lf 120410617757850) (lf 12348989520) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326241) (lf 104465953325118) (lf 3326241) (lf 3326241))) (node (node (lf 6644080675) (lf 128655746220096) (lf 6644080675) (lf 6644080675)) (node (lf 9371810785588751483038) (lf 9372062987713613070400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012121219142) (lf 7305676339897124077576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440973))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 8265096202707324796972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979639883) (lf 8634112166567665778764) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723467824) (lf 7305793440084505690132) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 9150422830154240180278) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9371972930014716657754) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 855785095276511268) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 1117018060974129252) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325107) (lf 1116994970223034426) (lf 12819325107) (lf 12819325107)) (node (lf 140202833862875) (lf 6124985639985762959368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 1071978769453793374) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953460897) (lf 1053958868151468104) (lf 12953460897) (lf 12953460897)) (node (lf 1974503) (lf 855758701360300040) (lf 1974503) (lf 1974503)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 125358956118106) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 1035951066443415624) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857656139946) (lf 7231790286609372577804) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 11543085067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 9150422829054728552500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 9371972926716181774420) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 747680006884605974) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 126452897726536) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 9371900852629469298742) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916741) (lf 9372026976508780085344) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 7305793449980110340134) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 8412634137495366893632) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 7231817306008113594376) (lf 6913040483) (lf 6913040483)) (lf 3162431))) (node (node (node (lf 1089541) (lf 3506539) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 131956831289446) (lf 1450151) (lf 1450151)) (node (lf 1026937276495052932) (lf 1117024657037197384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110620845065368920025317422) (lf 101164465651724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 1138774) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8855392017465150701620) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1117012562409111638) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 1080980467862077524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 8855473083357955145782) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833492) (lf 9372063010803357253738) (lf 16644833492) (lf 16644833492)) (node (lf 3211543) (lf 8781650071668893925418) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516225552) (lf 123157785346106) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117047) (lf 8486511185782886891584) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 738665111048454152) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 9150449846254446313516) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453701) (lf 8265123241897275113548) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 8191120062033862934548) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 8855464075059188760628) (lf 12953460911) (lf 12953460911)) (node (lf 62127843434569) (lf 1144042956669141078) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884563640382) (lf 828759099197227040) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237129) (lf 1026943867054456839) (lf 1237129) (lf 1237129)) (node (lf 1515701) (lf 1026922976333332538) (lf 1515701) (lf 1515701)) (node (lf 69825498701915) (lf 5460866824533992112136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 909834889216999492) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 13690830920) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 1008918473160097864) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 7305703361494888349704) (lf 15504007367) (lf 15504007367)) (lf 3211601))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 9150539918246993887276) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 9372062994310682837068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 8191246162823429537812) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 105557948628999) (lf 11879456905) (lf 11879456905)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 9371999951612480929882) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 999900283352629284) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 1117021358502264839) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550758555) (lf 9150593969139103825978) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612367) (lf 7231790284410349322248) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 8781532989073698357310) (lf 3309873) (lf 3309873))) (node (node (lf 10773348927598900822020) (lf 14227783764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033730115) (lf 119852807929928) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 8191237149027105013768) (lf 2040037) (lf 2040037)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 139652607492186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1035953265466703944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 12482723851) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 954862082686779444) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104516) (lf 9371981933915436531796) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 136348770959432) (lf 46732801122323) (lf 46732801122323)) (node (lf 828761849185206420) (lf 1116992771199778870) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641470487) (lf 9150621013826612281444) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326221) (lf 891813892698193962) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 8634031095177303195712) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 6051252706886319079432) (lf 6913024035) (lf 6913024035)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 136355146301546) (lf 12416589989) (lf 12416589989)) (node (lf 56629748359235) (lf 8486457149184428113996) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203907735787) (lf 7305586274501646270484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1008905279020646452) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1053965465221333078) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 999900282681540634) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 126452897726550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 9150666024534118629430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 891787500862357512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 999900284157935664) (lf 3162395) (lf 3162395))) (node (node (lf 12953329809) (lf 12885491776) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866551) (lf 8634103152771341254720) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603345245796859940) (lf 7231871349203642138632) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3424585))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 981879282807144492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142154308) (lf 8412724216084984234060) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9372026984762365821102) (lf 855785094202769428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473613) (lf 98965106901044) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 9150639001836842729524) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310388927) (lf 891813892027105312) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220745) (lf 1035951068926492768) (lf 1220745) (lf 1220745)) (node (lf 16711688377) (lf 7822338323837052616762) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 6493884492663606050824) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 909835988728627270) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 15033172040) (lf 12013854883) (lf 12013854883)) (node (lf 1441187619047604256) (lf 1080976068271767624) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911015) (lf 882806691161735176) (lf 16040911015) (lf 16040911015)) (lf 3342673))) (node (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 8265123224305089069100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 1080980466318360660) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 1071938082557263892) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1080969472745799744) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 954863182198407222) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 1117024658312331376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 9371981919621785370682) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479582) (lf 8191020976244990836744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473717) (lf 8191264200311683235902) (lf 3473717) (lf 3473717))) (node (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 128649974693960) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 8781541966586139164680) (lf 61030076801099) (lf 61030076801099)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p32686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2825c2a320951f1e43587c6a0f3022415780d6891f022c247407380ba02e439088690e1601cc00390d285c70b8c06b47b5817241e40a0472581721c84392886910b21c2c3da90f1088d124e0458492a1e7117427350eb831e01fc87550f1801201ca877c3d7137d43b61929062a1d7041c192909ca1d300e404b50e7846e19ca871c4b300ba0fe487150e580ba438e22d8448a1c31f54274472b8e5602e286fc0b90e4221a43858072a1bb01740a050db8c0211da86cc39303653f262c48fc8a1af1c3c3ec436786ce3ef286ac7210171434e827821a909f21c44278686a19b017486650d18e1e1dca867c0e300eb017403a50cd807a01ba865c0e3053a418a864c05d2089431e1eb82d0a0fb1624276506380ba41f4404875f0432004c0039062a0fb0174389873d20f941de83b821c875b1b4c1d650c58e721d0a834c019017241a437950c3834e0cf23d6c8590f591eee3cd87baa0e741cc05c47238e4602e2835c365017241ac0b64fc9817213b47e487208e5f00ec02e80e300e21cbc09150c1a13e06ca85fc05d01b6024c03890bd8e1e1c6a85dc107027d096e1b2825aa17313e42aa853ea16f0acc1e750b58102096a859c39907b11e36438878ca16301740718187036604fc857c7390e9542063ef879b0e3d0a4604280f305224202856c85f0f411bee37d87dea157202437c46c58d8a21be367885d10e221ba3fcc8710ff1217e430885e8e531ca405c4ff38fe6205c44247e390e21f8a3cec2f106251d863b08ff305991e2e1ec879d0f1542a617883118d3a0c42853c6ab0ab61b62852c6970d421b12397c72f10d61c3251dc0ef1475428e4348760a143020405c907720951d6e42c875aa13f1d2c387c8590e1d425e0309096a13b017c05c90790289426e3b782d0a13321f43c55097807601ba38cc86b0e31411e82382ce9f7b1a1c3678fbd1099425681786d8a0331a5c80c50939f562062848c5bb20af1a1c82b8818a11f3f942dd508180a202823acc08100c20744840825d0eb21d8e4358762a0ef41dc3ad508d80c24202845c185211302e404a90738e4221a438b4a3b810a012c05047578c4628ea37fc7bb0df702e437f872a8de31d5c3af86f10df61c2c3dc9072a10f1c9405c5073a0e601ca842c0b908921c94841c8590f6942060e8821aa0ff041c83a507d80de001409f477181260b3438c886b0ee141ee83c80b8a0eb41d405c473990b21ce283cc73920ef216439250758e4e3fbc09f47778df61dda839c0090891410e04290428e6b21a439a507180be00f4071904580de02e4822870a8e8b20ec3a2505fa0be1d5a837c18d027d41b643487568e8321ac3a047b190d21ec2835c74120d321ac391506787da0f3a832c747036905f6043817c8e771cec41d875ca0c704fc03790618e6a417e434870aa0bb06cc091905b8e924166435872ea0af21f4426504d811241327efc08b1fbd415637d875ea0a71664302902da05a20ba828c87f106321c4418504f8ebe02e437d8728a09b0ae41364181810e0602825c1d1043106060888180a0930b34823c0b90ede41164348720a087013c05048478cd61c163828846a0831a8438486d6a07f40bc36b4fad810e06021e6c6a11f590f2e1e680d1079540f606983cea0071914373478989be400a383c7070f11408e811878a83c3077c0f08694a07740ac2c5487ba0521c2643d870910b61b0a80cd02f203140e635186c2a0331a8436c4fc3a0321e2a3bdc8710ef51c0e42f87030f420f62439c8731f8540de34d84f10a2140d635784450a5140ce0d583cf206303542c1502f90f640b6384886d90da1b3a815c701101d1e76384879ca0531ab436c478390fa1e0a3f2c7e50e06409e43986cea04b21ec811c87d0ef13f8e189877d8d9e3f8c3be502187b6407e3cf87018e0221bc367485190a21a1a80ec8610fc9406e35a86e68fef21f43fb501990fa216a80bc6870ff6218442850158a521f843f6c87d0fd9404e8078694a02321843be500f805e00c42da500d857209a2805c2b704d5402621484a6a00f120c25350058daa19a443d887d1081400e36190018b163ffe42f886110213ff6356839f06513fee34d84f10a1d0a2e0eb828b04d115fe202857e9ff3022c263840509253fde1678ff58eae3fce434876e9fe302fc061857c8f2f21a43cb444d80d611327f7c83b0e753fb62eb85e10d293fae06480cf00693fa634c8fe78b7e3f96367881d1fc7218443941db83b2076c34a4fe180d6131c2264fdf8992124a7eec4d101ad3f6e08785089fb3067c2be4fd7896613aa400c86910013f5605e80cb038d3f4e06881c69fa30fbc7e7c0f905d53f362738fcb8f623f2643487d49f8f1ad435d85fa9f8b0ad4330457f8116131c245444f80d60ff4227457b8afe034c2bd420d8d9e0f6443788710f3d07fe10681ff00693f0e34b86ce9f8311b47dfc53d0d9e1fdc7dec87d10d93eee15d826c9f7307741344fb788da18227dac6970d8a16ec7d9c85d103721c440d4fb184fa3ebe367876b109221d22a0c46d0a813eb636286d710b63eae43e887a8d8f1a5c35286c69f5304640bd4fa78d2e1a9c3634fa58a02140c01a4fa38d2e1b1c33f83109f430b243374f9f85ea0e4c1b44f9d83ba0adc1154f9b8aaa3e6627c853c9f2f0b2413e46c38d2e1b0a7cac4db09be31827c9c44508bd) (ReplayFast.packedGroup 6 0x1fec42f86c2a357166430547b980c21ee48419055210e003c10d51a9810612fc3e251a7810a03c406b51a590562132760c05301453aa6247849307fe12ba741ce83031a3aa2741d1a51d06065476051a58326063c0cb8e889d5306440c78ea8a34716ac30a51a1807e11648cfc44921eb43d4038519d8096028a8cdc02502f546660d0811102f1465e2a28fa8a32b19c417550c187ae0624860519383260c9409f51918216463e0cc8178a31b0384022849d012d462e0bc817d023215228c4c75f043544462d99110a30f14e42be51858b6a1a528c1c6bd0dc9102620484070d2941ae04082a520d546063b1825ea0bf417c10d517f864a03fc825873b027d45f68698432a2f7191c372517989e614f28bbc1cb219a417c10c4f69897212d47b48f5f0bba11528bac4b70f89410e0799042a2e7019c0d380d6a2e300e422e849d00e245be85e8094a2db1944372429385260282832c73520c945ae31f8618a213019c884516981b600e40375167854e421a8b2c1ab0791458e1b2818f02d945860d58fdca2bf198432f915d8b56186a8adc3f5088d456632080d6a2af00c42265155836a025438c8748a2a7434c21b514189a245028a8c33906661a527eec2c11fb9453e2668452a29b169430d514b8126048c8a4c7310e35451e84f81b4a28b0ff48a1c4cd08994506371912ea26744cc091513f85e20da289ec49d012944ee25584328f271e4c3ff853ca2734264436513787fa113289ac033086944ce39a872ca2631f1483250e18f8a4382897c2c10cc144b61e9838307a143160a090c502dd44ae4048638a23f447c1e451298efa0c4237bc1250e661bda893c0e504ee00e4049512586c605b2891c1db041d44863878070a23f0b04372511d87ea112288dc6e305820f4288cd04b0e7641ba88bc5c3086d442e3f98852a1fb1fdc29e50f386c60f541e450eb8e1e01d2874c70f00dd43960c2803b218143762e190db87fa10da86ac3290e021e123b0c08104ea07343b050d38806100434a50cb84e60282863c06f20c241ba85dc051217542fe40a858a8ee3037c021827b0ee1422e24f83438fa6215a19dc33b0d1a0d0a05cc0ed01711d8614d87608ee301f43b849b180fa26c283ec06121a541de0309076a0e30374845487d81da43f237fc4bb0dfd1bc603186f090f3061c838425b8102096a43bc0e721e521d625b907c90e30a7c863486b8106436a434c2a921d51cbe080872e90c301f485f4859830e442a428c18721b921260c390ca907f12d4872483d80fa43a23acc2a30eb101be02e806e80e3017403845bd8d3216f20b6c07f02d908660308218812f01f404b425d810209720b7c07f02dd05ce03f81728893018c224409380fa024a239c08308e5111e03184468897018c225417180fe05c210fc061043d0876030821c828b017c0a2414180be05020a1c05f028504fe02f813e88e3020c2384475810611d204ac07d0129026603e80989077137424f43158d3a0c52189c69d06250c5e34e83168a2b1a6c28a45138d36144a288c69b0a21097e040825e88ef020c23b46c98d2e1b22287c69b0a1d16fe34c85be8b731a642dc45bb8d3216ea414c86110a1207643088288fe321843f847bf90c21efa3c3c8610f0d205e430881c8ecf21c43b346f590b21bd2398c8590e611f1643490d48ddf21a437747a790d21f123d2c7a70f491e563d387948f031e9c3c0476d8f4e1db240ac81710291ffe40b87fe8fe7205c3f947e9902e1fa23e9c8170fa51f0e40b87c2906b212441a482b909220aa3e8c8490fa11f0642487c0903f212440f46fd90fa1bf2417c87d105d209643e88248f371e6c41f480b8f36202a3efc79b0fbd1ebe3cd87ae9013202441e475590121d52403c83b100d1d3641d874c8de721ac37947ab90d61eaa3a9c86b0ea51b3e43c86ce90af21dc367485590ea1b3a343c8570d0d214e42a8686909b214c34346fd909a1a1a00cc6fd00311be637c80188def1bdc00c46f58dea0062379c6f300311bbe3778018a183038c02e90c0a0970184825506f820e017c8375113830a444a3cec69d0f39402e044900aa01b0224806428b81120a2a245c08b091502a604280a8814b0214052448d81161232248c08b092108ae034822a84e302241384269811209a2135c08904d509b6044826c9f7302247dc426f811209ba0a5c0670295028e04280a28143021405040a7810a029a7d4c0871f5105ee043817a82f3021c0bc417f810e05fa228c06b08a1114e03584529fc310147f04f9d80d23e723b0c76104b944562d3840ea1834304037511380fe04040b651118b6200d23b5c8490ed5425e0729096a17703c4042829501411c860c78061064a42ea05cc0b9096e162439088690e8e1f540dc82c909d511560358454a21f16440cf8582a21b18fc375479990121e623e6c79b0f991cfe434873ea09f413c10f50ab80fa037c13d804301251d7e00c90ab0ebd442e07f813ea213066c06b5107828e046a7ddc0891f75441615d8662a207159c355903e8437018410d40b981da12dc05c47278e4e02e24d8d073012d267e4cf839f1361440616b80d6a1ff0b6406b473390761cca87ec45b21f7199c27450f987ae06ca87bc081213943d63d8870a8dff017404186ff21c543c61a7833ca15f42bc0dc50db87f2436a659ccf719c6156c6595077a0ee)) (q (ReplayFast.packedGroup 6 0x6c97685f912524bbe2fb8436925301946f2806b1ec2033c0668f5908b2241c2f885f7122e24a42e690070cba3db2976c0691e1d4bae35785971f794ba64af91d4a5cf1abc8859034901b40d42c587ed10194b9638887b708b6111c0048070a5c70a7483e46f18de2086a970c1cb25bf0aac10d52dd89ce448689087d8a5b71eb43e452d9899e115296bced108b63b4a96ac0c301824b4e3718662a5a31294967c3ff09154b3607c83ed0b22071a965c10102dd4b2635e86e6a58f0a8406f9086a58b14ec0b952b7810201fc6e8837d1b394ab62068694a55702f405d83ff00ae00d2901c115029543160c68107218918de3cd8636a3f34ab431b515d89961834206848c8f2716ac33f867d2346185c23482530f260da23fecfb7106a1ff282fcea9095540e60b4836aa007217440d85b89f6719147c3c6bb0dc93b0e20d8e3d8b3216e271cc6bd076e1ba24b5c4190b71258e0ce922c92bf106c8f9495b8d0214342de4955890612b24a8c49f0fa620824a7c8550fa2128a41dc599240618121a1c34310752476310859b0c09244e02980a8921f022c044915c91db1a7495548d99e063c343008f1291af205c42248d58b3216ec469d1f91045233e82f8070914340e47d9921080f7228403d853511da233203dc8ed00f6233245bc6b10b363ef2459c6bb200522be34f889d87221b9a44cc69b05ea0e9c93a407b80f622da12ac5970d323ef203dc89d06b6032406380c504aa15f403d86b507a622647a883a7119d226644c894f0ab6255244cc5550ac625aa03dc53300f502461fc906880f722cc942835b04aa226406480c50afa13c4457807b2552024203dc69b019203142be85550ab6243c4aa86e50c3e01ec4a884df253901ee0458085005a007433285f3086e12a403d48af810a38e40448f2504ee09e479f82431ded095644e92850116021c94f854d0a9e154c27792a904aa235c46a88d311b21a6c12bc4dd2075095645992a904aa1a6c03d8857102a162c26e88ae84ab1a6c35982f501160224489809104aa257c81a87ef109e165c2cd895b229a258a12ac08b010a00b400e85e9256d0246489869b124e105c940407b80f617e4496407b8192021403d802d003a0224043844d086602442fc891c8123105c26c8ec31d563cc47c38e3d031a041c02f825504ae10f42208091011e41a246cc5f911b146e6815858c8fcb1f9481b48ed8d2e490c8dc88eca5870e9c90a52c1883a16e2429c853257f1fa428752bd8fd2214a95dc6c3257349dc42e52b7886e12b295ac5bb2567207c3bf52b185de0c4a957c4bf0c764ab64048728a13746a484d52ab8efa42a2954c08b010a12aa953c08b010e15bc2a652a588da14f2951c4f30a214a7e0458087253d4a863c087eaa53f13fc2a745d58baa1a5294ec85525371c143345299906a1e42423c84710a94a5e42a881f0b714a5641a8606a52740b4303529190aa1c14336528f811602248b5528d8b3216ea945c6a706561b0c3838866a5130bc47f1528787264082942c02b018a052a440c82911014a0e3828854a39f473c81352818fca143a93fc63f0ce549f62ca8fbca4f7014c05252798cf61a0429452778d3a1c0293ac25924e721b484c8368a4e3078c0f28694a4df16442c1526d80c2072c377526b897e0fe42e6844aa4d3041c3da5267810612f43e252658552065c84341f3839607ca931c0f305120292930c1a306fa05e292fc5fd04d5497635486d6a4b703e492cc19d01ad495e07c9255833e035a929c4cf08a549461578285249f075c134524d833a48ca7d1cedf1e763d340ce82b307da0f223d0c3db0f3e1e843bd885f1f45492e2df92499f661b0a923c5990b79491602c915292534914482841b1251491620e84171229490e34b886f1f4d4906164820ca47f19ac3828862a387470c7d350f5a1ea111a91ec0f11c3948ee01c8499012948e629d8470a46f1d1438e8094a46b0634083816ca4670acc1e45231a1d21c6a917d0bd012548b604482b901ad48ae072806ea45303fc0838e06a44f045c7d652258de61c323dac05f0f69488e02c8034a44316b435f8694a43f0a6c0e6827504b9487633382d0a4370684088814aa40b131c902507b830e41ec0a1521983460df415c83c8a42f0df4806521584b2188c797487b874e21ea909c1ad0b1948462cb85baa41f209440c520d8b2e1bf2905c4f1241542462cb9090a417429c288901d110148260858178a40f13443305205880a1152901c5b9102e20ca900c7e50a2910e634e8854886310c40118438a3ff2154382866ea3fb014c25283ff086547ee17791f98f020c428fbc6910b8947d62ab858ca3e71f8c40d85b90d02143a8f8c4f10fc6143a8f7c4ff0a3947b603e8081238147ae436882f0c1147a6103831ea3cf0bbc1cf832aa3cb215441a860aa3c70be418f51e1885217128efc6a123bb1a5c36251db8b4a18528ecc4830a91475e3f1855b23ab203c2c54fff9ffe1b0a8e9c7e923a3219436151cfa03a14428e6c2b9079d472e33d85b8a39316a42d38034a38f13fc2a442e385aa0b8a8e2c64901ad470e85683daa3830b2413f51bf8822129a1bdc37b237b045c0bc426184c2185a8ddc69d10da0bc484c836ca3731a9436251b78fa21ff2170c2e10ce546d6178836ca3671a6443651b183ae09aa8d7c69f0d89128626e84a0a35b) (ReplayFast.packedGroup 6 0x25b472e4d3ba28e43324b9c5eb086d253603280691ade0a740eac24b1ae1074e0ea81d30df90f360328d73079a24fe0b28d6a879b01940348d6f1afe019c6b48d7300d6016c014801b030e37dc29a85311afa35dc25a845701d610dc47285c11ada072c1e68d810b9a0aac49f85e50d761afc8a48d75064a222482743cd80ca019c6be8d770a6200a400d843701d6115c25a85351ad20f3422285eb127d0f3630f806500d235bc0338d691a76016c44789490c7235d41e686e3129924fe4b98935127e148429391d30a2537de03380651ad2061c0348d6f1afe34ec1aa80cf019601ac02d884b112224f42c1857d12ce14dc22285210a4e110427f895d0a3a1aec6be80eb0d86217440d8d650d2a179417686e3109e35d40ea82a9064a413a6b2c4110b2a17042dc895886ab01942c3889506aa35f42c38d649b9f05846f04db7848e36da6b2c89506aa350e03281611bc925f63e188649257092c6ec4355925605841aa493780fe41c246dc2a921d90d5644a835500d6350c81d43559256225422c8e7125fe236c1aa88e7848e393a1aac9451cfa212c4b6838b126e0d54473496d80d2395414e80e50396019c72080cb02ca39240c38849219a43b4190870b1cda41b488d821b0b9a39fa46dc0691caa212c2db84290b86393c01e81cb11b609cc0fa87530e1a092c9158e5c91b702f400d80a51c3a236c13d89458496397246dc93711b524ae44a892b1cc924de80086c89257212c29b851b00d6225448acf6111ff11647ac48e58052006c88b48ad8196009400d9209070a04da44ac84b00d6019409d88951bc24be44568e631187146c29b48ad912a01ac09d80651ec6019c75080691e16136427084df0196047407f88ad0e161c3438987350e321ddc8c98f4d118638cc47292cd02cd23c6092850b0a6d239603580691e1602f400d8f3b053a432c16748c380ca01ac6f0803b012922b6032806b1bc200ec0374895827601ac03388ad112a3aba456c4e109b204ec191816102ca135406780cb00d622b473b857d0a72230c00a8005020e390c2a38e7308e243a43e448c380d6391c46190cd048e3932461c539030e01a40358e530196016c38587110e6a1cfc3a69193027e05bc0d98e6b0642390c1ea911b0a8e39e473982ab235122ee1c38178915b212c270813b064614dc28580ff112a01a40358f1d007604943998711219a425c780823f1e912256191884b09b2058429b845d019e032c2be88ad09fe147405e801b0852225425280a1070e4ae244ac4ab0906232445d8895118522fe342867f0a5122562cc90030d911e6e35086d48c77120c30a4639864a0aa483d432389be136409d806500d637f444a8d3f00d237040338d8f09aa138442580cf0196016c014816102ca35e46d580ff030e22fc29b857d0b0614e427f86d10a3a239483a90870e461cac19183250f8e1e6c6f686e31bfe18e431d85fd0b36085497384fb0dea11c40208df91aca129424648e580d201ac0328dc105560aa46ff86e31bd922fe032806b00ce363c0c380ff00d2370406780cd01961ed415582a305520a746ff8dcf1bda375c37183e90b020f3c29c837d218a366244ac06500d6020c03f8df91b321bde2a3919a8277137c4258457117e25f4364885d0fc604ec49b8ffb128904ee48a84d909be22fc495850b109625f422b845b00ce01940b08165128a1bdc214835b06ae092c1a788ff11ca23c409d8d8905de4a2c1eb8d82827722fc26f884b087a25f4364885d0ef604ea37bc0cf019601946fb851d09fe15f209dc4df112a016c4b68357069e239447882ef02760c4c188804703d61bda981c1cb25c54bfe4258536a5fb1a8436248bf88ae116c42580cf0196019445f8ddf1bee14dc2be84ff02c21472977c3f908e149a60c69268a337032c8cd52b9819600940bc854e917f00a400d88bf0bea10da8a4c0cd01964522909c24b0ce545261f183d0917f115c26c88be92df1a5c437c86f0d91239e46d88e703de25ba45fc84b119222b4364842910ba22ec40d85ef123222fa494d2b90d91246e0f785be922b115c22d84d509b2138406580bd00d2019c032805b004a006c6dd8d8b1bbe146c6b9888d122a246c4838383071602840bc8d611b2a010404a818d20e5246e22d845700ca377c28d84df109625f43648865102a019c032921302cd245603280671faa059a488c09522920492446c06500fa020c4468d61094a378a485c88f0f69241e155829d1bd219c46e9484b92521b34425853300d60194014801b120e378497792f8920f0194014801b08b6115c97e4905a5f2378247fc8fd09be23fa425c6cb0d9a24a44888533120e242c97f882110962444014801b0be217e42fb891b086e137448a8904a6034894038519f802e001c8cf52ff80ce01943f48815206e163408e81ad02cd248601f807108421eac38649198b2e16e248bc4f12069245648a80cf019601a40328917242207a412882c30cd6187c31486211242246437290070af94bf69778dde9aef01ac6bb845b08ba39ba6bbc06b00ca35e422b8d76a5f706b48dc52f988b611747aa4217a19a1c2c10b87c4a3430fd48d052f791a6484297ad0d1059d4bce3d5841ea00b1aa439dc6292009051610f873b02894bc67b185cd1edd4bb636c90bf1109221e1ec87a5110d24a629983611ed6033c065857d0052))) (q (q (ReplayFast.packedGroup 6 0x5840b28dab030e03fc0a087390e9637ec07581b51adf162444a4d6d817a006c14680a09ad702040e886f29ad3010469fc0dd012925f60208124927f032c012837302f10586032806b1bc2059405c806500d637840b085871b5637ec488c0eb00ca01ac0338d8f030e03fc0348dc1019a032c02d81b50e961d2439c874110b2464c1908ded07c60f241b1837322263662292c04101ba24420eac74b0369074e347851c82c301940358de106c201940358dfb017237840338d8f02ca36ac0ea8589112212dc28f852501d6061c07f80691b8234fc08e853712ce058420880490d86216c0e9893f0a3a1a3c4be85fb0b8e092c9718dd692fb091c2e2493f9122016c332893f0bea256249fc419082a13ac3ef801883ab01ac03280b9023a033c0658dfd109622542be853712ce13fc352851d08220586361897d08c502e60ea80b900d6019449f80b903aa0582473c06b00ca36a46d784571b5505860b088e69ac7115c6e2496d9ace115c6b1494d9baa115c6ec49458496368a49fcdf71bc1245603380651b1a115c6c848e780ca35dc6be41f781c61bea0eac1f708ba07540358f6102c239d237dd14700dd138e385806e86ab09ec04b41f783aa02e40358f5502c239ba0eac0b908b2116c738816108b602e40358914817300a400d81d50866146c05c81f706aa019c032853102ca138c6b48d6b1afe35f2271c06900ce116c7208e551b9e25120eac1f702c20752221c06900ca37140758da083ab075405c835500ce110c2918e40888707541aa80b9098207dc034806709c6390472a8195088638742528e7b04963974041805b1b95110e24a894501b600e40348e5500b6110c47344e380ca35f20eac355017213040fb806700ca116c6b4852312da24fc0328d6f0b8635b44a680671ad2065424a805b09c615ac07681d48ad71bec27544e389c615aa6b7c07d0106355c2528d7a8ad701940348d6f039625340338d69032a016c395880b0ad641f43688665019e033403285c70c5219846c0496d8172116c0fb8065129a1b341aa80671ad2148c0ca80691ade1254260896d1af2199427185fb0b8e091c3dc8d6d0896072c008907c9af301944a680671ad20654067805b02ca35ac07584eb0faa200493387c50ace35ec03e853925a2355a4b6c1f70172019422d8355127f162449f40b983ee0d540358e491cea02e42c481651c8d02e603580651af239ac36680671c7e065425b80e700d2394c02d8029003602e472790870e561c3c3ad87df12da10d424a84eb0cca17ec2e382470436072c726496d8b86396a05cc06b00ca35e473584b700ce38fc014801b02ca391c05c843512da170c44888791c9902e603580671c7e01946bc8e6b032a039c2a9805b092a02e470c84a51ce6152493384ff0e16239472dd0cd1c9902e603580671c7e01946bc8e6b032a12dc073805b00fa00e44d880b91cb539b60e582189cd701a40358e53053a396e1258e5a9c9f033c035807d010638649688e729c9305840fb4e4384b23e7a6ffc6290b9d37e6314839f24b935d64be845e83ef01ac03281f70a3635cc731845b1cc907de032835500d2019c02d81f7098235d47328de51d463c3c0ca852311ca057477a8ee1007a038c037870b0f621cd40a18851001a005410b844a9aeb0d540fb80650aa6116c6b9815d1b4a16242c9806500ce35d46c541f780d6398c7b0815d00ca01ac6f081f71dbd373e260805b032a148c4478dcb81ca0a743e287b50e1600140374d7f8b1235d6291893c9ae3074483e4d43a56616fa4b0c2a32119230e05e801b0145110e14e81cb04f626c404b84430e3622b63ad821a879b153c2c2435591860f34032835502c2379a1aac3cd06aa230c4b080cd017a01a403380650b22350c0b085311b76362c6d288ad1b2a041c6b882ab05460aa414e8de91b9637746e9828707ca46526b8c45700ca377c014801b0866125444680691b7623946da81cb01d6019c6c58187096a1ed4222907c9a870f344618d4292c30194461806b1b9e0f32461c3cd11861174208896091870d541e6806b00d2019c02d88c30b2235c407181610a6235d445681f71ec23a8c75e8f0f00fe041c4728ef5007a072c866870b0e6a1bbc21e885083ef00a400d84370b6e038c0358069004a116c78588e51de600f40e590cd0e1a1d4c0fb830d026d35d697c8f589ae301ac0b08ee108b63b7a69dcee508b63b9a461c06b118605847b148c388b605847b5435586aa34ec4618d7112b9230e42583cd11860f3469d8d7500ca35fc6fbcddf08ae37926bfc161079935d6014801b1aea146c4b94d7588b6258603581611229119e208806b00d22174431881b0f82359423385e50d2a191432582ed12ca258442784db0b32249421489589ae3111449e4d3b9ae20f3469d806b02c24be448a4d71879a01ac0328dce9a770f3428d92fe879b0d54035802900360f3473a8d771a7635c4492843509b635d26b8c355079a01ac0328d791cea398c3668d3b12ce224422e80e71aee01a4729805b1afe10a449e8d7112b135fe36685369aeb17d44b24d3b879a01ac0328d791cea039c6bb8e7700ce38fc1aa85911c8e061c29888e51a7639326b8c6a50d86217442d881b0fda49e429485bd09f613f401e81cb244a43324b6cd770052006c2988432879b0f3422d8e7d08b63994473835b0496) (ReplayFast.packedGroup 6 0x367422b8d969093049c0fb884900ca05844a6829d0276059447380e9030e02e407f805b11121104471813b02ca07dc473806502c2049c4a680e9030e12d445888c30371238e032805b1bea0fd402486f3039636da220c73708821c8a461c06503ee0584093894d0276059447383d707aa212414e80e9030e02e44618457116237ac0da818701fe019402d874b11121ce4040807f10b237346cb88df86424862461c16511ce0f5c424829d01d21b340c380ff00ca016c6fa8def0092230c44481b50b0e0dba461c3d5019a032c03292b7069e0f221b7c0ff06dd22263a587470e721f14220c4410281212603480651ac636fa1b7c8490e4507de09380b9027605940fb888906dd223629c847091131b34071803b01fe01bc3868849a0b223c21b7c45908b600ec07f806b00d2016c69d8ed3109238a403e80db048e3b340e5836f219a10f491248499092091c766484980d23b4c01d805b0396230c252824b1dd63b6c04183f9244a425a1b7c1cb00fa036c866870b0e6a41b49368141087e02d410d41f78b0e116c0b2836f049607da3aac933088a24d237dc8df088a238a0fbc03b03ee3b6a1b7c35b0a62059412380e5007601bc385906d0e6a03fc034836f08b6116478c8ee71dfe0a743aa436f81fe039401d806f0e161cd4836858700d601a4014801b086e17041b786fb25ad0dbe072845b053a464c2c9888906de0c8442491771d99222622d8ee31dfa1d5642881cb088a086a1b7c0cd019600a401283d1079215bc370836f07df142434a4327870e02820b0c24b0277049c05c806700ca05846c580ff1bca12d409d81950a460c9c6e9875511de1254446806502c202e40338d8b01fe379409384b508ae377c09d81950a460c9c6e988890e6e1c646bb80691b76033405e805b11d623946da81cb0de60fe46f184a507de358407080970f6a09cc48382ea91d701940338d8b00d236ec06580bd0a62071c1f6833b1bba0c9447548ef80ca058405c80671b1603fc6f28127096a115c6ef813b032a148c1938dd31aee00a400d843307de14c47ea488d82c201940938de508ae377c03e888d1ac21254461432780ca019c6c580691b760a74076890a827735dc0b08065024e379422b8ddf00d236ec03580671bce164409d884b12ce0c9c477833b072240644b486e30dc237a41a085cd0d2217944ae43279096259c0328de700ce362c0348dbb00d60c941938ddd20321b0c4b4885d0dc61b8440d8de90b9a25746b285e4911335dc0b08065024e379422b8ddf0172019c6c580ff00d236ec03591931bba0f7c6f385910276212c4b3901912d21b8c3708de90b9a25742f286911aca0d0440f88ef10c60c9c3614755808e090c6da4293808201f407f81871a7e037438d87170e721bd43e28213027d05860b080e5024e116c79e816101b6049c22d80bd00360a4c71b47218eaa07d20b0c0b9007601bc38681610e4202e4093845b00ce3a8c07f90590e3200ec014801b111210cc461850b12fa38da444c495094a025471b47218172049c22d80671d4603fc0348f0f0e1a1c2c01d805b0052006c7b3808307f249b46b58ef51e46170c21a8d6d0955138e0c581b487bf0654291814082c3049c22d88fe824f01ac0b08d7b024e4be47b04127817201ac6bd816100763d8407384e31af6058405c806700d63a8407f87211ec2039c09385911ec6065425b83df072206b439a873f027e0c844448fa306c624fc91a8eba911301ac0348f0b00ca016c01382c3053a23f2093c1611af601ac05c80671d423d8407380ff00d23c2c032805b004e049c7b18195096e0f7c4448f3b053a425c38588fd8f8a020403e807f1e3e38cc75d8251051a485a444cd7b02c202e4033806b1d4203fc3908f6101ce049c7b18195096e0f7c06580bd07da071a3d0c5f70a6d0f7e033806b1d4201a4785805b06763d341548325111241d2093cd7b00d61c840338ea11ec201a47858553109622544b3812707be0e44192833b11dd0f7e0358f3b035a3d341f688fd07be42b4364412782c202e4033806b1af63a8401d87211ec2154c44a884b12ce039c07f80691e1606b406780cb00ca0b0c14e90970e161c3438982510e6a41643bb81e911ca464c2858f4d024e49bc3d086e3243a3d926bdc1650e4135e613d8092916b065409f43e185920f82390c06b0e423b7c45a824b1db135be28584329223064c46d48b581721c840b0806b00ce3a3407f80691da2425c386875320b21c6401d81250a163ba4034806b1da2039405e80290036117469d88e5086610dc76584950b6e072c04a81f52196389a458c5871add1c8639085930aa614c429a88b1116a232427886a511c314a43f991d08e4335dc48881610172038c01d80cd019601ac034806700b601bc38587350e7e238478d8ead1d8a216491a90e50e420c841b183d507923de2470c1610172038c01d806f0e161cfc03580671ade0d6c1ab834f06c223f447088ef12ce0bbc6bc8e8525160614080839302d935e6071803b0df7061c37d4d7781720474033806502cd244605c8911030e0584071803b019601ac034802503ee35bc78d817906ee0dcc7998f79054643b20fbc18703ed244603580671d5a22e66b788b89177032c05e8025003622ec050416180d6019405c8de102ca36ac0b08dfb0b0e24420b0c06500d6019c6c780b91bc2)) (q (ReplayFast.packedGroup 6 0xe7c81449498356446a42cc05f10b120f606d883c91cf0ae44734945834a465a49ec2b71f7124e67998f3108b2374249ac051041d24ce247848d09fe0ffc28e492b8b9a1bc2492c07f010246d2491c0c1018609ac019848c922b1344485c2bb01ad241e2cd91e491fb13742c548ef9f5e47b2140c1ef050123ae35291dc84ff3ebc13f48e586020cf2471c8170b7522ee1d886e691730edc96448b181e2028244ac0e50de122463498340911f4184038488980764302425c4cb0576184432e46f1a33e1bc22c0c4d103561b8c2c0484980aa04da3aac6af0d4a1aac69947518e1230bc3108c348e1318a43118c288df731bc20c8c288def327420e8c70827700e409d465b80ca03bc7ee465983960aa410c463981de4672221c4ff0a9511060d29208887b1a54869836f8b5e00d20fbc6a103ed0c8e1fb849708e10a4e2ee92d883eb0774805413b81b648bc0374127879e460c1e440cf8992151c2c040cd8b62120430a40bd807648aa05cc65901aa196a034c28900b7014c05040278d46009a014c2ef1f79009e2cb90030d85006e2e692de803304ec00d816500ce019400c81270172009c6c188b91b21009e0b280670076116c1238e931d1e038c866870b0e1a1c64191906d00ce01a474b81cb053a086c21f8d791c4622ec743807f020249b200dc019004e04ec09382930172019c0328029003605942988d83086e10cc47285b7092a361402d824b1b11016e032806700d2361c0e58047053a02f483680cf00b502f6032806700d2361c0e58047017a006c38b87511a7e07d48658d5880b7016c836821b0b8e11143aa888f0dde0d5c08f86fa804f049c00c829300ce04ec05c80cd00d200a400d80270076116c74b81651d1e038c2988437086623942db84951d26072c866870b0e1a1e9c38c87531a7e07d47118273049647f474e8eb104ea12ec1fc847324be3a6a191c24b1d390a4e033891508b2116c755421389e6143a0fbc7090da905860209154819f10fc10d40198172049c09d816503ee10f4424821300320384046807d096a019412581610a620a4c4778da3019e065447541618052006c89d40cf8172049c09d81f7109210f4109853106460dba00cc127017204ec0fb8849087a084c0b2806900ca00642218da11b8635744588083019e092c6dc40cf80ca01a40b28da1030e03fc06790650281033e032806902ca368406680cb0a46371c220829f054236f46e486e311c60f8c1e740198172049c09d81f7109210f4109816501fe019402d81610a62033c6d6801901060fe4472824b088a367c6d1804703960a748c440cf909200a400d81610a6210cc05c8127027607dc21e82130956161c03280cf0c72020c03f88bb1b3518e60758441830e03fc02d88fc819f049c05c80ff027607dc424843d042612d40b085350052006c2988433019e149c07581870b0e104414e82ab0882119e3a781b48883049c07584950b0e12d43ef84eb088224e433591f11085110691f86c2819f03ac0c3858700b6223c4a481410e7218e43da874b053a06e438186c8803300a400d8433092a12d407f80cf019a019402d8dad01060fe4472824b1b3e368c02381cb01da0a7400c87b50f761f340ca819324d6112c2398db11b4e36cc2e385fd25a5058609380b9027607dc424843d042612d40b280ff00ca05846d6808306de225427081950a461ed414e894486df212409d816503ee049c36685370a2e019469e80cf019624f44b384450a46149c29086c312ba36c42c186bb08cd0a4e014801b092a136426d86f70869058605c8127027607dc424843d042600a400d88b1127a111429185270a422574425853702c2125426d84350bce25920b0c127017204ec0fb8849087a084c458884b12ce1b0c43387a50a2e257444880eb030e12d420880ff00b62494804895902c20dbc149930324950dbe42589670d861a5c03282a9053a0aac80c8ddb12d2176c233429381d6061c25a888920ea06e419283d88427059407f806900ca016c014801b088201f40208e011b8a36bc25d83f9030e037414984950866142c2988533024a0dbc39687350dde084c42c4893a056163a149c04100fa03fc0c380dd052634fa220c16500ca36bc6b3892b030e019470084bb010601a46e280ff00b603a414e88c31112148c70184410b0e06d2220c0cf019615f442585370a2e22ec2a7443d909207dc09d81650172049c06780bd00ca00a400d843d086610d4245850b0a62224c22080a31acd224e0938893124a248c29188949127136426d86f7927a259422285e712b91106020853901fe36bc0c381250e5a1cd439f83df02de380c2a38d9c887b058437b42938e361c6439c8441028202dc21e82928def212425281f70276059409380650052006c37b807d1ace356c45888910a6210dc44784450bd6224a37bc849094a12540fb813b02ca049c05c8065120e36bc6d18d5b096a03b44758195031a36c437b8d9291d7010403280691b420a7402d89b104f623aa483c849094a12540fb80b901fe049c034806500b6061c4778d671aba357c07588b1053a23f644481b491e3151c0bd48ef830e07dc05c80ff024e01a4032805b008203746b491550e3222c42208dc5053a3762475c2471b3d239e1b8828a91c702f400d83269187061c07487b4909307dc0938065109201f403f896d1176) (q (ReplayFast.packedGroup 6 0x411a92fc41d08362f7a8dbd1b7093d43f687e88189047208c40d87a510860f6492f866aa5bb359495c857ca41b20a48134d0b9a16483468b4fb583de3ed2414c2ef0d6620a296bc4dd11254b4e2ab855b19694b3631186daa58f1a6438052c58b32181a95fc1ef11a91a0e34e81ef204e404440b83110d0616ea3d1c2c91f421e8c1ec508da11a406a95dc4df25d136be26f895f1b5d4a5642a859925294ae680d84d11ac94ade264857ca56b3f9492352b3899639e424952ad8a26371471e512983de44a2758ceb1204d4a8620e8eeaa5371a647145291883a084c945cdc50b7d4a2620e8f32a5031a6c8e75197a32e153a3d1c7050f4549ce30f85531d3549be268857ca4cb0b24932526b8d761b9a932d249041a497e30f83912035497623484a6a4b7162c26f8c74a37f11a48df48478592211a924c2c92521475e8eb8ffaa22f137488b523f8ab636aa91ac4dd09b22fc2917c55307223592915c6231b9d48963548bfca43b18848454841904a2102906c6211a1948260618582a3f7132424651f1882e3fea8f6c61f0dc9479634686e6a3ab00840198432a3a7173497151d189e23aba8e1c5a903f617128dac46d09b237428cfc48f233b13242658e9aa337166c3108606a32f13242c14d859b0a20428c4c46d21c9460e1778fe286130c1c1848034a2ff16a40f3517785920f628b8c2af04d5452635286a7163544f606a857ca0b7049482d81b48a8321b43fb8540a2770ffc2464dd18aaa37447cd507f80be41fa88dc4dd09b2303a85fc8570ab642fa88bc4d914c143fe2ad86ab21db40bc36a473b8ab61aac39d50e589b23e3a865c6a52575221e44386d6a18b218c26d929aa183188c302867b0dad423630f866aa1170b243354e8589ba47fa6bcc3ff09212cf629487f10ff5290635086a71679263e33f88d2914317e474289991d0a29042fa8387147e3ecc516898f114228d2520ce85147e3a146bc8a40a0f70b641284f0188323c027f1c69d1fc541c634c8e729d0b17e4742506b873e429a832c68d22f541862cd8d1ea0a32c8c5d9839f19f9413e0f78e708b5f1afc2d78694a05b158c2ab8cc2a05713642c550298d421a9465c501f947612ba805c67b23b9400e26c908a9fbb404440b83151fba16f2800c4110a393a162fa838712de267434e8e849fff25bc5184225844a16bc0f34fdd8822047428e443d8d7e10f27eac4ff00b23f0e02a851c9ce31a747384fb9873e083273ac62f1cea414492e4fb5a02239f2381c7030d853ebe80090a49f470c041c04f8da49238f27a4c4f919013cce7998e3c9e7f106c7618f33a57e2082798c4f31e3b13c465b4f1b83de3fa278cc41d08362f72780c4d91f193bfe20d8eae9d0b264c7428a309dfb016421b4eeb89e63aba774c41d23e539be1148e6e9dcf205c9084e5d9cba2082772c55b0da93b8e0ba83c30a963b6e34586e8914307bc4504ed985de1ac437e4ed183de1a84766c6c310ba1dec18886831f69367640a87f30fd21aac278855b1b393b2e35f83409b7b13c46de92b09d8b17bc51c4eb1902e3b0a757c69b25013ab617386729d570ba487f4e9d83de166c74b4e9b8d6a1b9274bd2b51cf93a4e0f782ef11a93a3e34e8e849d1b187c3394e8780a202a2742c1ef1c5139fe0f78e7d85de0c4273cc40b255939de0b4854a9ceb166c31786049ce7166494b4e71a3f61b3a737c6bf11c939ae26290469cbb1fa428a4e5b8ab6406272ac40d0b69394e0f483109c9f141c0bb854a9c9b0efc35e86e89c9310747fd4e478ab646e2720c405098e123271fc39f212938a62cc908e9c4f0b043394e238d6e1792701c6a716413806355856321290f4606983d09bff3ffc2c64dfd86960cea6fdc6970d322b626fbc393238537d615c8ddb83460f3a6ebc2f125d537563578fbc9ba31fe48ea4dcf8d5a0e7c36b4dcd881a124a6e5d023227d372634e92889b8f0e648528fc3227d37163f488209b83132c15d8dc09b871aec2f24dc184e200cc2494dbf834204440bd4dbda54214426dcc5eb147136de33d86c29b67165c94b4db1906236be42186689b5b1b346d24dab8d5218a436a4da9994218a464c4da79e7a3b5c2c48f3e9b47188c3178c2a9a17188c3178d0a9b43188c3178c9a9b3f155c2ad8c789b3b143c29484570b15366e35a917a997b158c65e4d9981da43826cbc4cb0ce50f7680f83dc9b2746d481190a89b23188464f4d8f888a173a6c6c6af0df9362631181f69b0f0e645bd4d858fe214a26c1c41b1ff51c263848c309b031f0c42b47e58d361f926bfc6af241935f617892729af71664427420b841617126bcc69d25f935de34b869b157135b6314925c8407080c2e248a78d2e229a362c6a30d890c5e3be8316914f40b448e40198032229a6b5c33b0d81359e0ee82b704e1359635a86e89ac7042c09b4d5f8d3216648f24d5d8576197a6adc0e725b921ee356887a9ab306a40a54d3f831e41aa69ec0e91af1058606e81609a771aa46ff4c6f81ce4b92617c07d258d25f6076921c92db01849324969832645fa43ec4b910f91bfe07386fe8cb7021432d435580860d524b3c191258907ce01e81f292cb038489e495d8566496a4acc0e122e1096e152825a90eb03ac43a487181d221c2435c4bb10d5218601c8860864712cc19140cf834a033a478c1a511e101a60798068929b) (ReplayFast.packedGroup 6 0x4f6c2a4543193a227546b689cca85f0224045914c841710bc10541fd8b5207f48f0542d851228eaa15c4cb225d50a685e883ca84f11a498c5425871601eaa11c5471fb1415e82b85b8a84307bc97b541f83160582a0ec22b04a131be0738c6ea83712646ad5419883239caa0bc6bf06895056178836d84b20db2a09c5ab0c2d50462d5864b0c2d503e1c9820c8817102c2a18492a81b1a647f24f8b877e39ba220c54f0882152244ec61f113916b60f785ac892317f423684911f15502e30f929ca26b008489a540981ca4332a03c04f0151501632588b8a70f13449c354038c963a6aa00c4d10992468a21ecb4b087906de2c481b6a7ff0174072829b0e4d1dc61eb829f0ee1434686890cca6e34ef41db92c907e206fc8e24ff38d563fcc36c505b81fe061c82d52db87ee11cc96d84208097012c9b850fd89e6166420e85b908da43f280acffb09e240529fac3a705ea0da2952c4f925494d7e26893f4a66716ac9af4bc98216043c2a5463d8c7a468a5a4c68b26652be65e48b49074e2be2495c4c312554ff612c8b4d08da2d4a9fdc0db00e14fe60c480eb0e55430605c865d09a21ba2817c2bb04e11b5e36b88350c0a430433b902e8daf220c42a86750dad1e2e7cf83930f154fde01e8070a7eb0b0432f47758e9a1dd29f9c02d08694fc6083816ea7df49c413453ed8992151c96753eb83460df48c553e989924b3a9f3c53902f54f962018434a7c7170c9e353e1a4e24032868d0d105994f7e1fc84bb0891480e0d49202a7bb05e49ecc01f27b14f6e0d28178865f0cdc19783f0a7b300c421a50af830e42bc09f53d781020a6c13a9048a7ab010c04a47af8f5e1c7a9e9c01127a3005c83e51fb87fe47ea9e7c4c50972162a27dc7390dea13ec0a053cd8906153a9e5c56f0a953b3664b85311a0d16b6766867b0b594bd607292f500e14f2625984e8a78f016410753c58d32477433d908ea7871a3c2a5854f081a47ea440c8810db14f06264848aa77f136c20c88d78cd2235c2dc51a5a34a173a9dec1bb076a0fc29ddc82b110535d66ba86c28753065c1d493b6a12735b48499210a77307b485453b781da12dc8244db19b6218129dac05926a54a5634c9294912b0a7444a50fb81da43ea833c19d20cd437e02e90dea76712ec1fc844684db04040c2816e83cb09b413481e50c294ec608888f0a75f18446ae53ad8b4a185a9d5c63f0c2d4ea63f187bca74f0d3c19d44fd81fe13f429553a59ea617347a653a38c2212329d0c1ef24214e7e178836aa73b187c2e7539b89e214a284fc0e30366427c03853998d224e5e34483408dfb0bc437e53959b7617346f053938a4600123afc1cb0ebe196269ec0411a7925f6150897c9b8318446e0465b8356196a1aac0df06a937ee34e8dfa80531a74014421780c2085a957c083255d41d602f9074a32b0ad48ca4f6989663da287ac187028131be22e803f00e10016637845b1fde214400a800521e9480634d9200a7231ad437282c11ac9195e35d86570dcd4e3e02b8432a71b15d42c941c5838a4e129c5c6970d89471632391c4a71311ec2a45387856a495a9c2c3bb0772035a9c1c56f0b254e0606080c30cbd4dfe30b893d0bc94df6042808b09594dee043808b0a9d4de690284a6a6ef051c1a05375844e376a9b9c68b0d1a046a9b8c0ef01492a561cc8a94a6df1a44344833ea6db03142c14bcf83560f3a5c2cb85179d4dae99b8672a6d30be491053678c86185a13ec25904f939d62368e74a6cb111466e5363885212ba9b0c4270a0214729afc63d0c2d4d4e0459352855f0abc136535d8b0615329adc2af056a185a9acc2af04d14d5e12c836892cb01144b2535583463eb298bccb7262e33529a9c3ff00694d4606a8268828303fc0a04adf95be292a9a7c40b09154d368168cb70ab6339a988c0bf262135de34e8d76a67b0b043315269a67a2a3a8f3c6ad23cd3d1e2919268970b2e141c98b409e8b0e641ed4dd99bb23d1422c8f469e3b3d2478e8c8aa6971afc5a5869495f74cb457d4ae587322b929a4cb770ab62dba9a3c03b00e14d166ac8166a6870bc493a53418682045434a533f818202fc1e74adf952e096456f533d9a6e09645c2533b8c36190c134533985fa0bfc01a4b4b86062d2a99bc0c10186198a5a5c30500692bee5a583a715f5367e1a09337067931ee6cf8c7aa66f0ae40d383cea66b051c19d53338d260cf2574c399073e2ba2998cf9f16d132165b98f9f164531ee63d856319094cbe360869495e72d141d38af2a65b0e7c1cc8aeea65716040d4833aa65304340878694a6271a849895327873235b2992c4db23fd4c8e26f911b17a93aa61cf90409a871414246447989563aa423c8fde8623350c188532184f604ea2b5c6670ad54c7e1118340a63b125c6ad531b87fa114298cc5990c094c5e2368c52a61b10749864d8f8c42363a98ad08109d5221e1648886a6271aac3568b1ea623030c2c2530f873e40bc6b6530d88362f82985c41d08362f52984c69903de423a7a4c4f31e914c1e3108e28a60b166c30352ff88fe00d2894c6992371263e34c91288b5b263c2dd436f8b5a0dba2d7c5af00694bf6211851c9fe73fcc29548d391a6491a8f6c55323d94bae0fc820500694ba62599068a5cb42042734e298d321c044368e29108620bc335827525894b7e07686670542))))) (q (q (q (ReplayFast.packedGroup 6 0x63407e806520e90b4685782d10bc63832168c1591c0a00c416881952286387a168c1591c0a3f241928e1500ca42bc2e391570642384c1688e1107d238744348d711c1e4864703807f20fa072c4738e0a85a300c414980652926455c85785c71ae2383c0ac8e051f920c9470a8321115a361c168807f07aa518a456ce210cce3872168d4931b0e0b4400788ad0ee5455e01884b1089942be01884509f9300c42289157099a387c0ac8e050962065470e886900ca131c70d808300be1ca482a85c70bc608747064d4180e2001c10c49678e861d6c0e8892b864a0862122d4930b9a4c0c122432d9c36171c90242dfa8da24ac6ab42858c1a152c2494235a302386208ac8691c3902de9e8844a80cb0a6405b8e21005e019408a85df0455045603282351c220a7c19640b7a9160192059c9671c3502c622d948e815b0e1c0fa838080cb383415482a31c2a383c1b88e0d053a3844039802b053202c40328d5705523854012895d1c12035c70e82a31c1e0aac71080b7015a00c40178271201a0b7c1e491cd060a1b8c447864b1c3e045496c8e0527263862058ce0d1c3a0a8c707829d1c220aa470a82ab1c4202b414c80fd005e01cc2688e1f016202cc1e99067079e09c419083051c120f541f4860f0b124d0419c90af1c0902ce1518e0f05520dc470a40b1855638842658e1b099e38641fc84d11c3e0a8c707829d1c220aa470a80b301620a6407e802f0ca209ac138828506c60df47058e070396259c3a186f5007a523a447c6df0c1e1a52378c195031638140a9c1531c11066e0c58fc880e7523c0398e1d03363864069845d291101ce70e80730966386c0cd946680e7523c70e886904763834039807f0006003470381a10346381470a888f232501ce9148e091c3a21a4378823b1c1a060c6a0949500e6387c154829d0b1201d4388874d041a06e2a3bc7df09cd48a670e88690de208ec7068183049e06640ce8d571c0e385403f82a900e521a6073948e8de3171c0cd8e1901a6114a0cdc23b1c1a21a470281a71c2a0aa470e819b1c1203ac9148d5708b612d437885cd1c4238744348e050336382407584b50342381c03f81830476383403081a71c2a0aa43e287d50352387c2c492291aae116c27384951f921994393880701a603442e386610da215a429c853b1c36437c967803f1c2d48a64349476a2b7115c8ad48699c3a12d411d8e0d030621a470480eb2932148c70f81ab034a3854703922905520c9403f9074a93338744348e09096a03ac002948e90d3387425a823b1c1a093c0cc819f033a355c7038e1f1c2a039c2918868a92f49c41385495847638340c181a90356381446d8e14a9270394a475491a26e3862196c32d1c29523e1278d56a91b130c25f8e191fc2386a11cc2391aad522e1508ff4846b08d47095489a26e385aa43c0e721bd52160d3814a845f00f41175483827e061c0b28e08a9030d3c709510981f2442284ec4b307ee11ca7fac2371c2108e611c8e12843f38441258e12828b0b0414984cf005a035a009c19300be0c940a29087213a1d6c009821e828b0034007814492c3199c0768299057a0ae47068e0f28c2382c4b08ff528d536663338d98a1e70fa44a450d1853609d486890f3216951ce29194729f9312dc7e443cd83561b8c30883cc845f384c1178e0a848b0914705406580ca03dc06b547f83120a7c3e2547d81020a94843415382a6384aa3dc4b5096612e470c8e1b1c4251e62ee9204a447434c911547782ae3812a3ad46d1c2203b401e80710e161ec45bf8e2109a2132c70f8e1b2766148c0aa8e04a47b03d491e8d5728da00f4a37547382963812a38c013043151be0738070a8db116c0b18d56a8d709d4167440b8992102aa34c149067d0cb61968e12a8cf3f8470c4d71810235c2a32ce0f28c748647035461978a517e07682ab08b624aa9d8c2750eb1460625a8e1c9b0f0a7483e930303a2382c4738e0e978b355c122c2451c25233e001800f119d0f9e24a83e71c2a063c0c98e07276238121f3c4c9015602d40c186e322824cf41f383cf0cca17f4308836309d2383c8c087d6968f2d1c7094b85845e384a5bfce11054203b422d892b16fb383411dc23b1c2505660ac8e12968f2d1c0a98e08968f061490d8e06849f093c70945d58bb6175259dc0a1095d2bee6c38bc2804f2bec59a8af9004e2e1257ccaf916fe0e4c59d4b35966a2f141c98b7c95f72bec576802715ef2bac57b83a7168d2bae1cf839915d52bb657c839f07322bb2a2ecafb170939eea2e8e7b09363872a2ec49d092e386a890c0e722424f2237bc6f71a3d516e07f9074a8b315cc8bd5457809e04daa2ac057026d4f2624b93c8a8a74204274545187fe10da592cb210aaa2c92a27c015088d2b961cf8ae4a89b2c5c5b58393174948963559224a67f0dcc99f50d9820e1c6c38b871d0e721cfc3a6906f21b205b2a25c5350af551260108033086d511e17a839324e9511626e858e8f170b243c5544388524df2a20c55520754d7606480c50116021c9ae50538d32414a048c4bb012150fe34e820c80f7031c062807b07913e8e0448087077e3e8aa1ec3a7212950ee04580890c3550e628d8436a6db03249b6542587065092185c03300620c2a97fc4ff0a3a04c4220812b25fd074e21481d323c150de3528f8ca86b00c428294338a9e) (ReplayFast.packedGroup 6 0x9160c98e0506422d1a11fc6250f8908e614d946a846b116ca3741df88ba39ec89083f728de188438587a708e504661509086822b12d422b911c8163386470680b11c160454710945f291d02c614e806310d212c4004807328c2388426584d11c36387c04183f901621bc439487c5210e41543859083088e51cc1908d411789045614e82c30996386c2688e1f0162020c43484b1049e355c01e947521be062c70440b7869e0fc2059c1df066a08aa032c5a50b8900ae9308e06804b0ff414940178316499a009c8db1c1900261688e192302387400980b71c4208fc08a811902b2381403280fd001238240c387b4801304541688e19049e51b46ab80090f761c5403a400985a238640048e0d28da00ac01280b71c4208d470f93871c22093c6ab88950b8e0564702806500be04640098115047e1c9426880b31c0e00c49d984471c36005c2a383e7091502de70e82d11c32002470685cd022a04640ac8e0500ca02dc0c38e09049e0b7a009c119001238341688e1902b238140328115047238842e680131c2a0acc70889611c3908e608c80091c1a0564702806501fa0b0415d8e151c1e064c19290f6823304541688e1902b238140048e0d046a387c0598e0701fa04640c38193027a382470a824f0b220f8c6ab825f1c42386c2e683f91c3a20fc3db8fef2906384a08cc0091c1a0b4470c82b11c2a046415982b9058238447078e21010207448e94119823208fc11c8e2082330564702811906420ac470a82d11c32017c03290870e1e09140048e0d0166381c0ac8e0500be01940178d7120fa383c0e5837d242e4864705925104e60f548248e10848b111403a948e82330564702806501fa04641228e21047e41d2158c2d11c32056470280091c1a017c032832502320914710823f210e1c3c3ad82b1088a19646a08bc51c150ac6032800920ee3832122c119001238341688e1900ca173483b823985a238640048e0d0b9a187c11a8e1f0166381c0188025005601cc04080831182383c70d84c90a8e124c06b93110c26370a08cc0091c1a08d470f80b31c0e0b4470c803100e6035408c80810106383c70d82bb0a8e124c71085850c2617346e188c08233002470681591c0a017c03290870eb6046471082bb2096383a08cc2d11c3201942e6821c801308d470f8009056e383c15f8e21010201941588e1129260564702805f057a38540c9872b0f9a08e43e2874701aa01cc08c8e0907ae064c2be8587037108e60598e0705a2386429c854710d6386a08cc009056e383c040806505623844a4981591c0a017c15e8e1503261cac3e682bf1c42035411a8e1f0166381c1688e190b22097c7ec8e1b0a7221aa004c23905a238640ac8e051c3a08d470f81150166381c03280fd005e091400481870326382470a859107c6388408c857b02ee419c5bf4119846a387c0598e070232045c01786e10d2a1764a40822a87c71344371910e84bf1324a11424585a2386422d82351c3e02cc703803100e6020c0018e1b00e213242a3848b0e2a15f424a87df0b0e139a004c05f20ea1cac86483210f76002411585c7107d08d65be8115046908fe0598e07006200bc04080831c1e08fc70d423582b238140ca82d11c32148c0598e0700ca00c401780b70b9a388411a80810106383c70d82bb047f132c308827102ee124a11ac1591c0a01940ca82d11c32148c07e87b4816f1ee49e9844a81670b4470c81591c0a017c032807f031a08ec70683e31c2202cca4985c7046a387c29184c10e561eec05b423585a238648c0823f1c4208d470a86e300560f8c7088245004a01cca49825f01ae0564702818d00fe017c03280fd0e461d04456832107a60d8c0b98539262122b603f823b1c1a0564702818d07c63844a4980b30b8e019483b423587c6384411d8e0d02b23814192823487c708fc710823b1c1a0564702818d00fe0b4470c806501fa045470e84b51c263d1c83a8e1f06420c948798e1484bf08fc71081591c0a063403f82d11c32017c03284b1099613443958e1b1c3e38743dd825e816708fc71081591c0a063403f82d11c32017c0328e112926259c39587bb0166132c2688e1b1c3e387412fc3f90a4602c422340b39c22524c0ac8e05031a019403f805f12ce1cac40587230ec608ec70688ad1c260c9470a8321048a08fc71080731292387c0598e0f225a08ec70681d105a238640ac8e050a460634032803100e61b442b685390a76386c24985fd04be0d8c1f183c881670b4470c81591c0a01cc11f8e211c2209144568321047638341928e151c26252470f85230056009406b9493031a019403f805f12ce1cac40587230e8203f401880b30da215b429c853b1c36184424940b380e64cdc1e9861106c602ca4a4c3e31291259e0ac8e050476383445683251c2a0c847088245047e38841688e1900e6130470f86e3225922b67088235a92622b41688234848b524c11f8e21047638340ac8e05031a0b4470c806501fa00c403980d505820aec70a8e0f064a0d944b388ad02e6130425d85391c3e386c24986530b0908fe08a82d11c32130c11d8e0d02b238140c6807f00be01943949055047e3844122801b1aae42be0039044847f0564702823b1c1a384c1688e1909860634032807f00be1ca482a85cd047e4b847054fc98dc64c426c3c3d5129122b60ac8e0500fe)) (q (ReplayFast.packedGroup 6 0xe49fd50678566419a856c4cb275d41f61a693bc830306840c050038d36400a429c69b10a5418e25c92de9ed312c47b448298d3a20a2771c5791dc5301e5fb8c130ab6301a824cfe10955242e30a861b099e242a822c0f11d8109162a38244a04b03740da4ff58e721d6ca3891929fb3014c1ff84a508690eb615683ac9e8f151c7ef4f45857618448d848918d162242482c9051ec13bbe34486910e4918de2cb86368cf71a5c81391dd102e19ec4b54db79b6e25aa748cf45215a429273dd25d0a793886163862b0cd5387e2ad92ec9c3b18a494e4e1b8ab650f2702c57722f518de7028ffa8b1b05a42a7455fa14a219440a901903ee0ab47d7855f0b1a18dc9fc4e19888a405270bce051b05385611382290cb936fe19e833f1b7e02b2709cfe1094d38462d191e09c1f08a46fe4e0d87323802705c1a302f9382634c85971fca25aa703c053116138166e285b89ae30f149644d578b2e173a23cc09d08f13506218843700a612aa698cd411a6218bc69a4d418c4618a46974d339a6634e43108d369a771a6434d8bea99c3165c6d593bb1a75316630d861518870aec330422f8c5208ba5e2c05728712e4e2088c53085238f46664b8585e20c525bfc2bd04550f7634d83dd245e46e25bec2f5109d1ebe022841f0f5e02525a3c1530d1e4f324b3c62f26092586888861a92bf3bb477783251d21255692f8bf10832310a002c4b5000925460c381b48d0f165c357868686230bc4188494989fe120c220851c8abf13542af8fae823316940a9806512aa075c028828d0231195635d85730caa1b9249fc409089924ae15e916491bf015c8a948db80a6454a46bc63f1171233e35d86e8915b447c3744895834e0af41e4488b87260e9c5c94879897a48e2048c083012121ae0ce81c701820f22434c0bb018a071a428c259233513de303929906d113d634e84df0836257c6d78fe91d5e224c8ff880f279e07ac0f884f509ee06c40d782c720d116be17c93690b5d042e085817a8f73042c0cc817a8ebf013c051472588121142378c5331a31196620c859912a225aa312d3390d29184e991911b18b117769a68d188bb300cc134826f05760332227c5b302a5112e02280dd246e05ba1f5c57b035622ca1f4c4dd0cd10f9e31f86e687c739f48128dce8757190c8ac434988561472196c2f906920b7e097831e85a319f48e742b78116132492a42b19962156c670425f99ca4b4c67d424f8062122a122c1a5256d08ee2d585a50bf508be2cb88d6843f11b48db92a4843b476c9f2861484370a8c6b842178c4219a20efc7310249074612c93f482b306ac2c141538906186a08cc0a10182401c13540af8d221a2419e4075896e065c3e2407385824962033c0e9023100ae07f83250ebd004e0759174801f014c9a9400d81721984265861a8013129493d400796fa384c003829d04963842003c00728f63872003cb7d001a0564702800701b203041278d57001201cc0338e0b039601d438590a320da08641908e13001e38448688e0f00260fac704887900fe00aa009c24f1aae01cc0338e0b0396001c06c80c1001a01d4385906d04320c84851800f1c224344707821b02b238140099219042e0634703407580ce382c1278d57007a001c06c806e80cf091c709401382b2381400380d9049e355c040807f015e383c70388df20c5003e00681591c0a001c06c824f1aae03e4704818720c6384c19083e9001e020403f9464801f0564702800701f238240c38e1d01b2030c1278d5700ba1f14822870b007e01d470b845b292100360ac8e05000e03641278d571c2a064c0098ff5000e03641278d5702b2381470a81930026093c6ab822f02b2381470a8193049e355c02e800701b2411470a81591c0a000c007800d1c16019c385906d12562e147064067800e0364127806f1aad00360418e1b02b2381470a8007001a382411d8e0d064a1964836870b247a519a006c24f1aae01fc70380831c3600340ac8e050326001c06c800900e60f5c866870b0e2205e447887970e6a1d341b18e1f10a206e42ad83aa800f019c70c81d1000e13343788e1e800f019c70c821f047638340e880071c0a064c70a8073031a381c043806b032a387c8b08e211c3a199c9168e0f053a524c12287130eee51ac70982471c15001e70e815300ce3864035821f0476383414e824f1aae0024039814b06420914385906d2096086410e8e0f000e171c0449205089e035c70d8e170576077c71042459c3a019c70c824f1aae31bca4441d19c3a054c0338e19043e08ec706829d049e355ca4981d11c2e00fc22e90df119e020c19641d180ce38641fe80671c3211340338e19098e386c04184510b8e054c10f823b1c1a0a741278d5729260174857907c82a7523471080671c3202c62ee925280cf387421d821f0476383414e824f1aae524c039945f0162116c25a8e2102a6383c04482bb01ae019c70281d1111609120e8c193056238520a9c23b1c1a093c6ab821f28be388421d80b103a23854160825f056238148b980871c0e06140a942b1858201cc0c68e07010e24fc06b425f8476383404084b5049e355c22d821f053a524c122c05d04bd074611d8e0d03a2020425a824f1aae116c10f829d29260174122825f8f8a097a122c24f1aae116c10f823b1c1a0a74a498245043241b412fc70b00e9) (q (ReplayFast.packedGroup 6 0xc24170884f0692082c2cc8c688abf05cc298853300d61134064914322b219640fb821f09f21a9412f869708a23f8417686930a1610ec2af851d0822179c766859920ad179e349843b2012179c63188631a2d157e27c86a50d2e158c29487ef0fe61fe442788850f3617fc7cc421f84be11447f086930876087c6628bf90d42157c65d90090bce312c660886389b645d22afd0011f19087e22680c90d2610ec035855f0d4e1a845908c05169614741a4842f0822315466784d9043d157e22684cd018611441498fe10d2610ec2af8557180a14742088c5719b6179c7c68cce8abf157c60287892312336c62a86f185c21bc22afc55f0bde3624600455f8d261e248c485ef0abd1bc63498349014212aa2afcc512012147466584111f19097e22885c704be32fc5ff8cd71282250c35085570f12157a12fc43b0d4a13e412f89ed1a2507de22885c7089a12c421d81f712f2335461989771a2234dc27c85550d5614a43f787f30fe21fe444288112172429c77291f50b160ab40c780eb09be47e20fbcfe1089a13348e380c905da10ec03586c709f207dc2ee86f10d560f4c2948c610fde402468286991af507de0358fe1089a032426686c709f203542288293087615540fb83d30a521fc440888632012179c92d8be090c710ec2aa83d30d2601ac43186991bf631ac1a4933883ef1a4c35587cf18762d2c28e8349082207dc63b48638aaa13e41768693087601ac1e986030a5209c43f78309109e0d242cc8c6a8d8f471c3498cc319ba2b4c9a69009069233341848b4b0d322dbc58f9313287919667f0844d099a471c06a80c905260bb4349850b087601ac32c90090a3a0d24208830916964ce41388dfb0d8e1b644318cdd175a4d34989932d2129218e27c87cf0c062ddc2ee86f1177634141cc859911011f3e98986b316811b666fd8cd5179634dc9968e008d8f1b1c52086c310b63eac3f686d909f214a42aa85631a251b6665f8cd71756155c57486d88d8f1b1c3e788631f1a4c4c70148639752333c2ab8aeb20311f3e65d91491f191b1e6fd86a509f2180c363885d10b6213c3f6859924f2158c766460389f2155429487ef0ff2213c7cd85ff0c063cda32ccfe1089a13348e380c9087601ac43188e116e2097c8e3869323be301462a851d09b211b42088f8f093e19643e78ccf10be10bc7d38b4b16492dc621d825f17fe335c627855709b23eba470cad309f215544708c73186634dc81586ab1b092b4e98b8cdd1806314c9a690e491c315544708c77236a30ea470c4f90d560f4c2948b990fe6221436c894d07322c341808b6290c73f8422684cd238e10ec4318d11198617743788c610d560f4a431c43b10c6344c65f85630d4213e44704863889a032443191df1989218e21d86a509f2218c63189ed8ac62382431c6a50d26142c21d806b07a6158c28e90cb08222b4ca1b9339085e3b321e9c4f907a5184e60d8bf9183a30645eb86a109f2158c1e9cb3d2549097e35284f90aaa238210fc45f0f7a1f0440d88631b6d07de2aa84d9043d05ce8ac825f089a3f8426691c708a20a4c2998173182630442f791c722ca303c6c48c0c82e7097c035844d0192450c7f084cd238e114414985330a6231240b98cad19ce468c8e3869319c607dc2f38d8919c907de66f9001286d05ce29885331fc20a4c228844d019213348e3806b2286097c62486130c7a31740fb8fe1089a13348e3806b0a6214cc14980c92286097c2288c490c2618f462e90290962034c06a8693087627b428e834908220c2401a83d304e2489c07e81131d06406436182ad10c61f0422f846309c205cc75c8ec71d1202043009075074e2dc20b9c05d00fe1c8c3a0817319660d9472b4cb384da37fa4f6d1c71f5e13644f64c5da38e03543498cf5196e1aac62e8cb30692316c26c92ed1f1e180479a827104d60c041709050996733d406a80c906122d2c1e9827116e62c8c1d38f7f0c023cb262ec0c90d263e4426c8c5b06920c245a583d316e62c8c1d38f848c273f8422684cd238e0a4c8b2861319ea33e426f86231f21184e7f0844d099a471c349843b2052184c804851d0822315c6798cb5286e33aa62bc4df1ae9184e8e386131f5d312665c8cfd19d21a94624878919f53126349863d19ee147420894370bce33ba12fc06b089a03248a18fe1099a471c22882930a6614c4346843b163232cc376916522b640a4603869318ae097c8c08c4918ba13646744c49980e312489685e7224144b62f3912c9893156c26c8c48a30340a48ba4c5798ae45d68008d74a2cb1a4430a515ba69a33f262bc4df09b6315a659c06b089a03248a182931fc21a4430a806b1fc2113426691c70a6614c4349915907a632cc28e512d99be106462b4cb3882210bc65943d381a60354064830916960f4a659ccb3224244b465c8cb7195e1a847c65159889a133422882931f0d455e06980d501920c245a583c8a28704ac09880349633471c29985310d1a1a4c80491a3223e14741a4841116961b946599121225a32e458c8cb7195e1ab47c6512d8ab633bca1b8cfca243337c2ee8cad286e338a21ec1470879447e28d84a6a04b061481243ad832e0eb2772c6ab1dc9447623f9434a23702049ff50fb81ba4f5287bc4b921f543ce25d92eea13b125c84e50d1896a456a44ac33711294336371935ea15f) (ReplayFast.packedGroup 6 0x253c0b98f4f041a239c13b8f22929f0e1477a831f215609e417e8f3d26b23c8a4a1c38d1476059a05ec051017a02820b9c18901fe048c82e872d07ae1cd479e9193045a3c3a05ec0f11dc239940778de5007603cc79e80d9070a0c3405e8ea323323af408081850246417439983d507ae1c447a79097112a3c3a05ec0ef1cca03fc6f2803b01e63cf418681230e661c4405e40cba37a05cc065911d2671250601d80e300dd232607f80df0082048c39687310e6a1c6c04982771e4624f49f08f0f23263d3a27ac0810536421a101cd311a65016e255805b094d02761018a390bde0272101c94314622504508409d942202744f482030d3e1abc35586b31472291c4d684f50caa23244a18a309193280c46488cd08363bac50e856f0dd21b9416083c701ae07042c949439422080c3578db889eb284410186af147202745018a4313d20e2c4e9838d133a231c46584f5144d21367fd93a908bd080e04e8a03142213c41018eaf13d20274501841b1099080e04e8a03142213c41c6899d070e26ec178869d1472095451891d1082249f410149418d5e027450184f1071a26741c389bb05e20952470c59712d51dee35e856f0dd11bc603c82508bcf120c8d144a1878a195a230c93f0bc90276298809d0bd628e42508a27119223341c389bb071a267450889e908c2287427c85550ef502761c6899d0d3a1b3c518809d0716274c513838d133a0e1c4dd82f10d3a28443d286f1148617bc51c89e90d5e165c2228893143a13fc1ed8a39146226ec1c88393073226b452386bd25920f9c374861f147e15e46ab85e7104e153c4189426912713e42aa92e690c711143578819104a3a346ab48118d5e0952378ca27071a267434e809d1126137c4f444a1813a289c1c6899d0d3a27d42508a310e02203c378944514851bc67628e0913d112864fa809d144e0e344ce869d25ae08fe2fa8a42813b02743cf838d24ee267204eca27013a17ac25085ef071a26741c589d3070e26ec5188a430d3a284447681e903e21bc43ce811d13d2137ca208a1d09fe44741a4851d10c60f6411f87911021218e46488cd07220e4c4d68229169610f4a0b481185860f5c9cf913f02d2094c2a78fd9052d08fe1c589d313d2137c0d881af0a161c141c389bb071a267434e86cf0f2a231c465838b13a647fc33482c707ae187c9cf913f0202094c09294130e5a08fc51f46f1871a1bc44ce44a1894217bc52144a1944e27d426e838d133a1a741c389bb0716274c380884310ae1f4c3678795036206bc28582f1118e3f8c47681e9008e47fc1f482c3058e0f5c9cf913f0202094c09282970e5a02348d484a088c30e1c230409d94720e1c1c6899d1422218c521809d071a23844ce4461885207f497f409d944e0e1c4dd838d133a28444088a11023a27a422284ff0a3a10441c6899d0d3a09cc04e8a31085227d426c9027129e1efc09d8460813b0e344ce869d119223347048e7313ea28fc24191d9279a0694255828f013a0eac30c4811944e287427c855513d21dee178869d25ce40d42ca85970fde1fc4518877b102242a481581e923c227d2431ca39144e1a74431811d1282287427c855513d2137c40649419472289c27f851d082227a426f8d811f2523861c388639b9226ea427c1a502f913d627a884d8bd628c2409c4dd0cdd1f3e5728b5c8f7b11a43cdc64b23451e2600e93f28efb067445647758566389a378c69d0ef91b660188023026d1b1e32791a28d4f016486e46598c06267a309c0e9059a1dd40dc46038c0627541d389a08c070e641c989ae8bcf46f480981788abf171403293c289234f64a19443b85520a9478143d39f3a08ac15f93ac85c32bdc59a425f87324e7a105c68d0d26525a0bfc113290905ce08b817e80d71134266817306060a4c035820b043f23ac0fb91dc84171a34372406b9fc2113426691c70d220a4c0b981e30c3a114418182fd019214cc176843b00d6082c2f58dfb043e097c6198c0309222c1212fc06b1fc20a4c228844d019213340b982fd03c60c0c34891c700421874105843b0a6617ac10f8dfb05da097c21a82e107a6314c58684918d66180a1e9c4d9231212442aa841919990b8666a8c731a4a1554780425f80d63f841498451089a032406184cd02e60bf40f18303060e1a4434691c70c3a082c21d85310a6617ac10f8dfb0d26125488f851d04be0b8469a917b0de21b62170c69105263f8430e844d099a1144176843b00d60b8430186b30f9e3ecc59f42e181921a3466c917b0d8d097e20884df08be1ef43e0881b1026162c2aa8b9319a9087e2998dfb0d2218748e38cf5182233b42f78cf909be087c58c8f8f1f22180479a421fa832316a105c5330a62339c6888cc315a22cac27c869d0d66082c2f58d04841714c42998c1b05da1a4c2cc884d103e16e44b5841118c2447c28e41739fc20a4c348861502e507de35386a1164105ce8ac817300d611340649143099a03541498fe10a6614c4176843b0cb207dc34b825f043e1a9427c82e1041630743098563201214a460a8d7b0fdd082e27c869105da1a4c21d806b0aaa180c29483d304e209ac3f78309109e0d24105859917b10b860b985310a6601ac22680c92286456432c81f7043e13e4352825f0d2e133406a82930d220bb4349843b0abe155430187890a520f4c138826b0fde)))) (q (q (ReplayFast.packedGroup 6 0x21b482987f70c3e1b94605c5531f322f92453c8a717e12fde7398c0c911f34ec2bf89e1083a39cc6198855103e223a5ead027203a39245fb488fa0164b022bfc57f154e1e6c4474aa78d164d3c4a1916c8aff15fc2f8888f911e275a495c84724e63efa447c9d91a76223c6048c0b261636ca447d2a113c115fe447857f0bf650442d5864b1b8608a449e86bb1f0e1b9c1c5892a911f223c62b8aa718a22f7c52c8bdb17aa2e1c5ec8d3b10aa207c90881ef18b70e2454e4bd59a762f52628cc57154e314462b8d3b13c24a845f88a5b17aa2e245f68855103e48440f78389153d2f5638088432116187c30c4b4d8ca23a6a553c38d0c3616545538bd5169a2f445ec8bdb153a2f4c27982f110212a9e6288d3b154e316c5a78bed153e2f9443682f109f2363262dc41d135e278a553cd3b16ae2fac60f8aa717f613cc1788dd498af16ac325861c911f223c3cd8c570d6a406c307869505da34ec4f089db13b2278c43684f11afd315e3cd85fa98a330245f38c0b261626ba627c41d135d223e15c8c4f04d207940f1888e989f0e441298d3b071a26cc6be89948233313c3458118989f120c2d2861b06ee4f3204dc09b0955312e0548913009e1472617cd41200d046600c942f0b4a30bc08c4c498906054c9f5854c985f054c216826706ea20b2609cbf3261a3092306c56f0d1e1a242a4860d16ed303e34a8bab803244425c9c1c127052dde2b786e496e3091430a4b6fa1164b1c4214b5d8b624f025a0c64b1f0d2cd61ad83f0964b00fc071930096430df40be4b19a18a1b0a57bc59b1b1d2bae1fa841e95d350349084ad391fa47b41f44a419d923bdc2c48ef493db36946f385891bc9275620d85971c2d273608389cc93a312d422349cf8a72122a4e6c53902dd2706349851c9093165c01446278cd618843138848815702ac03849bd8b3613da4d7c6991b650dfe34a837f27dd268630a861b05764fba105c2b90415267e1df83e6930f126441e4985942a28242b18a289307129c31c49798972131425f8f8e92ef0ff4061844c929f01fc83f49438a8613249a74915818a0e141e746d78c461b5a488c62318ed232634c869b192907de35281f6912b12cc24c84e72102025a435cfa50a3921261fa806309864212416c6950a0f141c2828034901b1b9c2c247e3833a071a3e1c4b90cce13b22c5ca230a66278c50689ff09e2162c2a98e9b0c3e1f0c51b8daf0bee28aa3e1c5f30c7e28ac79f8a348b17288c4f1880f0b16137c2fc8a368b1f16943638c588a5b2124a2a85c488cb14d44e489c50a66270c27889bf08ca27342f689d109be14b47fd91d70fc62754407858b0bd2154c4e594031e66273a296c41b0b1d119623285f913a1119629a89c9138a14cc4e189bf088a13c419084df109a104420d84171396270443589d508ca20b440686af0aa6155474d89c70c3e04642e7859b139d119635784f10f861fa43f98815206e14b407f846490d73674442923e8b1f17a44e544658d5e26fc26f84450b1e1194858852c8ec301e40e080fa8e670f5c3b046599a16343a301c93d209a0cf21f6c4cb27450dee04489148523068c1bd425b97b630fc20d8c648403196430189bc82e7155c2aa8c0482db07bc47641518972366205ece65061a0e140b991991d7a04041c6838902a20c848f180bd1c6e0104091872d0e661cfc836820111ce22540b68f228403040403f8f4f031e458c9658f230a72494449e924f05763cf478780d101aa0a647b692c901be01843938585098a3daa0c1c2491bc905b68258f0e82a30e241c6838502e6466475e830d1cca0544017803102260c7c05e8e3700820404091872d0e7e05b479e925104b63c8c0d391631e9d05b6080804102461cc438d872d0e7e037c100809504ee1254791893d249e403415d8f0f1e9e3db4030818f185e131425f92cb1ed63d9c29c93c082a30e34732838502e6466475e8101061a054418f80bd1c6e0104091872d0e7e052c0688183034e493c0b68f4f06ca3c8a12dd2511e46458c9198f4e82a30e241c68e65070a05cc8cc8ebd02020c3418c82fd1dea011c091872d0e661cfc38881511c6e28ec6f294091e7a4d6479191631e9e069c91941519cca0c341c2817323323af40808ef5008e048c398871b071a05444a7820082a3037406d8ee102a23792100c101229505ce1488f3d040205cc7518385071a0e2485d88b114763bd418f91e3003e3794346918f1d7a096c7a7819d079621ac2c888ac84b7502438590a301ca2444787893d1e46073413a825a852308040b98ea3070a3994148831f23c60e341c482fd26b23c8c9268f4f12d208dc787422d8dce4e1c374420182e60e1471b82011dea0c7c8f1838d07120bf41168f3d26b23c8c13c8983130a261c1c9924d1e9d08b67328e37070a080418f868d0d260e34751830d119108061008e6502e63a8c1c289431e7a49441168f231e1e0fb44b48f4e87db06741f682b320ce0f2417c86bd0681250e7328e37008201f47518385061a037c4a181d7127a493c80682bb1e1e034414c8f4f1eda064c19289771d7a03fc899906e92ef399475180ff070a05f483a84bf098a25da4a1ce37061a250c79149779ed6151c7b3494384ee037c73280411d4603fc8a541739cca3a8c07f830d1a9e3b840c3838d128638dc02080dd02464174398871b0126) (ReplayFast.packedGroup 6 0xedc03d89b296ab15d43744b538aaa095a5a7cee7204d0c460f7831093b31ad474d939113b222b25a5c4830f352bf65ad8b91186e2c145ea8a6288c31a3c349846093b3034c32e486b85ca2762053c0f3014d006600c886a86f700641bd482d803220b2283c0190a0d08b600c822c887b006421e4aa78032455a485c01912152a8e00c8eaa92c300644b042b780320ada1b7c01906dd189600c86248b5f00642d743ab80320eaa0a2c0190289003e00c800e952300649114a5b80324ed2039c01900e5279600c934a93b700648e449d9803244024dfc01926e126ce00c9384932b00648e2496380324d4a4aec0192671256e00c8b4a91ef0064975430980320c2245fc01912c522be00c90789153006492b488f803248b2437c01912b90b8e00c82e2902700648d34811803245820ffc01903fd035e00c80d6806b006401a46c580323e92187c2430ce505b64ec816d0d8a34ec4f08857204e1fa440b89950be2276c18789e28c4f223c30d44f789ee23ac4f445418ade476227bc86f180505b61c2816c89cb15bc9e58d430a9905b60b683e98bf20d7a1eec4f10d5e165c42943bba04639fa1b5cfe10bc90da631f910d0dca1a2c34486bd0a9648649d541c58c7e15bc5bb860d221a1a2c35e93ab24324f2a0b6c9d913ce05b40e28369071626cc69d89e1204e205c80e836b071226244ed84f1077622bc4cc8aa711710eee74789e486d70e244c4900708223fec48d8aa086d3279c4df86c506d207144d9816d1a761c0442b87ef10861fa44ef836b0592499442383dd09ca187c2c481af2036276c45483911ff6104480389e524ea189c45f436b931226cc36289e1071a276c2788be686d314d4362425584b213da0e2cd3b038a09545e88be9246a0da42a9903a86d309545f881c517d22f4491a86c51a760eea12ac1c50d8a09542a9836913ae10741b58c011c921f9c40f89190be230aa1b5cee9101e10742a98a9106d61f9c40f89190be2305a1b4cd3b18462f6412b8c1484ab20441b486c51c7207144d98d3b07d22f4c2a08afd09e21acc7de82550b322f6ca018bdc87d30fa46008a9117f10fa620e84f11c924a243f3881f07d224645488c1728063062408c6c5038a34ec6118bd9182a137461183bba8163a6a0e2c3690d8a05b435a856f0dd20eec0e28505a31615320e2c0190d6a15bc37492a7233a07149c143699a7627841b48bf117be409c80e8e4918010fa6944891916b90da60b68d3b06d2154c2b78701101e0fa45e888fd17d10fa669d89e1204e40741f48b871c922e2a1f4c9b30d8a27840b683690ade154c69d9027203a1c04421880f06d62f4c5eb91b910220e441eb908c86d7392447e8bf886d3278436289b302da34ec74d861f0a0a1c04421836917a20fa45f443699a7605b44d986c513c214144369099204e407440b87011086203c6b2839106d62e1c47b8b8d083a204c47e94451d5e14541a180e903161a144ad84bd27ae0da21b5c16d13661b144f08d3b1aca0e444088bd310da42646b28391083a3abc27786851cee0daa408d241204e40747248a59204e407472484f10be20e345ed8dd71539141674d861f15462e245f2886d21321c04421850505e22a7c1c6908b14b514166b28391169e0dac0b493cb0a9a14148ce848d280620445f64aa39aca0e444369099169e3abc20e8aa317a52d3e277868520724f2a551d027203a39244eb4a91883a47cc407884311fa49cc1f4430f89e240dc90886af061e095223cc019255215d417186730c7e11e48e2416d8d8a17e40b64a5f8d1a1a4417e892b87ce40349d5458b84e240bc15c86e686cf16ac9bf435f92de27a20b6c92b06be2d3c5f58389153e0e2c0b68a5a86bf279c49586c506ce34ec5fb8b5318160d7c2c58c09154605b452f435f86be14d41db8e3911724b74995823720f9162e29a89e109e6268c17a858b16a922be54882f5149222bc4cc4c0b871224aa2c5c9db13be15543598fbf04aa1c04234879b0b152d5617a8989115e27925a9cb5309e614d45a88b550aaa21b477587f7082239ea5fbc38b125727643628367125626ca4eecfe126fd24ae4ee8d3b125627842798be7932a0bc42f889e304aa1abc4ed492b871a24ac4ee4bd587264902495c92b13cd2d766189403185524ae2798eeb131226fc208925d125522be2cc8e2924ea3ef430f88ae96af40445c24aa78c3e38a2483c09d14c5229e8df93188f2725bc60846c593d234ec437467d9a82129a2bfc2b903ca2a9c9f0436786ce17e42bf463da2d62d749d5436786ce229a2a0c2f118b50d9e69d836718122f545f343678afe34ec1b3854125422fbc5f9846d10ae1ffc3628bed1f66154c29e867d23b915065ab857f1a7615045f986cf0f2a1b145f68fb30c7a22cc999855308d20e441298fbf0d0a0da22a0d2a106cf2d5c2bf8d3b17d630942798793184211b42a08fc10aa63ecc60f86a30b360d9c4834793984a13cc31f86c5183e3ecc31e88b30aa611a41c8853d0f2646b25abcb5716a64a845a7488f954e1a522bfc9d70afe34ec4f0888f17ce4c2c5fb488f93c2223c69d8c51181a11b443690530fee187c6058e9a98bb48d45f44c5193c215fc4478bef1e3226bc2f88c28981b107423690fd24e620ea447c88f114f2f848ee86a517a5223e2bf8d3b111e2f9c5f78beb17e611b44538bed0d76)) (q (ReplayFast.packedGroup 6 0x397694692111a5d395e79892809a6b1a4465e895c9a1b09a46ce4d078c5240fa680c489286533c60ca8ebe99d748045014605a63241843024cd38b62363c7f58660997b120430d4c8d84860fc2633c6990d36324a61ac621197930c68cb854a9853324c9518cea98430ac4678855519a52e0e1588d0c8bbb4d342ee915b0aaa33725bcca8d1a6a2e0c59f8ca7113234e25b0cc21185230c48498c3496172d845858c6714d222646364a8796f22a1a5bacb2716ea340454192c31a0d2de65bc8b3098d331a46494c5f991a105c62f4e358832106c5334e319922105c6334a6194c230c25bccd2b19262de46914e2784b226ea70cd2a91755385e7f489708bc7178c128490588622412701c5a5121537b67018ded08b211747bc4e039eea37ac22d8f709bff4b3c62c4def806210da603cc071515306e20d91d697c330dc5f084dd183537b66f684571bdd37de2ef82509b5f3f846d74da39b4636ea482c8ff02d91c2648287089baf521c86f80db1c6d37560328963229936de4b1861a9b5f494c30e4da39e16116c7874d9d801a185a5afcb5f1615366615d82689b1f185c30c808b1755363602b84369b1310c447f4d859dda38ac13c8f029b03512c3c18f511d4a0c947884d7fa4a6103a6becca3082e31ca6a7c6b31c3130e60a78340927f178449f4c1d8d7e43c2603ca771a9e2a223c1c783180e05cc60e4b03807600e400349058ea230e247fc905160623fc6f246019eda3d9c3008f229af71a442074d75a29e494c74d4d5796ca09645384d4f883639747614d438bee05b261ccda31871306612c8a7696b3136463a47578c421d5a522c55b14892c0e97c84571bbd298661c8bf116062d6444c8a6097ff0ad432e4bef97fe2fbc61a920b183134ce20d928b1b0534c66d791ed2575345e20d86818d362154757881f0d0216e2384c7091869213626d81fd882e21320e9c1fd03a5344e23c859283fb510c2149361095e014400c81fd0142030c249900897271af45bb48a7903620c44538e3c89432d5432a84a11726035a4f2d22106de279215ec2bd1a230afc3734131a886074c8f0812b0262276a687c20723ee33f20ffd443026607fa67ec35723d133ee4fd89f720d628121cec2ff05fa1714212842d006904f61ce813d065533de551867299eb15bc7c345a7885247ba0ffc4290b4e13ec0ff851c99e730f426e8c8c9943109c4ae4b6d84b218bc9624b5d9a46346c6fc8d26965f32845978c98968b326462088e117dd295652a8ba1173a21445a24b2f9bf2329257bc16d17e929ee53d8e4316d9169e8f094430b4e074a4dfcb31165a2cbc57b8b1c877b0d344df40ad877a02b237ec69d0df90ec61d88b5c88f315bc23c47c381da1f0a142c68f050906de07581b6800b038c0024c158d1a3052590c1a31641309e0b68c2691931a5c464420b86f2082a0bfc33302fd13ee28092fc8213042427d4cef8d32409a015c06100550246031809085a319d416843cd89a20f320a8c2a102a133a60c790d899cf105c80146878d321a1a672c0e928fd004e0c58012850b10341424ce38d3a3b620dbc18b036d2bde3578af699bf105c8f88213195d31de3458460982b1a4c63b93ca96cf034c60a45038d26140c28088f7063d2d7e20d8b08947b106c20c8b5e93572d9c58941d1937228f44d5899103a2291248ac0c71229336e34992fd05fa2c1c1a4895c99af15bc9c1877d8efa1ba2661c55304ad2dae6528b6b174a390c53c436d85ea0db25b3cca1195229d40e88b66996b32d45d24cbf9ff6283a65ec6231a4132de34786910d12046c57cc1a9034e1ba2576caed15f10ac61588557197932d652a8b4503a22e7a659c1c101ad015602a803484ab0bd412a41ff8a0607fa63bc56f18ed323e988859298ef0a443744c69882e31a25bcc89916f131961e3946898c74eb48a6865109152d5e5ab90268c930f1432492c898c3141c2a44209841207ec01a45a78b4e16a45834c5d8992016a62dc0c301a6071a5aac6bd078e2d52628cc0d00b530ae6639037191d305e0f28618982b47bc9ee8442981b02fc9044c0b89fe1a52604c3c501ad2c1e09a8b0697f3160c0d2854e91b7129c46d84aa95cb13fc5724bd182c20a0a5a1c1ab01ad2cd671c84d1117123ae4758ac280e707040394b07825a00d2578c2e507e116be35f8229069e0c1443d85ae860b0c149bb4ae59faa448a03ac29f00e921ee102832c90cf31745e84329865227a242dc1c316691e3624486148f07301c2ab856317f11a8623494328653477c0b69243160d086e1d382f50d423aa47d38df710ba216c433887b03161e343c187a5098a4fd419490b301d2086a326c64d0c9e035a445c24902cd1f3e3e78af10f9e222c5a147cf8f9e0e4c5728b0686d70dac8d14345a4e209ba056c30103520694056834497ef1a6494b4beba7b20062459cfb317be22ca5f4c57d11591636234858c88f315cc23c42318462059a4eec259258915fe1f386e50afe18f23cdc64b0b561e6c35d89dc97cf10444d744f7a1821b9a0b6c16d0a66278434c84f697cb09648d542db97be0b6c80d4bdf835644f41e442db8d6a1b8c86080d125b90b4e16982db01ad2f6e0608fd297b31bac0ce812697af14c40e34bd585e24afa5c6cb8d17aa126424b8e3097ab3d5c24e8e34971b38dc7b3849b1eb12e1e14d8f0296bb) (q (ReplayFast.packedGroup 6 0xca4a2e8b79119a1b1400c843527b23b346a9425b871a0744103820503f20c740f48389070a0f2c145839d0bb216e46159027102e1e8477485bf04b62bda3d0ce8f0b6236ba2eccec50a390e7621a93d912c616c4610428b840e08140fc831d070a17c448785ab0a6e00649ec89630c361b1c14541d183a24aa42ec831f0d220e742ec831f03a20e3417f82fd0f4228ec257804d12c612aa3d0c5d9063e1a3417681d12552336c3d08a5901720e241c283cb071a26243498345165e0bfc17e8ebf14c21044763817910da409c7d59099203a30c44d58d1704263fec6574a618796262457f4a59870a0e244b7838d0be217ac19488c913472264a2e8d1716111e862ec831f05fa1a440e892a9071a0e141c48d350f42268c6698d0d0c2e4d6c73949a383a24aa42ec831f19b617c429b47a19476013425747579bee185a350d35b0bc5176609987a10d421d5c1c28133023a07441c483cb071a26244d184111b1a44742ec8b17165e409c80e851309e613c46588db3195d268e0e8838d203e0e241c286a102661d5c1c68989023a07441e584a715fe11a469d870917de414c2df475782be07443508385071a04cc09781290eae4aa45d5825126b6343420e80330f4236324c4c7cf10cb0b8468b8ae68eaf3e7470c8d8f057e3672350c5f11971107682184ae83a30e241c68385167e17dc2f889a30172219418f86930d1a0bfc1a28533086216e40e8841d0d4229620e8c3cb0b7230ac43690991f5602e41e5943103a233ec7a987571a2e28b2432cb3f0be2268c1c685f707120e141e5811d026621946158c6714c22fbc4c485bf0e1238a2633c389070a2cfc2f885f702662194218838d0796057c57fcded08a6114406a80c3006639da4d1c38d167e17dc2f88389070a0f2c1008aff063e1a4c34882fd05fe343406880d517b605e40a58c311bfe14740b3823d1856337c6c089a298571a646158c6699bf21b48138fab203a50c467d8d1719be27c267dccfb13492bfe1c48b3f0bee17c408e81331a7234ec57b9027203a2bfa69ccb3f0bee04cc2188389070a17c410083cb025235e401984511a7135e659f85f7026610c41c48385071a17c410083cb025e183c6d78d3982be37b2307cbab0c1e02246c74b3f87120e141e5838d19720c7c349868d05fe34e44b7834528ba2cfc2f5832916f214744998b67a866354a499cd7923f62d9c4994b799afa2de269cccb9063e0bfc17e86910d1a1a4c1c48385071a26845f085370bf6193e7f083670c9e14744b1804d1bee3f44741814b02cd2f862f5806507a619ec686804d179b4d6c1284b3f92de02e41018d551f0621b45f08f951f562f3469c8dcf167d32e6099853696c732e45b147498f8e1d226bdcf291df609e471d4cd3983e32f65e98e77057e094232fc65f19790f4606a83d0997b02241e5897b11ba23d44c0897f28ba485265ccb99161a29ac7218c729957328c64e862f1955329620d8b6499233df47c1845b1be530668388d2e8b77165c2e7920f0b752d966518c1916d129c65b28c97192248545384b1787962cbc58b8b83970636846d44c7b8836328a5eec6931af529661e58b2f0e1210747c18f771e5e2bdc2df8f19092e4ff452c441d8f9e34ec1e5870915ee16fc8298f77083a2f7262ac20700c922665bd8d2d16662a2444c8c94962f1c04367887f0f2a2c5c63d86da984f16c4611c5d91979308662c80d51a19307e06080c30cc1183e05c8bab0c1e031c6694bf18e023fa443f8b9c97db16c47464bd3856a0baa5c7d20116292dae12488fe962f2dac58b4b2f8d322cba5c4cc551972320c9508cce970732a46c88ca4960330845c145bf983e308c6138b01261e2e3a12dc25b0b7d2bfe28a928109e22f4c20e8bfa84b7484420e825a95ef34ec5f68bf115ee2e249878afe9c0312242074c998d3241c46d98c989be337c47bd845b1f0135466f5813b1c752bb6290928090cb0b8457387cf15da1a6420d8db28d870b84a2e8ae7083614543f387e9103e21948e586c29a8f3b647728c9499e725bca2e8e0096c34a6c7f48ea916c2106c2cb8c98973b2dec6948bc31a5a4c9c68f4b458d32409c94d8fe9102e3c645a24af38b2e2e72573d44d15e60e641cf8ae6996b3cc42894b2f8d36351c6ab8c90935726ac4d28b6b196a48ac5974a358d32409c40b8ea92422166451a4c2b8d3633cc6a845b98b721f3a614d02710da40747d58c2b185235b45194e0196f62ccc69282f51c013bde90892471a5d3ba61248dec9afb10c47ca8f751e5635f476c8ee51aad3b9e30d8d990c293b9620b841b18d53b6620c841b1889226644c8d249c032dec93a8a8896132c2453b46979f2a2f8233dc06512c62682168c6970e02217433d86c323be0b4464b467b8cf6345c8ef8c469aa717742bd8d531422291c7008a1c9d9b13ec7449433090a24ca763c0d1017e39da762c68f28761b1275fc7091ea52c26651927516d116e61708aed281a165c2dc88e1083628f4584839317293ae605c896f28ba080c7a94eab9fd20b82574c2e115d22bb269ac2fb12ba176469a4ea98d32423a747c45525b2481406a8c169d1b4cec30a421d92c64cec10e4e89806234025cbcbc109b62e5a741c0d1017e0baa73fc3cb040237b273dc0d1017e09a49998617045646541284e7785d65072739c93d04a136be22993511b5d) (ReplayFast.packedGroup 6 0xe241c2838d025a03142fc84fb11920ca41e5830d0862029c2dc896f1a8e33cc71d8deb22d21c3438c875303e63d0c60c8b451c120d520f9c243046e0abc77d8f151af607ca2dcc38507120f2c1c6812d018a17e427d832904aa10c422a8dec840304b42fc82008a330e2418f86930d1a1a4417e82ff184650ec4d0803508fa01dc73d8aa304a23e749b3822a89f721941944455a40a3a3c221c03317d9080629b80c5825a17e429880c5026608042218249063d110e1b38cda84030e241c2812d026617d419480c5043a13ec1e5838d04aa4c6c360841d0a06336c18f869503f216d410085b90af611542ee938b16011076942886902cd08769be828a818b04b409985f5071a0e141c480c50f1244d49ec85030a6214cc20e85ef0d820b843488319043a2684221804d0a32059a221cc5b221e463c22192ce8a3339ec0a5441da7b20f2c4b7893328ba2d9a062c13307120a2c16880bb018a4a145eb888a87a70134a2884aa85c32a4418f421f894e48146f640278652009c1e5821f1e95029e05380a90ce637b401192d8843f087c194402795ce0b8420d802686cf25bc46642558bde04b20fbc2d10a3a07e41028ec483a316cc3074135a6b60baa096c1d10a6a0d9c1c48385025a1f3c0fb838d0652081c09a896f18661c246168a63160a2d6c2cd825486cf074429a8389070a04b43e781f707960e34194820700ca25bc05c87091722298c61b8d55108d04b60fb812d040e074411dc5350bf508868a98989086107766bd8d50825b074429a81f707120e141e5812d026a3ae20adc42f194104d61c683850476169409a831f0d261a3417e82ff17c104d611d85a503ee07441c68385071204d48ed914d18b2307c5e9893d09a209440ad8592826b015c18d823b026a07dc0e8838d070a0e241ff843308fa120c0af85a506ce088430b81dd04c6094474188af1f9e323a110d0ad001a08840f343678b4a0f4c5e68d0c847707dc2fd413583ee08ec2fd943b085e109c4ae831f0a324cba096c1f707120e141e5838d025a0d9c4b780b9040651746aa8f770bf6470c1378f2f16ca49a420b81351efa4de46388b9918ea4c3c586413588ae3e0a096c1f707120e141c682d1026a04b41b3841d0bf612b64ed85c486cf07dc62a85fa83ef17c40fb85eb065107de1c481f712de17c41c6838506ce07a410386c7119212b420885d9147d12b61c48385071a17c40fb836703d2081c36385bf095a129a2dfc8c912de351c7f48cf2895b0d9c1c48385071a17c40fb81e9040e1b1c234896f147e28c42568ca51abd12b64b7945d1fd2349469486d71a5910764b780c70192197a1b3c5f103ee25bc2f58367082228fc8388a3086cf17ac2f886c711920e241c281f712de51741c6841d06ce17ac2f886c711920e241c281f712de51741c683cb0b7e28ec2568d471ee638ec367879516c612647ba45bf8be20e341c2811d0bd6129c6f68d470bc6410c1578d7b180d0d9e2f585f10d8e0e241c281f7071a0d9c18f82ed119225bc4d1436782be17ac2f886c711920e241c281f712de51741c68367083b0c7c1768a3f14623ac45844367871217c41c281f712de51741e5838d1bda390420e85e285a3270418f428b8a0614720fbc5f107120e141e5838d0b5617ac19486c703ee07a410285bf1fc20a2c1688c23086e3ba2168c32903d20a2c7f083cb08623ba2145c2e1278a51720fbc38503a216ac487838d05160c7c349868d05fe26840fb8d3508fa01dc10d81bd0382193406b86a106cd086e9a2859283ef0e141c685ab05160c7c34682fd0bd61b1c1c485f1065217f42e383cb0862219410d81f71e2a0b446cc836a83ef0e14194886503ee351a10dc5ab127a177c30b41f7870a16ac34685c706d607dc30f821b18d22c648208c6c8437106451e841b16be2e5410d8c4685a33bec79487592762029c7a1428b8bd61b1c1c285ab071a0b446118d8d0b56407c145893d083a1d5a168c389070a17c42f583290d8e047436183cb08620b447a547599af61d6479442d18be217ac194811d05a2351a10fc21f1a8d1b1e29881d08b7f16ac363924f0c350a2e20e825ba03e09420e8c389070a0e340e881e903f2081c145826f04b617c429988ab16c20f2c59780b9150e16fc42a8701105621fc7a98c35137e2d745df425b871a0744103828b070a07e4137838912de07a41e5832928ba096c597889910aa3fa440f928d18f5096e0e88207070a07e41c4825b2552081418e81e9003210444b7945d06523fa46948d2d1a0a333498984df1c3d176695a8cf28517096c0e88319040a081c0fc838d070a0e2414585d90f42454c4c4c4370d12308a3d0c1e90f4234ec2df8855103e48444f147a183d222ac3d083cb1dd122ae3e782e115ce106c75545d983a2096c14582070a6617ea2dcc48318a24762145c1f9070a0e342f885ab1dce120c29b857b1fc20e241c2820706524aa418c820503f20c740f483cb00321b1420886950d3e0a2c22a821f0bb911561248df085170b84925945c84b70744102820703f20c740f48389070a0f2c1c6825b04de0a2c05c8ae908aa10c46158a35150e16fc5ba8a7109be2c2c20b8f7488ab0e241c281d1040e096c18e81f9040a0c641458455086a434c36585fa88ab147400c8501019222ac22a82491cfd0a2e1c6838504de0e244b783cb0be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac1c68389063e0bf45ee8cbd0ddb01dc4ae46279d362f7c80d436b95fe290a168c15b071a14141c4896f0bee081c67e868d0d221714208853713a6290c1b5877d0aa60b421b5cc2d14c62fcc619862106d50b464d68a391422353c501415b8a0a0e241ab838d12de14cc466815b15ee28c20adc20719fa056c168450586ae0e341c486ed146a189c45585050bf21bc2282c6ed11560d5c8f1823303f221ec35e82f9060a43c43848369078e4504045850491570d5c376838d146a189c8f181e910f60be43a9924f0d7a0e242a088ab120a08cc0b683051b1e187c5378464920b1af42a08a3512de232452f8b5f1a0a33b42aa8ccc91570e3437686bd0a8228d411d4759927625d44988c4f12e1189e43d86bd05f2189c5b08c0a8c4f0be431346ed86ae1d644f88b631aea10c4376890500ee092418f86930d220bf417f937b115600d2482c35716c635d44f8875912091bb61ab8b6313e205b43ac84311aea2dac37649ef89be136c4f746ed86ae0e341c48b630d6a2d744f8816d0eb217e418f81350d261a4417e82ff00ee268437684691b1e187c5378b751a2e2e845858d1715e52dd65d78bb517522e5c6e84a6f95061a6453389551a2e36cc64d4a678d32345c423929d14ce445c5374a8395062d9e34d89fc95071c044218a2f0cd2211c26f8a8296c72d743ac853696bf31ac69482571a09297e4648855103e297c90886f6826b0e341c4831f0d1a1a4417e8b01165e04d41284a5f91923f9a3e7c38d14be1f3c18f4b5d86ae14d44f88759071a1e262fd87cf0f1127c63ac838d071217dc2d28c5519fa27c429b475986ae0e342998b5d16be13fc744929f23de44d49ec88f70eb217ea5afc35716ba0e343138a5f0a662d742fd4627871a0c7c0fc820516be1bb43138b618d1e16c421a851c96bf1a2c344851d27b2258c30d86150ca6493a5aecc55285e056c67e4b5b8d322c1259fcc5518c60ffc8a64b2f817e030c5f4477d8efa164a58cc96f162f395c5014b0b9a2e4efc5ca4b09943628044f99291145d2bde57b816c8d0f2c546458c81193a32545b48b071e920bd43ca8686960f2c546518a771c862da2582cfe51ded2c061158b7f1a212bfe4c98a3f14724c1c51840c78726294203dc035018e01ec27b4af78d321b3c42a8795103e2ba65b1896b11c216646974ae79f764134373477d8b221df2543cd2f19aa218c48c4a73879213da538c19d0dd11bb6134900d01a20354329880d0dd929869aa8fad034a1baa52cc6170c3216c42454a5582fa068c0d286e8949f020c9744a3d895e013c05084a70186373251ac207068e478c62a8057070a04cc09491d5090e375211ac03d04690fbe86983ee93e31a4c34689a107fe305424593e901a622b24e0c96304d2194c8ed49bf8a2e1a524d5c2e926d5268e050898981e64daa4b0d2a90d7a19245aa945922a6129c06b8e7903824e0c249493389961412495c9150a0e1e3208dc8910236382c19d491190ca1b1c0a3830526e60cec344933f0346485c1d58616921f10d49ec896317d922ae2838e00913308140fc83890bba141c3c693350e11222e20b841b13e11d5e17c834121861d5a434c8691b8210dc25348698ce6410c11084ae90cb00b421b937c8d8f2eac61180348d8305742c94487927a40349ac86c10675098e2ee8bab0d8e1a2c2208489090e00d411181e704c61e3419d814d02922a8c128478d9bb62f3c2a545dd8bba50ea350c035091225821b4cd8f01122eac3c6803483cb478c35e83e7251e18fc324838505f20e2443d81330252363c350893d27c2079401983690a111f3e06287a18c7e0c3a378c1c50a6d0da69478369090e15e455186f101ad1e261c2863f07121d64010802f00660bf42d98d8f063e185449e815d02be09448218537178a12bc0e293c10b251d661c2863f0eb20c7c097815f0252363c49e907b04d11d66346869112551d5e17c833d0712478c1c290b70d850abe74182af216e02bc0f347538d7a0f14113833c8e1307e42838d0111ed1b1e41682231b3e079a362cbab0d421a540198fda8d870d04360c14d04a11a865d580351cf2185430d865304d10b8628180190d2a403c170465f9caa1102327ce79094d193635e86c500322a440a39107067e0f1c0be460f8b2e1742306c6292115178e52a8b9e8bbf2e0c8458a4f14e64c9c53c45dd8d1e4dea2ecc6bb0c9616ac7c3926b0bb215d42f283c91fc20ae462b45d9927a50422dfc4ff1d124a7c06283890d7616ac60582fd05fe2c1ca1988f70c9d16e631f92128aff46449c145418c7e15fa27dc56f0c1a15046248eda892344e47cf44559a4a31ac68f8d2d1cea33b21b5c69b108d0c3634c930e85b34a0c90e4255994629dc5b48b151c862e8a10fc0d5045508064888c72825b16ac1b540c586ae009a053c9330921009e09685f5018a0e340538a3b00ee01e401381f3895e514402d4027818a10c409685f904aa0e241c28026814f04b42fc82550d820e241c2838d018a13ec19483cb014e0c3410f81f30ce64cdc02d8d9707fe198c21b82bf040a41ea0f9c0c5025a08042fc82550d820e241c283cb06520e3427d80a7043e07cc98d8411061a25bc121867105b20ba418f8c9100b61a4c17f8cab0436463c15b854b1e623aba186c38d070a11546f681f30a32081418c822083e70c6c46f40a784aa) (ReplayFast.packedGroup 6 0x28608e84110152028481386cf203a1e5465a8254814310445218993015204740508bad0fca2e8a054c69b1405028681386cf108e40743ca861f275a094c6428f490a264cc44d2407b8032081c67e8d0f0d261a3434882fd05fe1094216867b00f5009e01080a080330e141ab815b004e02a435c85f700320be40a681dd03ee07e4102853526ba141c32f882c83ef00641ab815b004e02a435c82f9029a07741c487570446089c43d814f12560cfa0eec0270d720be41c491e303f20814119848706821a548cc93c2829b0d5c0ad80a90032053418e80270d7217e417c838d07121d5c11382d10d1e1e340a7833e829b00641ab815b004e0be405486b90bee0e248f181f703d207e41028233090e0d0419e8695027246641c885950a96154c7548a33029a425434d86791fe631f20a6c6ab0d52331a054c15b12de00641ab802706d60e7419688c906d202a40f4846481530da422a8129023a25bc1b5835702b6009c00c839d065a10c41c6887b01520be41c4855f0446089c0fa892b08820cfc5189199029a4f0c0ee882d0d2a093c49d84ef2559110611382230bf61a2c220937b006a121433190e68abf0d5c0ad802700320dac1ce85fb08aa0e243ab868b08824dec2af833b233205340a4854b04a21324551455f8eea1e32282c2b30ce50da622a812912de0d5c0ad8027071a00641b5839d10f60e2428281e903f215fc1b4861f0c86493c350894b123e25d44b88755088a16ea282c45502520d5c0ad802700320dac1ce887b07120be413185fa895b053419d445592de0d5c0ad802700320dac1ce88c9065a0e248f181e90afe115423244878a0e24545a44465960a28c222ac02723c607e443d82f9071217743848507220e051c22a868926de4dd41824455804e17748f1887b0e12051c119802711320cec32188e70c2d0e7643d82f9040e33f4094855f0a0a45f21b5c01906ae056c01382f9026607dc67e80a685631a6c5b28d4c83a30be48f181f9040e0814170401986ae056c01384550bf2074400c839d0a6a0e242fb8431071a1ae408e82f9029e0cfc1c88465090e0dac3808c2910fe25546b682b1259a1bea243cb890fca325c5c18bf5174a299c654446581723d749008b8288ab25bc1ce8019023a2c5a1cec1330031093e69b8bcb07322e0200cc1d106ae056c01382f9071a0e248f181e903f2081c10280190bf21ae4119833d122a0b8429a8b4508ca2c2451689e1186a2a0a00cc1d106ae056c01391e3040e0e244b7801903d2093c196cd47182500661ab815b004e07448f1896f119a081c10281f903d20e2400c8411049f2d6c1ce845483a3093c18e835702b6009c196835702b6009c127838d090e17e435c875705a204a40e8448786ae056c013838d146a158c127811d07120be44b788c90d0e1bc40948bab0dee121c01a8e8d1b1e39e430f869f095a351c67546f782be009c1118033071225bc464868702522eac12886710c2a4f0436085368de30d5c0ad8027071a28d42fd4687930223d4481894b1c1a254a127c35702b6009c1c691e3071225bc51a856305f2081412781e913d228c46a38fe8849f1ae41198341067a239c0d383cf01aa0b046c7824f0c3115fe464870110aa2fc443f881f0dee48445ce456382b604cc0fb44ad984a30ec6018c110d32158c876439d95f634b2168c223044e34320fbc357004e0e3451a91e303f208140fb890f0739056e0ad835705a2057c6ba85f702da04cc6c4436b8d322d9a168c38d02b604cc29b84ad02b6501c168813306ae25bc1c485f50afe0be43a988cd06d515fe0b6811d0afe15bc360457f9a8e274c51886871e62144c3f387e1103e426457444ad82b604cc25685368abf157c2e2808713b5141634586890b8a11048ea8962895b056c4b78505119a1af417c8129026604bc8be85fb040e12b2282c38902b604cc08e850516310b461c682d10bee05b41ab8d7502b604cc218815f11fd0b460ad82d10afe1af451a82f9025204cc097835712de1d645d5882d0d8b088c61c457f85a2056c09983890a6e14162b7857f0a961a2c66b42d182b604cc4b78129025e0b4428282f90d7a1d64362450582b604bc099812905a20d5c3c442d198aa2cfc8ea89c082b714140ad82f90d7a21ec1ab91e303f20b4467e816d0e4a454c5b5436b8d7a2d54a2c8aa30ec2035a168ccfd06ae25bc29988cd05c1056e2828389071a056c16880a706d617e429a86b51aea05b42188ae70de207a41218249168a272c3be8e3118d2317c26f89391bb2355c164841714d11df64fe869b1d5e21b42789099199229ec58e46f186d614141ab838d02b60b44053853502da17e418f869305fe50cc23486f10efa255420d8e35083231049838c3e8efb345c64c46f18de2222c4fe46f18de231348e88c3c8de327f47578ce709e232ea313cbc31a4a2dec599944715110dae282815b05a2029c29b835702b60dac9538c15063e4e0c18781c1037a265220ec389083a0e3418f868d05fa0bfc5808ec704a2052c45681670aee2f6c454436b8a0a056c16885fa814f13fc05391ee85a3081c67e86930d1a1a4417f85c528660ffc24691fb09961b920adc50507120e344b782d10bf217d40ad8a3113a61a1c798930d1d5d0b46282838906ae0e344b7815b05a20dac29a86b51aea467c218816d165e189c30f8a6f114a)) (q (ReplayFast.packedGroup 6 0x4ca0bec3c71811059607d8994825304a40978034826b076c8c241338ca6194406b411ba4ea227494940c5901e210c56940bd8772195a054c0a9163e1abc59c40a98d621acc66840a78b4e074a03dc165270500661c280190be200641c48357018a01ec05480bd0a6e006427f929f0b5d01ee1c68389014e046c4b7807b1192189c16c8d170651029e05e813323de10444b78357071a4a7c03d817d014e336c18f81e9026905f605e8357003217bc2df40bd86ae00641c480bd018b031417c86bf04523b2c60e8149122a0f3c2d780d50582118205ec0bd015214da05ec0bd10f60be41ab896f0266478c0fc88cd0c9902f61c6896f017a0e2408d807b04aa0b6205ec96f119a0d5c054813300f60ca44b78389003222cc0be8cdb14863e5405e417d82660d5c28180a900f60e3400c86bb07120c7c34a820506de2cbc52a828b196e4f644568c5d0af9046e3cd801881530d5c00c838902360be435f8229067a02a443d830502fa1d5c48a81f90a0e27920bed2a7094102a61c4801902361afc17c835704520cf476581a710f60c140548757122a0f3c47b836f058210242f240a9803205f42f780a882fb0e240a6c96f13a502a608d8357071a006435f82f904523b2c19e8531060a053432a875310f617ac4b780a9119a45cc0e081e50b2502a646482290d7e23344f2836f0a12101c2f2832d02da187c521884701522a220a6c5ab0c9645446e184070a1104d67f48a3082370064062838d12de0e242f5853113a623243cd86cf0f2a409c40b8627160e28fc761816c81531a6494e907109b631ca03dc5eb00330e14054807b06b205341c686b905f2180c2fb8019026a046c43d8129029e0d04111823325520bf488e8034826b01ec1ac86b905f217dc00c91e303f2081495482e105fe04d20a6c0a900f617dc00c8389018a17e435a89d9029a079c88e92a90af207dc1c681f3178a04bc0be8a7283ef01ec2fb81f9040a141c2da862483e701ec1ac80c5029a00641c480a90bf2079c954911d063e1bb420e41e785b627620f2d1530c9e3f7c33e417d81822cea0a6c53500f502a600c80a9071a309c03d86b905f20d642fb811b10f608849be813523c604a40a7931f0d8d04d6119830511ed046e299807a81530e3403d80c50d6a17e400c83590a6a4aa405486930d220c6c18c8d35134201dc24181348153031403d83590a6a14cc35a85f700320e24054820505bd02a61108b3b200e2cba03dc38500f6047408d896f01522324813901d029902a62fa80a880f705f408d8019015201ec062838d068e478c2fa82051356268c0f9417d82fa0c740be811b003202a41c4807b018a0e3417c83470bea04a4097826310ca1b1c5d58033044621a40f3417d82360064054807b018a0d1c1c6838923c617d40fc82050466244208dc17d063a01ec062817d02360d1c0548019043a10440ff838d12de26ac121830f00b6187c2348a3110762a1c619417d80f603141a3813323c5046e0998019015201ec06282f9068e0e348f181f9040a3b1408d8483279a3a341199199272d046e03d80c5068e478c0fc82051d8a006410e841103d207fc1c682f912de046c70b86c68237441c0a3817d033208c408d415ba6ca30ea054c07b12de07941c4824f015207a4103821a815317ec03d80c5049e056c4b781e5040602e41c682f9068e00641c480a9223a04a409781f704de00d415888dd1206211c4bf41f7844616a415781e704a2413425640a980f60314127815b023a25bc0f2838d071204a40fb86890b8a1044054902710da215480e8fab105e1c1465a85e30bbe329a127c01903fe17ea10dc8c9204e21b440b8fab1cba2e720f2c5fb02b604cc4b78c5508220474675415b80f6056c062407b871a01ea0e8c63f251e33da03dc1d106ae086c17c86bd003201ec09981e5223a381418e824f025204bc1b58865154600d411186c286d3013c25741e586ae01ec10d86bd03a200640f2813305f2180c1278129025e0c741b4436b8d7a31921b4c6bd05f2219417ed15305fa00d417fce7911b50bf61118a3d03cd093e2fa807a83cb1e840f241d184360d5c8f1820500f617d43d081d10a6e0be44b0801883a31af44b788cd03a1086e10d824f0a6d0b664648b69162a2e8c5b2849084ab25bc7988a311dfe05b2127c01906ae01ec099821d082207fc4b7824f119a25bc00c8cdb063e07a45ad8a30849f00643d085188437006403d83570a6217d410d856f182a4e0c360831f0382081485d81f284374aa42fa853104361b0418d85750ae62a8c339863f0dba4acc46d421b87121f3c12784a7095e28ec12a8031004622c410d42559fbe124c2c980d50c8e2f62127c5f50a62093c01883ff095628ec703821a849f10dc6a082051fbe124c832831e83bb0ba4339407b871a01ec1ab86bd12de093c0ee811d026609544a587e5127509560948019223a21ec17c86c50069093e0ee813300f61af409485fb03ef25bc43d82f90712081c05481f70b4a276c4bd88dd12ea240c16c897e83ef0fbc2e241dd80f6056e17c8cfd0bf505365019037142102863fb8f9880f717ec1c4801912de081c0ff807b023a04bc09480a1029a4aa44ed85c5082248045c78b69193a2e8c6538ca316ca0e4c17a86211379053627d8536814300640ff8389040e25bc03d812f025202842e2937d13b5) (ReplayFast.packedGroup 6 0x198c058866301863c4c34386a1a26e3c22343c6871e223c3c25c80d908ba36ec07b80ef01ea3c147158ecf0cce127433e858926291a1e78784b90cc603648a28fe11e123c3422e8083092e36ec0b180f701de055c7678f051c563a5433e82a100be061c83946639e1e03646d18f0b01ee03bc07a8063096a115c7828e2b1d9e3c2403e86630e32124c78982a10cf71c8c32fc1870d2d124e07b8f0500c63c3c25a80f51d9e03bc715807d0cc61c5c6728f070e3e1f7c3d390a3009a0364343865f1e22124c78683f921e611cc29c85fd0b0243342c386651fad124e07b8f0501ea3b3c0778e2b00fa339478383ff0d1e3c0c249867a8d2f055c74a465f81ee3c140778e2b009a3c3c07a8ecf0cc61c5c85186870e3e1f7c25a80d90b12062c27586650cbd1a3e308820b0816175496a44938086428c03e8f0f01860a6c90f8937002617f475a8f110a8e124a343cf0f0186125424c8f0d086b0ffc1f6848d086a3c0c2fe85c3243e3bb2331c04d0cfa125424c8f0d07fe198c219851b1ca119f61aa867b84923bb232fc04d01de38ac03e80f51d9e03dc7828f0f096a018c06c865f1e1a0ffc0af81571ca23a5407f86630e361c5c38e873919ca1d3442c83df1e0e06cc1908d871e21198e3238d3d0b863bb232fc04d01de38ac03e80f51d9e03dc7828f0f096a018c06c80c3018212641fc82491dda010c1aa827b0e2e26c43d38ce5053611cc7838f030bfa357432e820b0dbe17ac2ea90d305ad195e2ca8f028c9f16dc0b6464da15e36ea323c435178a12546b48e508b1f0e642c74643911e0dec406463b92de28e22e6c5f7098725bc04e449188d20d0a0bbc1770d4110960719130876b02e415f8f9d1b390ece2e184308697151c9e042ff8082040403f806309860a8439387230e8a1c640b780950a72125424542e78d32109216bc517086d0b46040916683f309346f485cd046e36ea0fbc16f016f14e42bd40518a6a0d9c0e1838b016e0ed41d983b706960e0c02881f9182e14c42c984d10b0a204403c80fb05a217d422182ff1d0e501c0fb42d1a2be19849278df680a3070c05b83b507660edc1a581f905a20ccc19c8337028e164c0ab84c90b0a150c12880d7181e014407d42d1816e0ed40fc81c306960e2c1d983b70b2613242c280d7090601e407d940702cd07e61f280b786960e0c1c581c3016e0b9c16b81f906ae0b440a4886b0c76124460b463b89a2164a0fcc089011607e430d42d186960e0c6fe936f1c1e0b42312cdcb0f3916b631d862517fa16b49c58c028b5b16b42fb8bfa8b5b18945fe85b702da3014912864316a2191c32685ad180119361cc869d1a0d16b6484890d0c4a2ff42db816d180a48943218b510c8e16b42fc8c028b5b0e647488dc70b5a410480c870301d2062c15386291cd5191e5c5864316a20bc43128bfd25ee07bc1c58a5c8c8716dc0b68c050c8e300c76886428c8f17e42db816d180a0e0c5c5862517fa30043148b6f0c870e1c52e463b80322a82313c3511cdd18962f88c030bd605b460290a510ba006493b8aa08c2717a40b645e588b61792301ca951531179e07f88b48bcb2c0c03845e386120e022efc5cd09864b8a2dfc063010612ec84345af853a39b22d4cde30b4f379c29d8d948b2b075c00c820e8b1f1a7431186d70e0221b443f90990db614ec12f42afa29a0abc927457f83de15fa18cc3190ce50c5e34e83168aff0064549456b893a3f3408a4563818202fc1e4455f81be13d22abc4b3092e21da025c0ed208e438413984950095152e39a87b10a461304a2783de8a5b00fc0388c6f01c63b4a28cc19d033e3592289c01f1bdd141e02e80631bc1140e8a792530dc913ee6d281e71c49131e1df838e895b1a749a142fd8aae0bf2250c9df13de289210dc6bd0b82086a248c4c90b25121e12485c4890b453c9028451080e1522232c59b2525118602888b088ab1a6c34e8a9e8897131c4854441841e4f1c7e1442f8c52349a212c69b0d3a2aca211c61f0bcd1076061847d00b50fbe34c83ee881313c479f43ef89be38721e7c4f10d5e214a1dcc6a9088a156c80a439d83de34ca197c6bd065d0e3660f8bd2867b140419e436f8d2e34545ac8c3682a7476431d8153279a30340d2837a86d71af44cf854086b31a648484357876e2cd45aa886b10b50d1e23e8c16867b108c06684811afd0cbe1df88e48653013421b4325a17a42ba18fc4ff0aee4e2218ec31d19e23a0218ec18d03223a92072c0ed01ca3792172c2e510b5027e04f84368637165c67143198c3e229a17fc483185d0bf62ad8a0684532d5435e81330dca4b242b98c08825b1af4325822902590bee35e899e85f3165c98442e585ca0b5ca1280d685c350bc70140cb85f6032a137c32504dd0a16265828485bf017459242db8d32415a16cc6ab1c35042602f81088057011c015419b81d6066a158c18d129d0abe06a858e8197021c065428b8d56387a137c2a91fe9098e0c2844a84ab20c4303424f8c9649aa118c2a10ad5088e1858e788443258c630421d81c2225210dc42f084e256c4df420789e21bf2102c0d5207907fe994852c83f308dc05741f7869609441978166816f070c05b41bf8b2a2df20ddc1bb037e069a0f9c575037a164a0f3d42922d1079614f83d70c25076e234861f23b50596338816483a7192c9d641a7a85e))) (q (q (ReplayFast.packedGroup 6 0x3c46dd8ecf219e3c3c00180111e16015478484b50cc6036438587130e2a1ddc3ef818109da161c0788ecf01e63c1478784b500c6198c06c89e7016a3c1c0cd8f1303ae3c342fa8fd883af0a8403191a9035e25f20cdc6e3181906063d88003002203bc07880551e123b3c0798f051b763c3c78584b500c6198c33286671e2602d478391410b8e1754871851723fa3c3205ac39107ae33941f888f880ab03c476780f31e0a03bc6dd8f0f1e1612d4031866301b2030c060803f234201c42e3870b0e2a1c3c3d387df00aa19943338f132282197478385fd031251f484e8f030c223c3202acf0f01e23b3c0798f05096a018c33180d9279213b47868587048a3ad403f818519ca019c27a8f071e261a3c78140118006030c49f914e8007030c00180111e1602c42298c771fd9004605f80c101863c3c78885891d9e204c71580f51b7600e407c8f050cc60044786805509ba066c78982a125ea3c3c24e8f091e0a09cc13d82771dda3c0c02c80b480ab004478680bf0182030c78785891d9e204c715807d01ea36ec02e80f91e0a12dc331805504e609ec13b8eed1e063d148d88f130bfa0a84333815110fa158489587dc80ab02fc06080c31e1e162476788131c5603d46dd8663064a20f2008cf0f0b123b3c07c8f05017e030406188131c5603d46dd84b70cc60fe424c8011130e1c6c38b90830f4e4ecc2aa847080233c3c24c8663018209cc13d82771dda3c0c8d885fd08e61b0c3e440039e22015478580031c56060476780f500220874786401181ea36ec01c80111e1e12dc3318d5b033703e478280f51b763c3c25b86630186125424e828f1e123c0c1ff848d0bfa066c3618764833709dc14d806304ba487c0e48eed14b61b0c2af8191032a3ad40888e948303004403e80631e1e12dc33180d90186062c0c08013210e1c8c3ea82350ec6139c6dd84950932127407b8f0d1e123c1402684348303004478784b70cc6066c6dd80f71e0a0a7c14d8f071e06075c3ec87d721061f1c38c83ed1e1a0fe424c93b310f211c42918eb50a723a541be818087db3c3c06c80c10c220a3c1aa8eed236209cc04c428f892a12741f683ff1e11075e3318f0f01b2139c2768495093219940eb8f0c8337062c008861f1e1e12dc33180d90186351411a87d9100a139c24a8499093a3c3478483ff259e0fb429c843b220615a2008cf0f096e198c06c8f1300223c1407b8dbb03363c3424c84e7046a1f620cdcf1300223c1407b8dbb01f23b3c03186631e1e066c14786c510e90a3e0088f0501f23b3c0c580f71b763c3c25b866301b2030c315862d0ad63c2411a87d9100a139c2b48495051b14e496742358cc61b0a0cdcecf00fa3c3c33180130e161932008c07d00c63c3c33182a10cce1f0c0cd87d91d9e1c3c07a864c8007015478580631e22198c78780f301e23c1476780031e1a020c0088f130542199c0cd40119e1a03bc6dd8f0f1e22198c11a80111e1108d625b803f26390046786808301e23b3c0c580f31e0a03bc6dd80631e1e198c06180c100223c0c14d86ff0336171c3328c1f0cba45340b6401180a63c340788ecf01e63c140778f0f0022005c14680b58b86165200bcdbb046a3bb2008c18b00c63c3c25b866301b21c2c3888715002e1d343ef84ed058e06e2001c0f11d9e062c0798f0500c63c3c25b866301b2000c38587150e1e1ec43ef84f5016a139c3e18f0307e612541f68f12800703c4767818b01e63c140318f0f096e198c06c800309ce13b43e184950cca3c4c0eb8f03053613d400890830169075e1f6884b0bb639e2008c0f31e0a018c06c80c300220fd43918f090ec6014c21a40b58cc63c3c0798f050f863c4c25b80d909ce12548ae84ed0cca03c4767818b01de36ec06180bf088e20fc29185c71d2a212c60f8f030da2446c40385690a724d3c245869500621af40a5400381e23b3c0778dbb1e1e198c06c800301e63c14150829b1e263c0c30880b5051e248a05ac0ef1b7602d478740559e1e3c4435f86a11e1a101402a8e2b01de03cc6dd8f0505420a6c3438f131e061f641f6870f016b129436040559e221afc3508f0d0cc6015438d871f0e1e1f7c3438f0501ee193202acf110d7e1a847868405017602d46dd80f701ea3c1476782a105363c4c78183ed0c2212547fc83551ad23bb47288bc903ae015205ac6a11e1a02d433180d90d8e3c1407c8ecf228e42ba363c6630d0e1b163ec86c38e1e42ba350cf0f096e198c35087d90fae1c3c3e386c31e0a03cc07b864d1c551b0e787829f05363c1c78186c312ee3c22361c3230a7214ec5908eb48d8331bc78446a18cc63c3c06c84e70932125c7158f0901e63c1415086a08d7f3c3c7888663001638ac07780f301e236ec78286bf0f861a1c7898f0d004a155c78446bf9b763b3c787866301b2000e02e87d90faa1c3c009800300e11a1e3318f0f0f8651e4789400b9e1e3c4425b866301b2030c03e800b1d2a017c0ca87c50d0d002e7878f11096e198c06c80c3018202ec0058ecf01ea44246dd8f05007201c46ad8715093a1f7c78487c30d430094789421d9b7600e478784b70cc6506a005c07d1e1e3c4425b866301821a843d3801300ba00040058dbb01ee3c147f08f0d09320874239827304f609dc2fe8eed23623c0a350c6631e1e036406186878faa139c24e86a08cc7) (ReplayFast.packedGroup 6 0x1adc29b4017821e043400b409780325152022c097092a011204bcf0f0a363c2402a850b02be36ec01f8c6f0e1a1eac575841f00eb3c2c1fb800280ab11740af8dba808b146c7848f0f0a160154785815f1fc236ec786845d007e31bc24b83f70089015628d8f091e1e142c000845707ea057c3af8dbb1c5600fc637849d008b4bcc3864043893a1d7c71540179fda4c6a009c4950861004607094530129003e0aa8e94801b12743d7400b893a3c3a001cfe11e190006000800f1c5500060068f1100063b3c7878589096e198c06c807d0016139c3eb87d50fb61c643a681b7012a0004021803900263bb46dd82411e0a0b1404c400b9e1e1274784800b1e1e030c24a8499259e3c32001c00d1e22000c06180bf0182204c07c8e2b1e0a004472880450e8601541398277002e3c0c75a819103c609a4080912480ab011438d80bf0182030c4098e2b01ea36ec01c800b1e1e03648c68987012e3c247868495259d011605f80c10186204c71580f5046a36ea008c00b001a3c443dc8eb50322000c00881d9017e030406188131c5601f407a8dbb007203e47828f0f001a3c4425b8663215e375c386829f05420a6c38c8f071e263c0c105837904d2184413989871e19004605f80c10186204c715807d01ea36ec01c80f91e0a3c3c0068f11096e198c06c8eed215e375c13d870d05420a6c38c8f131e06261c04b828f1e19002e29c8f0f001a3c4433180d9001e38ac03e800b1d9e03d407c8dbb1e0a017401c801102aa3a5402a93f11d6a005c02280931e0e01d438b40558d861d0a022c291000500460068f11000606440ca81971d6a3a5478383332435002e0078e2b1e1e003478884b70006198c06c85890316002c783817f1d2a004478480450ace202c2334045801a3c440618523226e3c2a008c49d25ca2592005c00d1e22062c7878589001e38ac06c81b5001a3c440c58f0f0b1201f425b866301b21d1c3a788010fbe15a443a84e70da21b4c33284991e264e0478686110876002c3e280631e15003e787800d1e2212dc001866301de03cc0788dbb1e0a3b3c02e800f02fe3c1c1eb81b7016a1d1a007cf0f001a3c440788ecf0b1203bc06c8e9512a21d2c3878010801b000c3318f0f01b2015476780fb001a3c2407b8dbb0a5a00fc385870d0e221cfc38c874d008a3ad44b2909f036a38ac2c380f31fe23c1429c83d702de3c1c083800e808b0034784866300aa03dc6dd852d0e161e9c0018f0f017e045c0bd88f1008903de0068f091e1e03bc715849d01ee3c1400180551d9e03ec33189650e2e1c7c39f87df21ee3c4c0b8817f05223f2474a89cd1d6905c607b80550cc6044a006c00d00f236ea089cf051d9e3c1c1f890ee81f706240c38f07001f05fc74a400d80aa3b3c0898e95030e01b402e80031e1e03648a28f0b096a03ec0798f05001a1c3c27a8f0303c605c4041807f1e1a3ad408b800e82e3000c03680551d9e451478580fb01e63c1402e81131d2a061c78784b501b2003438784f51e061a4c0b88f0700ce3c4c10583cd022e49820b8c06d00aa3b3c8a28f0b01f603cc7828f0f096a0174672870b0021044e036805d00aa3b3c00186631e1e036405f817f0226052c7838303029e394401d914500e23c2c38584b501f603cc0078f0501773c340418ce480ab015478480bb018603044548f05017e204c71580f51b76198c787817109323c341ff88610006030405d827304f609dc7768f0303b20164184826882e3198c857870d0e3200e40cd40558186030405f88131c5603d46dd89591e1d011629c8044802f000c348868d0d2603041398277002d01161918f0c802f0dfc78140119b76003633190ce8007000c0088f0b00aa38ac00681d71e123c3c24e80f71e0a198c00b8f1321ee1f5c38c867c802f018c78784b5093a011478380171f91011607a8ecf01ee3c1403e8ce50e2e19f200bc0451e1e12741fa86630a72005c75a85471e1a0c8c3e487ad02e2193c21040179e1e127407a8ecf04c6040400b41d7801a03d476780f71e0a0154715807d1e1e004478584b500c6000c06c80c3009a075c24a84991e1a0ffc9f4834b086614e475a851b030a394413682ff0e8a3c4c393828f170d075e00680f71e0a01547158f0f00223c2c33181d71dda0d5438f87df21ee124c78941d7801a015471580111e16000c33181710b8605b20b8c0f51d9e3c3c25a866301b230342c384e70fae1c646b4801782be3942006c0551c563c3c0088f0b0006198c06180c1017636ec07d8ecf1152003400b81d702e23c220ebcf0f096a154c33180d907ea42bc01c870d0e2a1eac3ef84212252139a00bcf051dda005c85e835482e3170c0b6910e801b01546dd8e2b0cc61b0c24a800300aa38ac78784991e1a127478491fb0176030c06080111e1603ec76788a91e0a198c3ec800d09ba443c93f89e6801b125402a8e2b1e1e000c24c8f0d1286004478584b50cc6036406084ed0f861994789915d051e175434a86dd001903ee7158dbb00723c3c25a866301b206b411a80fb0e361d0c3a587d9058642bc38581811e1205c42739025092a12640d9ceb527da3c320b8c07d1e1e12d403180d91a8a161c7f885390336126478685471d6a06140d981710f8a0e54106419b81b202520c0d0af0e1a1eac38587b1007212748688d690fca2baa02ac66301de)) (q (ReplayFast.packedGroup 6 0x35ba083c08b00223c3c07085870b123c4426482451d6a041c26c810d89ba279a083c05f000a39440208001012a24dc674829916863c1a07ec4b500be0384020807d09320fe404a85250e361c5c39887390dea1e9c09190f505e611cc29085270b42214a078c00d02c63b3c0ab8e95030e3c3c0028e51228a3c447f085891e1a12640b0400d9e1e001472880411a8a3c244ac89651b761c6c38b87310e721e9c00684571e1603c40588fe1024a048c7898f0d0a1a42742ff816302ae3b3c74a8859241a43d2006cf0f1e12259438d873112b236ec24e80051ca20104046800d0a1a03c409180fd1e163f8425489d681fb259438d87ad21061c5c24e807d00c60fd4868811508421bbc35781eb05e60d62078c0051ca203be07f8696801b259438d873101c2010400680150249015629c80551d69004607786651e1e03840028e51008200447858fe11e1a126425980950e2e1c7c3d387df09d603c40b191451d9e162478840f18b0e3f847868f0f1e120c8c29c80f11e22162407bc1631d9d03c68a784cd07d615f2008c6651e1e00147288041096a03c4784849d08ae0042078cf0f01de001472881631d9e055c74a80ff030e03c4786849902c214942c3850b01eb17e429b40f1800a394407781571d2a03fc0b18ecf009a01041ff85f50c8e10dc38d850b03bd03be3328f0f01c2001472880411b76256478480ef215e013c3858715092a126439f87df1e1a022c7f08f0b096a13b42c380f11e2209149f48eb50a7209b402a8ece81e321d42a5800f1d9d03be7878dbb12b23c2433280e11b463f841fe8f0d1ed248ec24c871f0fbe13ac2c3931b0bc2175c2f6806b87fa14dc28b806b0d29036e7f08da2819736ec77693211e0902ee2c4803880ab001472881010e161c3439f871902de00040c8818f1e223c1c26488bf10de015205ac2b505823c1478380e921f10026000877107ae079471581b904e6002405d874681333c3c1268f0501da092402680031e1612d42c385ad012e3c4405a80990196171c2f58431086e12541f984e71f961122065c587096a3bb478280cb0cca00048a08f0701b60aec1bd85750cc1036e78280ed1dda12d40318f03039a09d406d84e7092a10c44b785f7120d036e040829f0fae1f743ea87630eee1f1485a83970599032e076800109da1f743ed87770e9a08e4021837b1e05026678280991e1d02d67828f0f09a2026678986670ce6279a04bc5230d2d000e00183fd012e013421b85eb2635025e787800307fa3f8478680971b76039c0028e510076161c04c8fd721d21f6204cc0031e1e0ff47f08f0d012e0a4c789931b089a195406980010132412421882e112de17a4100409987fa014c4b94097892a126421980531c55010e0d4819f1d2a254476740039e12161c78780430006058c6dd40439e12161c7878ecf00863f8434b8f091e1e3c3424b8587000a39440c3816100eb260c71540439b76000e001801798de435c2ab400b89924f0496884951c560384273400580163c347f0800480173c3c0af8dbb000a12cc0058f090a36005c04b4005800a057c6dd85871e163c3c6d184b501ce002c784851b00ea125427380430fb101d60058f0901ce00142c380011d824e3c71583ff215e3c3438a849928ed019e4b78a10801700142c3800b18de435c43b403981b642bc01c87111e221d3427140559e06449c782404fa15e036c8b7403981d600e4857870d0e221c643a680952476409424a81b2808b0004033829f1e2620447834043a1d636ea005c001092a010a002c00502ba3b3a002c00501320112002c0051e12000424a875f001638aa022c14f1d2a02d42d6815f1b76038c0028f09009e01144eb404f8d6a05b42db85e91242140c1fa8f0a808b0014784804507ea01d2022c045025e057c6dd80051e1200fc07180710e1a1eac38587a7023a107c27885110fc21fb40278f0b1fc23c3402a8eb5019603bc3c184bd111903be7858f11229e25147f640558f4e1cd483788790d664e6a027c15f1b760014784803f01c601c438587a7008a02d42a58f11289614e4879935d1e1a091423f8eb5025201fc08381c905bd0116022814f1d2a061c05a86d90002057c6dd80051e1200fc02e811d1a8a3c3c02a8c6f0b5a1c2c38687350f5603bc027875f28ae358c24a80fd1d6a04fc03f86b301e23c347f08f0b15da2baa078c7a707ee42741918421083e1bbc2cc84f325460bdc95e40ef9e123c3c63787150fbe1c3438c870b0f4e038c715849d03023c2c7f0845105263c3425486131e264f2484e862317c502d602285368133001478480551e1d001605a8495008a0574767814f1d2a061c0af8dbb01c614dc04c8f0b1e1e368c25a80050a463c440778d8d02da100420183ff28963c3429c854f02a643cc0d287a70b061f5426884e91e26388c3a840ef9e163c3c25a80e30a6e17cc4f385c30bd21b2c77693f70e161c3438787b10f4e1c640778f0d23fa43ec71540ef87f216fc9ef90f308e60a6431585390bfa3c4c2c090c0816b057c6dd804502ba3b3c071814f1d2a14dc04c8f0b00c6015c208811d271e10c41f983ff1e1a020c25d8f0f1b46001429185270a4217cc43385150fc21fdc1d986cb1dda45f401e93f705da1c2c38688530f621e9c0e7883f0de6166c083853f08ed026602b804521b6025c98d85a32652) (q (ReplayFast.packedGroup 6 0x3fbc38a80ab0281002624a800f1e1a00047678499092e38ac8228f08800300040058e2b00723c2400484951d810026004805f00ba3a540ab8dba80130024787858901d6003c78684bd0316020c898800b1c5600e478480411d2a010c00680251e260a841538f0500d23c0a006cf0b001a055c6d1400d801e3c341fc870f21063c3c07580051ca2274400693471b75010e0048f0f0b1203ac0c581d48083002c71580391e120024787858901d6062c6a280411e0a0114332804b1e26010c39c874b037201a421d820c8087001472880ff00723c24021800880970a640058e2b00020ab41538f071e060a241f282ea808b001472880ff00723c240058e2b00123c3c2c480eb001e3c3425e818b09d61f643ee87db0e7220243a6813f07be06e41908f0b07aa0e6c89b931b00d23c1c26783d10b8e3c4c46c86d10c6901060028e5101fe00e478480091e1e1624075800f1e1a12f40c5808304623c4c02084eb0fb21ce4021c3df004a3c2a020c0051ca203fc01c8f0900123c3c2c480eb03160b1c0dc80250e963c2c39c83de8073002c71580091e1e16240078f0d002e36ec2088982801b025c004cf11001e3c3404180051ca235140068f0b00c612ec1fc80391e1e002c6d180eb08ae38ac32f8f09049a09240ab8f051dda3a5402380ff00123c1c32d8f130542199c83a88c320d21acc222852105ee073c44092ae801303ac0078f0d0106002426f887119ca1dba01cc0051ca23c440208dbb0076038c03887150fbe1c2c39f87350e1e00e40078f0d001a3c2c25d806301063c3c0058e2b00a6011474a80ff030e04fc3e28043034a06ac75a8f07074a444a022cf110072002c7158053010a3c3c2d6800d1e16003c78684bb07f2001472880411b7600ec07180710e161ec422486af0e2a1f7c3878063010600046a281a90086061407d81891d6a3c1c088921b10220ce478990d30b9200d40e486ef0206041488584fc808702140078f0d09760fe43d8844900c6020c00087c50532011406b8f0509a23c4c168862b1e06032c27440418072010429880988083002c7158f0f01d600e432f800f1e1a003478584bb00c606b404180411d6a069402184d11e26015415086670095010e04280eb00da003c78683f90976018c04180010afa035c29c82990e461cac39391310f8e1eec3a68471089202d426e81f900963c12020c00102ae01340518f0f000a394474a80ff00da003c78684bb00c6125402180410cb63c1c0898d3f285a3c0a021d3df13c61ecc2f5874102da07da020c00f1e1a018c0418f1303f205447824039801e3c340068f0b09760fe4784804300721f5c38680410892018c0d680831e1e14b40758497279236ec33d86650b8e00147288049001e3c3414c862b1e26134432e86610bfa05b42db92da80873c240078f0d001a3c2c25d80051ca2161c78780eb092e005c2738dbb0fae1c646b480748083003c786800d1e160fe425d87b321061f6401c85871e1e03ac24b84e6807300147288049001e3c3478780118f561f1c24b8323084214e42db816d0af500360029145099a1134203800d229e17c4008402797f215ea008c4cd089a101c00291450a3a14da007c041009e003c76780431e1e12540028e5100723c246a280111d6a01fc080818501760384052808b00020a6406b81ab1e0e0ab421d829f1e263c143088289004e09aa05dc457096a0fd403180eb00921f1484390690e5a1ea48418123084204540f58b4e80230004070854711e2004442740a59e1e003c76780eb0149010e0078ecf1e1e03ac02180a58992036a021c04f008618e46dd40439e1e12d401c8f0907ea018c05d80e10aa6003c76780eb000a394402484691a8a31bc8d0870b0f621cfc86886af0086161c1228eb500fe04040c2872f02de444c3778f9909f20bc42cf901680873c3c01c8f0918de1c443a684b500c603840078ecf01d6022c000804301ae0a640778eb50a8e0d2c2c2848f0062008c206813314c2098405240ef80fe061421240e1801e3b3c78780eb01b73c440c58589036a013c01c8f090e961c3c6378dbb21063c4404b90d0817700e47848457009d003e787804f0176003a065c49524c502ee25a80bb00723c240b18dbb18de1c2c39a870f01ce017400083df1e22164412282b71d6a0a6403f818d210d02ee0028e5101fe003a02ac24d1e09013e7f08f0a807300e4020c00b1c5500e60298001094a028a008c01f064d003628e80028017010478280391b7600340088059000a394400581011d6a03fc74a85c3009e218413982770cad013e02c80871b460ff435384512436145c21e4041848600460088039800a3944077800a8023004409d8dba8023032c6dd80051ca2002c07f8e9502023ad40d0800d1e1e0384020808d00023614457806f0e1a1c6491d8f0d01b6132478880bb02aa3b3a005cf0f01c20014728804101e236ec0058f0d246248ea005c0f11b7600340088f0f01c200147288041011a3f847858da30bca013c385870d0e6a1cfc82c812500723b3c086800b1e220f7c007400b800a03840468fe11e16179438a87df096a0ffc04585910016091402a40399e1e0014728800d082202ec01c8f110b0e0914775826d1d6903c600684111e1e03840028e51009a058c76781571d2a03c478584b501fa3c341ff8107030e01040b0905b092a) (ReplayFast.packedGroup 6 0x1f6075817280f701f403d401180fa00420bac07d0bbd026603e809882e701f4898402b80fa00aa0b8c07d2191042603e810882df01f4834416180fa4eda0adc07d20c5054e03e930282a301f4461414180fa49b209ec07d12d904ee03e87b4826b01f4391413380fa1f12097c07d210d04a603e8728824b01f437c412380fa41da08cc5730c85045603e82c9287e1a7436787a507c2062442a87050ed6251c2d6866f108e4c9407584d70c3e0ab439193ad0e32094c7cb90fb04fd044ea098a38822307bc74b410f834606946b2410d8da2041e29989f91a2e0402081c533021a286c00c8103156229b42f882f9190d040e0808a1f0d6a34c40818535020e0e7453f410d8a660e2c0808b9b0be22ec44ea8ba6820f287c35a81011a6214d46564103943e1ad40808019156234c429a80708203287c6a1879281ef290c51f8623148d012603e804881eb21446dc408185e21a7481390111ca601fe26e806508220d0c0ed929c80ab015403ec07f10be21cc03e407f8d9201f607b869d01ea228c03f8897020201fc44b88cb00fa02042fa85ed117a230414081ef0b2e238c3b4410191de231207ec5551f3613e43578445167901fe03f8387113d01fe00c807e81f70d4c792407f913601fc04091ba81eb232c07a80f78032226a07ac0f501ee0e0c44f40f780fa020449287910ed60a042fb88bc81eb0e2c44b40f181aa0d1a063c9850ab6031a077c5c32489038690292530c2900ce22884530066087a06dc86f0459032e126824b11fd031e2aa8a1e817b15d4538938c8177265406b85050dcd02d626f90be8157006455a40a99a163422052c5f713c101ee380887f0f3e409c3c3839f1f720f6c165807a8147100416b40178d46005a04ec8eb15c1026e2898db6813300f486440978d6604f2044c9e1010717dc1af407b85de373c4a68e711ffa13140c5930280eb0f1c17140738d6218a403d4071954a01d45678abf00e62b44299807113aa27ea03dc39f110d01d603985f115a1003e32586bb1176003a039d1dd0d4a2afa038c5f7159901260f7859905e209648548d9311a61dfc3bc80490ed620d484c828104fa181c305913f01be126c15684bf031e4222035c7fd254901a64ee889d26ad015648c881b108620647d586291ada08bc6d58df9075219aa001c00319ea15bc4678655254e01cc9c1400380064e0a027ca4d018e295a025ca8b0c422a32001c0030ef62e4c2b78e4d16aa4a9c49980728007013c2b78003038a012c35a8d9b1aca1464456800906e61392025c019009e000c0e2896f0ade228404e838e800708ec027856f000615342a481990d161ba41b988ac8007013c2b7800316ee1bac34593cb00960dcc5ec404b80320f0402540038bea132c001865d038206f40d340038b9a132c001856f2722194c4b792050d121a3415f85f51096015489d807b02c623fc4f440558032013c2b7838f1c9e01542308e070b890156953856f095e10b411081fb22fd013e0e19382808b0114526404b8b9a0e3a021c8410cd101066c18dc511c100e63668ede804b0bbc1e740178d521abc66e400b940628444fa800d03f900260058385070e0094241804b023216540048fd5002d00960058385070e17d40048025007211ec7a3840b0bde17e4020856f009e04d402185951faa14da027c68d15ca14da020c5f5009e0e1c00583850bea002401280391e8e090c2f7840b08f604d40208042809f0e1c1c2800b060e24d49e384ae807300941c385f500160e1400485ef002e2b9401c86dd061d005e77e84a6801717d400b804b001501368f283808097120c2ee8b47089e18640bb817501360eaa005c96f001500e6255898900b5002e2f7800b070e12ac25380531346002c25584a700a64aa42fc8039086e144c01982210ade14da01cc5ef0016129c0b68ee308224aa42fc8a39063e2a8c01c40458afe2cca01cca31123241c44318cd48017005c1c2808b08f611fc4508547008600e40108307044a178c00581ab19ed010e450808b0d1a0e040d58aa30bde002c33940398bde39541c288a1081611fc23d808b08d21a54180830900720d242158368807325bc2fc80a9147237ec2a980f50ade15c455186730c3e00e42cd8605106620d440e88830b9e1b540ad4039a1da34da00bc017090611fc012840b06ea17bc01c869524e216d201cc387002e120c23d802508160dc401c85ef00821b74339404188f6120c8828672807317e42f781f5011245c4551824b24e215e40d48d6a804b0e14450401786ee153c27f868b06ea236a008c6ab0ab613c434d8e470fca42fc42b90ed212a062407587f309720ab4a2d852a801f192c05e8b410d76074ca00893d18ee4fba006ca11088a27a2004c0330046083a002d3951bd1000e2b78b7705821ba2000cf0f001e3c340008f0907ee0014728800d1b7600ec073845d18de005c24b89210e161c342c385b70f4e00440b6832302e63c42000c00300024c6c2f085d70be201aa001c0010a62000a000c0011d9e0554004800d800203da005c4d10dc64cf2004ce951e16003c78680051ca236ec01d80091b46002c9d940099b76002474a8f0b0a463c446d180011d9e16440cf80051ca200ec0078f0d1e160fe425d8f0f01ce01c438587150f621e9c3ef93df21e611cc27486210a7249bc789400980123c3a005c7b70f76))))) (q (q (q (ReplayFast.packedGroup 6 0x8fe4b78a42847725bc4c9423592de28fa118c96f153508be4b78a96845b25bc549422592de2ae2110c96f14ed087e4b78a8c843b25bc542420f92de295a106c96f151d081e4b788dc840325bc68a41fd92de2caa0fdc96f19b907e64b78d1883ef25bc52841f592de2bba0f9c96f16d107b64b788f483d725bc57141e592de29320f1c96f1375077e4b78a4683b725bc53e41d992de292a0ebc96f133907564b789ac83a725bc501412592de2b8c092809c839f25bc1b78f6c81130df46fa4083810602220e6c4ff016907261808694838b32fc500407d8aca01f20ded1ef0169027e255809f094d06e623481b78a9202d20d3c417008506864c98e27147d00be0178bea8233000c2ba8118833f17c46ba41979c3a28320c6c0030169008e4d686b31421008601080230b6906062148043048e17ac9bc88fe82db18fc3724151898a05ca07ac71901e904b647f8042824b188c4cc4115825a1762089c4190085043630f86290225041e26d8042820b106c02140b5816a010a063d01d19dd02d608a80b5140e14bc4fc85f70be2285c4ea8a18816b04542fc8a1b016a271c00c8997020e02d44da81050da2043450e812507960e6436880c70af60d847a84125942a043408286d1018e15ec092804309be3daa086c107142a26d408283991cb6281a082c10512522872083c10d134e041c9218a1c820f043450d8151020b041c08241518032265c4d380b500f6271a086c0b512de043450f8a1b143a271c0a883871316189c50c862916de04120b0c3011b7d05461c88019132e1a7405a89c714360e1c920898a821b25bc50e810d020904961a88a1c816b02d408ac96f1439040e7048042816b14d402183d5003214cc50a80b515622af408a8acb09be040c2fb8ac68207306c0814115956217cc2f68ac71592043420d83b9143d02d605a81058bee285a05ac69d142a14cc021810d143e040463c85f9016a3222080cd17008503d624a8d68814b03e40e34083810618bc3108d2a8113346c61a8d1c810710bc691404381ea278c021810113d5010e05280890d32020c1f489e70c521aa40218019207e0e1c30140a587d2022434c89e70c521aa40218273169e46cc9638e1d207e43b40f588251086065c307866b00c20aa4092818d00f6415410c40838716010e04189e10202045402182f914c9010e4f0816111a20454052869906be1c0442a884310fe04142fc89e7008618a43358d6d1c420b2c0c083a320aa04a2082c6990d9e1e04380887f0f0a1aa42cb80291b9e4ac41cf91e7129a40847dc81050c6618c428f815082c3278417c8115814a00640808aab14924b1c421835f0bf218344f340a582020d7c08a8389014a2aac354816108aa2a7c04189e10b2e0d749638857104e210c3f4816d153a3aa44d781e9082217e44f386290cd6183c161821104b505b672485ac82c314cc1af40a586be020c4f085f913ce0294468810114ca1a74092c6290d52409c81f92c7253a43b440e8843032e183c33582a902c102961af82f901490456529808313c2006417c8a988203350c1af40438b2e18a4354810119c2173c25b8042820312d4260900481eb17c41af40bd9fc2242c2d58eee80f71a74987807a81771a7442a883501e9025e31f8673017a0ba405d40418b3e16743908124804b00940db80190d6a2672012c1b7004a17d402086b50d7628e40dc8a11148627d4006884d13d101060d581a7004a50bc02086dd0ca2194c04b859281b300641c74041804a06ac2e681a70bea1ad40208cd914fa04545d681c3033e4e340d04041804a069c8ed84690d12185c12981ab0b9a17d435a86bb147206e400180191aee1af4020935b04ca0ae442d86eb0aa603645918cf915022ecc3c58b7281b345e43fd87f1122e2bf2020c1a7004a476c23e942f0356010404bc1bd196501060d3802523b611f423486890c2e094c0d585cd092a50bc2fa86b500063c7435d8a390372161c00c8d770d7a1b449c6859301ae154c37080d90342010448b8fbf020101063f787f50ece1fe43d2870722f22c8c67c8a8117660bbc7cb809707c247040f69154804b069c0d586891f8e18fc30a802508fa07cc0e840258d6a06ac00186bb034e3f1c344863f0c2a481435e93ab1f3a071478e8a39037205b41968431088a3c5c7fd8f890b961f84671802500822c320e2c6b50356000c78e86bb14721af434f8b1f109233320d9c1c30b25009659980251999069e35a86bb0d7a06ac0dc800312de3c740d981a7147206b434f816d1462106c16d82ef1352102458f41a792de006456281a715b107063bc8e7c836706cc35a823e83671ad40d98019133906ce0d986b50d7a26b20d9c2ef0356000c35a8f1d0d7628e400c8d7703661ad435d8a390382188451f41c183561aec17780030d6a3c7451c80191aee1a7c0e08445234a166c51f41c185de22dc61941b98d6a280c0dbc0190d6a35dc8d741b3916e33520d6c5970b3634920d5c6b50a6d069e4cc84091551068e1238c8c83431af42c9857305c9067e370859283371ba426886e683332f4418b40c7818e261417e8a1283231abc103413b832a04ea03ad2c900ea19ca0a9cdcf129a13141cf82ef0f4a1e0438383d907b639f47fe80e90316054a0c7c3530609063607684b70251060635486290b2e207c41592110b5e17420bbc5012229) (ReplayFast.packedGroup 6 0x187c31081250c761aec04388b90dce08b41c882f526ae4264027886c810f01ac04e82350c4218ec038809d04620b2402184df009e47fa035c273057208d404e80710086137c94e86690cee095442140038d7a09cc15c8235013a0974001807109ba01ac05a84ff068a352c7919249069a08c2035c09d1f6e11b441b883123d61ffc42186790a7a19b42a982c91c7208c2001c6bd000602d41358fb700d620e42a987a50dd238e41c89177046101d694a8465057e3ffa027c5eb1bf5013634e81d6808b183431d402f8032075a014c105135d007e12e82f904c1002600c80090bf2075a004c5f500ea013c014801f001217e47ff802f0b2e040c130811104c500be2f785f90c75007e2fc85f50bde010c31d8fff008a007c01786e3009e00a41e180751c1209143398aa305d23172022c04f00ea17bc00c928f01b100be00f804f005200bc3728689010e0dc49d5402f8032013c014863f1141007e05a80750032013c2f78097003e44346b28044803f007c2dc8553016a17e42fa80750032013c2f780970c7608d46fd8fff035a0b4402181d7005e4a3446a881905de1fb481a8274803f007c05a804f005201d42f78097003202b42fa863f07ce084c026901b0d161a240d582670c7618542208469099215f40d480431ffe165c6fd80cb005e257c0fe80fd04e9032e03880fd04d501162fa8044815b17e4043c5f5016a01d400c804f0bde025c022c63b046a3ffc6fd81ad2536010c0eb802f9ffe01140f782ef043a224c0ed401f803e025c31f83e70d122dc200fc5f5034a05ec01880750bde025c7ef80df0dba3fc402d81a502f6007c0858087012e1b9c0d585f5005d013e03a80cb01e619c405683830bea1af42fc804f077902b603a8019071e0d3c2f780750d7a032c72680ad06020efc7d180f300860cbc0b0833f047a002424288ff02aa244c0b240f380ea006496488b9098d032e03a801905f6235c1c74075819603cc084816d251e18fc93f8075050e13248b540cb8196042635e80f28197032c079c3870051032e2fa85f91ffe17bc31d8be70bea032c2fc8fff01e6042430f925d20a5042616e8672819717d42fc8fff0bde18ec4d784110bde032c2818043069e23fa065c5f901e617bc28186390bea3ffc94d81e9008617d400c8dfb0bde18ec06582970ce6094c30f846481e717e411a404f803208d47ff820703da013c14840df82f63ea408b901281b318ec11a8fff040e0a4474e828e80d3078458040298bf200a411a863f1d5a130c06c40298032130c2fa8dfb00d208bc11682f50bfa0ae404b8071005217bc31d859b04d6010c4498445016a121406f8fbb1d59037e1ad8f1e80d3130c11d85f503ba3ffa027c1ef21521dfc3bc883521320bc40344029898607d42fa8fff033a0bc4014898f03c900a60fa819d003217d46fd8fff098617bc31d859b012e199406f804f041e087435882f1038203cc01488ed0e021b3ca079287042a07c43c28795036206bc1958f9f047204243b940df85e200646fd8fff0b3609640fb827f01be009408d40df9ffe166c15480b51f6a07dc0f7825905e21da43c78833050209f41b69357258a2f9406f816b074a426a154c1ef05e213fc7ee878f10660db42c68be483ef0eec721419d803217d46fd84c3033907d62618019045e07dc1658e9303e9096e17882ef03e9084e2f78f9d27561a242d98b0083bb2f5482781f4838307dc17881e5009e43520cec22d045e0764a23823081e707648c181e4812f17d429a801901e6010c00180971ffe02d411a826b09f23cfc298822481e7000c05a81c10a6a03cc0ed8097046a17d47ff81dd033a104471e88210fd2084c2988220833b010c0ce80970006129c7fc80ca83bb067404b85350bea3ffc11a8599063219cc413861f0c8a18ec35785cf03a3111402140f381e6025c29a82350bea3ffc749853503a903ce29a85f51ffe07bc0ce92a90006025c11a86bd0c922d54a2c80d720be03cc339861f0c8a235431d867f001a16ea0e0c5350985025e31f80970716067433983871a2611e416a8bd8833b14d40ee8244812f18fc0ee8003016a14d42fa8fff0032025c12e825b06d6098427c826303de0674a2c83e70a820dc452c419d8a6a1aec31d831b0381025e31f80970d12185423e81d10aea4e340ce86ea812f4a3ca2c809683bb077429880250a6a17d47ff8003016a08d42cc846d05520b5c37285530a7a1fec40b896b00850b5e29a8003016a08d423685f51ffe187c32293190c7620cc40b88e100850b4634284f904d64afc0ed41dd8c7e12540018531004a05b431e81dd02310b3626c8042859717d47ff42c79b12010a162c55311410a2e1cf828a858317ac7ff41518d561a6ca1f9021212a40fc07482c70316054215fc5eb0c7506864b781a0804725bc011410d92de04320d6c96f035902ee4b780ba857725bc9a4404b92de012a07bc96f01ed01164b78044809f25bc027400d92de0032005c96f00150ae64b78ade856f25bc1b742b592de0cb2154c96f1e39080e4b78202853725bc7a4429392de40b2148c96f11d10a3e4b788f2851325bc463427f92de240213bc96f19b109d64b78b1e84d725bc562426992de2eea132c96f1889098e4b78b0c84c325bc535425d92de2ab212dc96f18a5092e4b78b98848f25bc497424592de27d2120c96f144d)) (q (ReplayFast.packedGroup 6 0x43b2022d283008902762f5863b1c423e84075816d035205ca04ac18910aa1dac18b8fb10506048415280dd012a0ebc3cb87168127045c255407f80fe074c8e8806680230b64008408180ce077c835801080ff074c2fa81051ffd003e85481e28007000c117800f003209146bb8701004a0312007c067001e000c2aa802f001249dc407823f11fa0912007c00f071600bc34e821b0006161c004807f04c2087c1118dc880ff091410d802f0d3a00240018587010221b484c9027202249dc421823f09ba088c5c281e903de09e413d8fff227e19b403f8391013a08d2040c1cd1896003c001858700120d6c08c400f8032075c001822f048a1a74742821b05e21a740018245001e08bc7f1811d0102271412b8b530aa607340de81b708221242040c003043609141788fe3023a1a74117800f010206f45a980668103000c10d82450d3a21b484c822f001e1a74208834308d2145c96b825707ae154c9cf853b036d007e0e881c0801f00640018d7710ae2054117800f04ba089410781f9034e13bc0f081b90685003e10d80191aee000c2c386d1045e002415b800f046a007c0e9886d2132409c80e88550fa207e40d392d704ae48041a184a31ff63abc0c580dd0aa60484234846b0ada13bc401811b0e3205a4a0a8092803f35dc132801f10aa1c1410b82be801f003c122401f9ffe0ad4340400f800608bc10d80810006002400c8d77045e0ad41a187bd0bf5000e11784c30005002e21c81d68007002c11a821b0032007c0018071043a003c05d8ffe800708ec001818d046a086c12c869d087249dc8dd84ad0d9e1dac41a879f07221e0404e8fb70c12091c125846f072a47041f093b9126d000e00c8231031a08d412e846d04360d8c15c81d900121e2c11686bd16aa2b9c0508d771a92000c0b28201013a35c409340a1a3d649041c8809c803f002c00f8240813b187c31082130dcd007e00c82350476075c10d8259004606343ce86250efe0e4441a88510c7649ac30f8fb70489003e0388bd50439002e261800f005e090410d801f0c76002c122401f804606341b180190d76192c32a824f0b5650141c8862504a6077430e400f8032003c038821b06c60064004823103b20b2408a863b013a3e848ff87a3108a19d433b8391072620741168067259207449ce400f801e09a410e82c90d3a00240e1400f803e086c050800f0495028600f8103059250bc34e821b06c623b4a0781e9040e0284131410384360984007c00f08721c140838668803f086c1b180191ffe045431d8103003d02b635e8301077e3e2c3a980ac843700640eb822f0436078c11d824507061a74103814c845f002411f4229a7423ffa103c2c9040d088e42b87d3023a073428e8411056e127c2348241198606da10dc38703c5066e8c3819b016d06fe0df85a9031e3d8c75d853b1ebd01ae10d823300d60c0c52d84aa8437170c02c86b90a66454a10ac553016906ce10f816d04390676325863a809318ec05c82030466012400241399eb237940ce8f6082330adc71b40c182fa0cea050c18d0452169403280c101860a3460b861b1b32086c8ea400f831a187c08c8023001618ec7c3926b001e154c1c8823508da0bc4312831304b21de405081da823304640d982348233125430f836323b64eb409c8531023104e635e92c90dca250c9f04119827200942b181190dc9002e24a8531020e002a109c6bb0c75083e11281a71d5d07e60d38eea808b17ac02241ed82d61a520e1c2b723fd05962658164837f07e47b341b38c420afa0d0c0d3018603242254139804a1b9a05fc01900460e0c0eb8dc903c501267ae819d1ec9008e0e18535003214c408e8d7706b60e2c0f68049031a00941c184f306ce078c0338357017e075401181b30aa615cc435885b076201e40b38139240605fc2958695037e1fba024c0190092075a028c10507b901260f681df0706078c144853100320e2c11d8d7710aa20d402882350342259c31d80490581014600c8531071635dc11d86cf0f2a01440ea83a727ea1ab4129903f0c3e4eb47ff81051e35081e08391fe83db14c40e940bf81a602fc2ba81ec813b0274083825c840313240b241fd80320e2c11d8fff0d06075a0fccf6b0a763af20fbc2011f3609da0fac29303f215540fd4113803207d40898bf683eb0974341826083db26cc0f641f1839a06da0f6c6e90a6200920f2c117016907860c68071001202742a988fc83bb088c4e7404388c6010a0e0c45f008506c621f8042835f115c02141ad89c2010a0d5c4d5008506a626b8042833b1164021418f88b6010a0c0c45d008505ee20a804282ef104c021416d89be010a0b5c5390a11059629c848e82c314e47d640b58a9a02d2092c54f0169046e2a880b4822f120c05a41118a8602d2085c4890169042623f80b481fb15e405a40f38aee02d206fc547016903662a280b4819716c419e40ad801213da043c42702ed01ae35c818e8017002c1af404f809e0274038804309be01ac0f58087016a25242148fff1bf60fbc94e84230c75021e038804f00d607ac04e804309be021c6fd90bf04d5021e038804f04e601ac04e804309be10a403282af08d23744135406b8086027403580b5010e025e21485a500ca121c0c0408789be37eca20826a80d72d2c4a4863b082210a44d78ffe809f0274117823500d6) (q (ReplayFast.packedGroup 6 0xd6000823d00063bd42998de500ba1b2c11b85f10bee3cf407294090e161c343d38719013a3d8409685130862512424a83551c6e02140298fd9006a028c8a98f6707e6100c25d8473014e01a41da8f9d0c01029e2fe822703920cc413890c10c0102769298fe100661c947b68f67044e02cc19882a123523a8c0c98f4e812f0f4c257408f810604145c1407f8006038c01d85f700de10c407a870c80b708f400040398072000a021c0031aea074401c401f802e270c63f8b0f00f62aba00bc00b002e007c0828043008a28ba021c017003e041403f808f00b60114519401f800601fc1c5804900b6007c0478a79013a003402d8049193e0be4021408f82da0034021869d012e065a00fc04900160e2c006801f0085005e1c5800b00920034021808f002e007e64d8a75008a0be464940178092023c03f800d00b6010c34e816d002e283470e8c82802f000c03f816d011e012402d800d012e327c00f8017013b17dc4fe409782da010c34e90be811f01fc00185f700160124006805b011e28dc04b81c4811f023c00140978fce1f8440f87c10fda025c27886af03a20704294816d1489025e48c8a0a812b041431b408f8bee003402d8101141628ac0338a328097012c4c8408d9de236d40c08ef4810f3994733914f009d02062e081fe80b7000c004808100b6021c2fb8a2e810f01240048a01008604147fd87e7103e246c1c5899081030114040405b80fe05b400186b500861a7402d40818092282c08089f680ff000c2fb85f1008614d41c189b705e2288c51094210716263203ac6a90d562832021c0030be2010c00c804900ea011455940758006010c34d80750bee000c29a801900e21ad40048ad702da016a03ac00b008600640328071008a2b0456b8ad515b6019e0b6873a80cb14d400140438016000c34c80190a6a01c40218101000600640248aaf02da1b2c85f8abb00b74a748f6903a8087000c2f88003003214d40388049156e041456184f10a1e1f9c41587c1103e2b7435781d10b2e40540e080430b9e174c2de85590aba06b401e82ab02e1013e6b9818f1cc501369f381be809728bc4cd8311137101262998002808b17dc001402fa29e04b2013d4490259009665d8b1b198a0c34660400f965a348456a8d1d00f62ef2006c5f10005002e2fc8003801a173400c8003001a17d4007800b020e08fa005c00b0489003e00685f5047608fc0eb82c90d3a47fa005c00f001608ea007c5f50019002e005823f0e0a00340078429004a07a470880650c76487411a402585920034007876b050602349b1400380060532011c29f01da16fa00bc7bf19dd00367ff84c304761a0c0174003800617ac0fe4003803218ec0068235017e000c004838b004a37ec00b820d03b6008c10e4017802e00962fa8002802f00647ff800d017e000c004863b002e0be40f54017846a37ec436882f1ffe002400b862f21da2db416282ba80070e0c05f800d046a18ec00c800f004a000c1c585fb014e10a4a218131023a04ac0ae81e9094e08240d1846902120edc013804f04b60c543bf8779106a1fdc48e81f6804f08d42cd821f0366012c6d8402586b6003401285fb001e10a40988e1304920122012c0bf001a080c05c835b039d00360078531001e009402680090716107401380670c76074405b81f5001a11441ad8f62804f073408b802700890136012800f012e17ea022c11703e1009600785310006009415b800d08a20d6c31d8019009a01140e88f60808b07ec70e8276804b17d47ff863b0b2e0e2c089400d801e16c400680cb000603840438615004a31641c583830885009632085fa801b003c1ad85310902000c08580b703ea481431d800d1ec5008e31790fe80230344818400f805e00441c1800e8023078c34e82f100221b3c3c08313001e008c1204011804a1a740ef81d30022019a012c00f07161a74436909910aa207c012823b008a000c178869d24ea01fc08b8234808b0e44001802525520114079869d001e03f42a9835b10d64bec1f84025808a154c007802500061a7443690990fee215440f829b0a7e14f4234823b00fe0e441b286e70c3e02047ff805b00ea08d202dc35b03762bc402d40818c3e4a549d0819d046901fe178869d227e49d4129823518ae4534114863a808b009434e80450dca187c0b6929c808b00646bb800f047e0e2c2fa8fff008a089411081ef0a6e008c1c18b5703e501f60638ffa808b08fc2fa81011ffd003e03f823f029a00bc34e804500fa0e1c3678781001d01f604a81df008a00bc04a81d30d3a01f436787010f4a1db443f828904760f847cb8081059249040c4825305060e840cc810d011e05cc2699248808b00bc26180451ffe07bc11d4045805e0254261869d047601140ef4095851200bc00184950da2074c34e86cf0e021e9442184c304760b2492083e1031202540f7809d1ffd025634e86cf0f0242a4738809480fb00640eb823500fa16647ff859b057d01f60e9807d09e2019a03ec0191aee409c43680671052075403e81e3032218ec2f58fff01430414757407d80fa0d3c056407d829a01fc0e9807d005e1a6c36787950e0221fc11a81df03c603dc1cc825f0b1e1b5c36d816908d2085203ec1d30d3601fc1c387010f3e21fc00c81df051208ec07b806703ae020492481510d560f841d183a100fa) (ReplayFast.packedGroup 6 0x23c09684531dde0682018c19500be0a84262800f06424c6c6f0852302861ce4072812e804b011400780bf02ae00c451d8033005609cc04281570072009411e803e8083017c0318ea0807f003c00093990676018430a80891fb20c7400d815b1e7206bc79d4039801e02fc6b3834104160cea019c031147609cc0b18157001e002c190823d00024e64155861700f6290400d8da71cda06b40b68ff68063011400580490036025c01c402b860208f41a04029847a4e9a013c01b0006009c0c78de713da507c6b040279ec638cc2c4941e803f00d40b081b6801f002c00f8045001a00a40188049003204b42898d59290a03240138a0d00fa003a013c01f008a012400680290062006c09685130296034c06881551ab2521406486610006009c000806500324e9497885890055009e006801f006601240188045007e052c0688027045500fe0228033009200c4289812c806b06fc08d403182ae007a014c45108a600c4069814a804b114c06180d30179007e0228065001a010c00f800b006a1b445068025005202ac665402980522832012c025013900d603280430016007c006807500320124173803f008e01c401a80a905de13c40e8805101520bbc6818957014e18a40398121023e0f8c02091a4808f00fc2ad804700ce074480a939b020a1fcc598888520d5011e0238d1d165a05b4145404789e200640828ffb23ae1f843f5816d0102011c59b403f80ba015401f804d020a475a02ac55b00ce074402a806880bb02b404a805c80ab041480a40479f560c6c0a9401f8016010c368804900ca02444fd800d00ea0064173801f00aa156c0338e3f1625010e03280a10086006c023816d1411005e00b8166808f00245074043821a0744050800d01ee3a840528043030e0194024805f0012006400d80eb017601dc11e824d0492057c0008f3b1de6398c0e5829d008e03fc0778f55020205ec0bb89fc82030a740e5814102de1dbc0d581a900e2340c34182ce81df5124289832912c60fcc5278f5e8177012400c8167002e04b2052c0490142003407b8163058e01240b180a1001a03dc08681d11bc203e405d80650032125407780f5014a04b440994491c662c040f3825104e64f1a050c0a1199e01240808c828143012450284f1014228ca086c00d141a0124515807d80fa04144ff407d80fa27fa055c16d003502a60808b2680f701ec51440a7964e36f465d407b815218a432c401f803e320a02ac0911622327c055807b193500d60808cfe805728a403889fb00560434053805d006a041417c8054821b0e7c0148b26805700ac1cf8b28807f00fc0b680ac82170044903408180e205b456e403989420b340b689f28007000c0c7803880af1b640408d8c802f015c2898136801f005c00740039b5a000a052c017014904260cf800281f703ec0014107821e000a081cb4d000503f600b82048113005c04440f98a32000a07bcd75000503d600b8c5a81df005c5ed40ed802e2a9a071c0171bb5038695c800281bb208c00140d5a33a000a065ce9b000503266b28002818f005c81940c5a036000a05fc6b9000502ee35a80028167005c4e440ad802e2eda053c01711f5027600b89c48123005c4e1406b802e071a034c0171781017600b8bb4809b005c5de403f802e2f1a01ec6cd000500d600b8af48057005c5dc401b80060064299801b009a00ac01a81390bee0ecca2493c7052a01aa01ac249003500ae00d81830006017479e80350056000414e801b0a6617c43538453229e3d642588f6b007e05c40ca818b0079013600d824900060174026801b0a66006436585f10bee114c09680ef28923bf49e3838706150176121801a809b005c00184b101a6035400d853300323cf40268f4f07a20f2435a85f70be20924281812d28920e1c9f1404d806a00ac000829d00c20134099812f0e1609bc7518157029e05546f28e6512823b82026c193031200f675181551dc100d607280e902c63b82015c2330037000c2fc80030a6601342f885f7003602c4229931b1eda032406180908037000c00b8035042201a42fb85f11dea379401e825100ba3d9c0e585350a663d8409683f90862144c00d8ee102aa057407c8ea31cca1f8c0158f4e80d30934034409181a63d6405e808e80d3000c0ab8ea302be399407f8ef5008e058c770818700ba3d9c01a81cb00c23cf414e80e90be202447b09253229e11447b6897907e605ba026c00300ba3d9c77a803503961ad42f885031ec201340ab815f02c609347518e651dc23cf40c3804701fe03a414e8090809b000c00b86b50be2140c2fb805d1dea00d40e582110a6a14cc6f28251025a00f4218851300363b8407c8519038d006e24a8de51ece3d841fc84bb01c601bc385906d0f4e006c87984731eda17f45ff80d309a2013202ec0031dea00d40e582110a66022c7f0805d0d6a17dc8ce80691bca094409680db1fb20ffc7708e37178a01fc7324069800617c47f08f610116055c0af816300f209347518e651dc23cf407f818701d20a740ba8f6d10963c8c4b48f4f10223dac2608523027501767f08f611dea00d40e58211001a017479e825102ae058c7518ee1030e03a40ba8f6d017250ac42585fd1e9e1ccc791405d8006005c7f08f610a6617dc1268de5025a3f642188e37092a079c8b482730e160e34836801b1ed9)))) (q (q (ReplayFast.packedGroup 5 0x3d8c00b85fd096e065403781710e160a6439a87a70cc204fc265801508e63d7a009c00500da0114024800300224c6c00c80130aa6007c01b803b086e1b64043401f800a003c022800300224c6c00980b7003612e40248431092a063c75080e70302002c190806f218e1c2c75d87a7019e3d7c23a84710bfa0fec0418f331705004e00d84b9001e063c75080e700920c847b181950026005c86381711d760a9c0448f1e802f006c0368019006e00ec21b86d9009d004e00d84b901ce063c00793a71e9a08cc15680991de5004600d80e70302003c03680bf025a3a7c22980b10e4a453c2588f5d06023d6c07e8195274e3d2c11982ad01320232001c155029e0014036800f017e006c0c080e7000604b47308edd08a61c948a7894109620cd40bf8f5b0e1e000409e8f4a8007001400d818f02aa053c0078147029201b40228049017e4c6c2188003009e12544a0807f0e1638cc3d38053094a10dc05191531ebe0fcc18084b308e202dc00f4005801e02fc0058049000a02dc8a7810b0022034c26480131bc200bc6f180450862125487987cb0f9a1d1438f8017029e05546b98da504da35a46ca8d6100a6454c18091bc802f011407a80490032005a009c005001e02fc0ab80130056031a009c1570052003a008c00f181a006c9b6801101ae443c0ac8149034a4e9c11e800f064237a46d28ddd1b16365425c80eb055a0ac2002c00f0016012400280b924a617f40128de7008a004c0a781551ae6008c013866118863f14096822704a2512405780590135009e6f38da50316378426080490996006c09689ed1bc603ac21883f9092a11cc3a481b4804705549298049001e02fc0bf812d0862454c24a8053004d004e929800f1bc21304022800b017217f402483211b1606542918143141a1cdc39c81b10f8e008ca158de3025a004c2394023801e002c6ee93a7044e08dc3308dd30036132c0118de2804b003c05f800b02ae08f49cc88910676072407e912e800b009412480251bce37a402282330486374c018800f00020a7403080bf060a37a46f384c5064205240aa8da501d2062c09a81230f8e00147f0931b08a21c946f18ddf07e60c0400d849708e205842d34025801e0c84012824d1b6a379c6f48237098a000403081cb055608643ae875b1fde00cc0aa8da5031604bc075801a8067003c05f83211b164e64448833b20de072415980e31b2900960078321004a37a47a08f6f1df2055c0af8ea71cd2179c39e90550b5e016a012c045001e02fc19080251bce09446e984c5054200c40aa8335066e36943928ddd01d2062c28383d702521e641d64031801601246c580311bbe) (ReplayFast.packedGroup 4 0x3c4066809e8003000c007800d0092019400e801b09a2001407083bf0962034c0618013289202fc2c5801f066205fc000801700d6005200bc0eb002d007e001801d01e600140248513001e02fc8a990d3004207b200bc061001e0c8400f8017030a061c740401f801e0c8474c8eb71e4e0aac158401d801e000c07083bf01aa004c00280492892032c081902f016a000c065801b01c2034c061814501aa12c40078321037e055c0b1823d00820c74000801501d6005c79080fb0a763ada00bc2a32141005600783211d163b5488c8eb28027000c08380050092144c00780131c9a05e2009c003000a0124289801501b2004a00ac10727cd004e06f8013001e012400280bf0d22454c02984ab0861001e0028007002a377403f8e2e802b005c44480151b69005e0028dd300fe38b200ac8890ee23582003ce5f1c96001c72287711cb1004e02480050a26003c05f81c927b50046001800f02ae08f403c80c08017001400e802d008a012421b4005800601940048005010a022c9be801b171a249c0b6892c800b000c084812d000a055c001800f017e01dc03c823d02fa4e64448834101aa103c07640058006003c06280b1025a055c014400380ca003400783210092002c00280450006006c0c780e700224c6c2188ea1092a004c7b2810b0172)) (q (ReplayFast.packedGroup 3 0x740929187037d0076005800100220054001800f002e05f400280490a26512405f8a5b2556094406d8166802b000c0078017078e00340008013000a0124a24843100ca02fc198915321a6014c00a80cb230e007408884aa803b003c05f8695024a045c2da4015802e000c3718013000a0124218800f001a002400083c50cba079405f833111be434c11e931b0a2605ac0b38695050a005200bc003001e00040028049001202fc00c80c5067608f415e8e15002e015c0b34017800a0124218800301920004032800f017e03e4409819b012500560098163006900060248003003a1344002800f01c20efc06a84310002) (q (ReplayFast.packedGroup 2 0xe001800f017e003457c8013000a01242899449001601945488a5b0d260ccc092819b019100260ab800c8003000c00780bf001a2be400280190002002c208806500120b0c11b82d300360cbc025816d00e22884059898d01ba246a006c00f002a22440018017078e0014006931b0002004c00580650022) (ReplayFast.packedGroup 1 0x7a01140018009000a00340a780490862125400780bf0002094419a833722a6014c0aa80071d92389427d827b1dad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32686 : (runProg 6 (evenMask 217) (s32686,get4 s32686 0) p32686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h104 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),(R (R Z5018 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1694 65),(R (R Z5677 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6869 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,(R Z5759 u107 107),Z1903,Z1903⟩,⟨(R u57 Z2945 57),(R Z7178 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4461,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5448 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,Z7549,Z3331,Z3331⟩⟩,⟨⟨Z651,Z4732,Z651,Z651⟩,⟨(R Z1499 u125 125),Z5582,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2451,Z6747,Z2451,Z2451⟩,⟨Z3570,(R Z7788 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),(R (R Z5036 u14 14) u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1735,(R Z5694 u100 100),Z1735,Z1735⟩,⟨Z2826,Z6900,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4068 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5354 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5783,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z460,(R Z4510 u100 100),Z460,Z460⟩,⟨Z1341,(R Z5480 u107 107),Z1341,Z1341⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z3382,(R Z7646 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4953 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1562,Z5614,Z1562,Z1562⟩,⟨(R u57 Z2525 57),Z6780,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R (R Z5053 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1770,Z5713,Z1770,Z1770⟩,⟨Z2854,(R Z7048 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4103 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5384 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5799 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u107 107),Z7367,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4605 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z6029,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z7696 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4980 u14 14) u78 78),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1594,Z5640,Z1594,Z1594⟩,⟨(R u116 Z2589 116),Z6811,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R Z5255 u100 100),Z1058,Z1058⟩,⟨(R Z1840 u44 44),Z5736,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2876,(R Z7129 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z338 7),Z4286,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5415,Z1223,Z1223⟩,⟨Z2048,Z5818,Z2048,Z2048⟩,⟨Z3256,(R (R Z7448 u28 28) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4658,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5536,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2411,(R Z6721 u28 28),Z2411,Z2411⟩,⟨Z3517,(R (R Z7749 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5661 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z6841 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1701 65),(R Z5681 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6886,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3915,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨Z1914,Z5765,Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z7185,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4477 u100 100) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5454,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z5843,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5588 u100 100),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3579,Z7802,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z5041 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1755,(R Z5698 u100 100),Z1755,Z1755⟩,⟨Z2830,(R Z6941 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4075 u14 14) u78 78) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1146 7),(R Z5361 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5787,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),Z7262,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4530,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1363 u28 28),Z5491,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2210 u44 44),Z5860,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,Z7652,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4962 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1571,(R Z5619 u107 107),Z1571,Z1571⟩,⟨(R u121 Z2542 121),Z6785,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5196 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1788,(R Z5717 u107 107),Z1788,Z1788⟩,⟨Z2860,(R Z7077 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4114 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5392,Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R Z5803 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7401 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4614 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1423 76),Z5516,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6469,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,Z7715,Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R Z4984 u14 14) u78 78),Z811,Z811⟩,⟨Z1600,Z5646,Z1600,Z1600⟩,⟨Z2625,Z6817,Z2625,Z2625⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7136 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4308,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5422 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,Z5822,Z2053,Z2053⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7469 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5549,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,Z6731,Z2425,Z2425⟩,⟨Z3530,(R Z7758 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z864,(R (R (R Z5000 u14 14) u78 78) u100 100),Z864,Z864⟩,⟨Z1637,(R Z5665 u100 100),Z1637,Z1637⟩,⟨(R u116 Z2694 116),(R Z6847 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R (R Z5027 u14 14) u78 78) u107 107),Z917,Z917⟩,⟨Z1712,(R Z5685 u100 100),Z1712,Z1712⟩,⟨Z2761,Z6890,Z2761,Z2761⟩⟩,⟨⟨Z266,Z3947,Z266,Z266⟩,⟨Z1114,(R Z5315 u100 100),Z1114,Z1114⟩,⟨Z1922,Z5775,Z1922,Z1922⟩,⟨(R u121 Z2962 121),(R Z7205 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4486 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5468,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5848,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4934 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5596 u100 100),Z1553,Z1553⟩,⟨(R u108 Z2487 108),(R Z6759 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3594,(R Z7847 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5045 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1759 u100 100),(R Z5702 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2842,(R Z6993 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4082 u14 14) u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5374,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z5791 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7278 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4548,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1378,Z5496,Z1378,Z1378⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5866,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3415,(R Z7662 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z778,(R (R Z4966 u14 14) u78 78),Z778,Z778⟩,⟨Z1583,Z5627,Z1583,Z1583⟩,⟨(R u121 Z2550 121),Z6790,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5233,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5722 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2865,(R Z7097 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z330 71),(R Z4205 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),Z5401,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5809 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3211,Z7416,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z577 76),Z4640,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1429 84),(R (R Z5523 u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2347 u125 125),(R Z6581 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3488,(R Z7738 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4988 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1604,(R Z5653 u100 100),Z1604,Z1604⟩,⟨(R Z2635 u52 52),(R Z6824 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3675⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,Z5271,Z1075,Z1075⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z7147 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4358,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5431 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7523 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z623 u14 14),Z4688,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u94 Z1475 94),Z5562,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2431,Z6737,Z2431,Z2431⟩,⟨Z3546,Z7769,Z3546,Z3546⟩⟩,⟨⟨Z884,(R (R Z5006 u14 14) u78 78),Z884,Z884⟩,⟨(R Z1657 u128 128),(R Z5669 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6853,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5031 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1724,(R Z5689 u100 100),Z1724,Z1724⟩,⟨(R (R Z2769 u118 118) u125 125),Z6894,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4056 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1129,(R Z5340 u100 100),Z1129,Z1129⟩,⟨Z1928,Z5779,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7228 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4498 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1319 94),(R Z5473 u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2171,Z5852,Z2171,Z2171⟩,⟨Z3373,(R Z7607 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4948 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1557,Z5606,Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z6772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z5049 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1764 u100 100),(R Z5706 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2849,(R Z6998 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4094 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5380,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5795 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7340,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1386,Z5501,Z1386,Z1386⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨Z3425,(R Z7689 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4976 u14 14) u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1588,Z5635,Z1588,Z1588⟩,⟨(R (R Z2581 u52 52) u54 54),Z6807,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5247 u100 100),Z1032,Z1032⟩,⟨Z1822,Z5729,Z1822,Z1822⟩,⟨Z2872,(R Z7118 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨(R u84 Z1215 84),Z5406,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2041,(R Z5814 u107 107),Z2041,Z2041⟩,⟨(R (R Z3234 u61 61) u64 64),Z7437,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4650,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u84 Z1435 84),(R Z5529 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,Z6714,Z2406,Z2406⟩,⟨Z3500,(R (R Z7743 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5657 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z6834 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3879,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1082,Z5276,Z1082,Z1082⟩,⟨Z1898,(R Z5753 u107 107),Z1898,Z1898⟩,⟨(R u57 Z2936 57),Z7157,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4423 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),Z5438,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5835,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z7530 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z646 u78 78),Z4715,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1484,Z5574,Z1484,Z1484⟩,⟨Z2443,Z6741,Z2443,Z2443⟩,⟨Z3563,(R Z7777 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5013 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),(R (R Z5673 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6863,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R (R Z5019 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),(R (R Z5678 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R Z6875 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5292,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,(R Z5760 u107 107),Z1905,Z1905⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4464,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R Z5451 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5840,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z705,(R (R Z4922 u14 14) u78 78),Z705,Z705⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5584,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2452 u107 107),Z6749,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,(R Z7790 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R (R Z5037 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R Z5695 u100 100),Z1743,Z1743⟩,⟨Z2827,(R Z6912 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4071 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R Z5355 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5784,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R (R Z7252 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4518 u107 107),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1355,Z5486,Z1355,Z1355⟩,⟨Z2207,Z5857,Z2207,Z2207⟩,⟨Z3384,(R (R Z7647 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1563,Z5615,Z1563,Z1563⟩,⟨(R u121 Z2535 121),Z6782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5054 u14 14) u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1771,Z5714,Z1771,Z1771⟩,⟨Z2855,Z7061,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4106 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5387 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7372 u104 104),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4607 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,(R Z5509 u100 100),Z1392,Z1392⟩,⟨Z2332,Z6141,Z2332,Z2332⟩,⟨Z3445,Z7697,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4981 u14 14) u78 78),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1595,Z5641,Z1595,Z1595⟩,⟨(R u116 Z2602 116),Z6812,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R Z5256 u100 100),Z1062,Z1062⟩,⟨(R (R Z1842 u44 44) u52 52),Z5737,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2877,(R Z7130 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z339 7),Z4294,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5417,Z1224,Z1224⟩,⟨Z2049,Z5819,Z2049,Z2049⟩,⟨Z3257,(R Z7456 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4660,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨Z2413,Z6723,Z2413,Z2413⟩,⟨Z3519,(R Z7751 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1633 94),(R Z5662 u100 100),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u116 Z2649 116),(R Z6842 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R (R (R Z5023 u14 14) u78 78) u107 107),Z909,Z909⟩,⟨(R u65 Z1703 65),(R Z5682 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6887,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3927 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1107 94),Z5308,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z7192 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4478 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,Z5458,Z1282,Z1282⟩,⟨Z2136,Z5844,Z2136,Z2136⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4929 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z5589 u100 100) u107 107),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z7803 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5042 u14 14) u78 78),Z969,Z969⟩,⟨Z1756,(R Z5699 u100 100),Z1756,Z1756⟩,⟨Z2832,(R Z6961 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5362 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5788,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3030 57),(R Z7267 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4542,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),Z5492,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2212 u44 44),Z5861,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,(R Z7655 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4963 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1577,(R Z5621 u107 107),Z1577,Z1577⟩,⟨(R u121 Z2544 121),Z6786,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5206,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1791,(R Z5718 u107 107),Z1791,Z1791⟩,⟨Z2862,(R Z7085 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4115 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,Z5394,Z1202,Z1202⟩,⟨(R u71 Z2019 71),(R Z5804 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7404,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4616 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1425 84),Z5519,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6473 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,(R Z7733 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4985 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1601,Z5648,Z1601,Z1601⟩,⟨Z2626,(R Z6819 u28 28),Z2626,Z2626⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z5266,Z1072,Z1072⟩,⟨Z1874,Z5741,Z1874,Z1874⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7138,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4334 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,Z5425,Z1232,Z1232⟩,⟨Z2054,Z5825,Z2054,Z2054⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7474 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z615,Z4672,Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5550,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,Z6733,Z2426,Z2426⟩,⟨Z3531,(R (R Z7760 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z873,(R (R (R Z5001 u14 14) u78 78) u100 100),Z873,Z873⟩,⟨Z1638,(R Z5666 u100 100),Z1638,Z1638⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6848,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,(R (R (R Z5028 u14 14) u78 78) u107 107),Z928,Z928⟩,⟨Z1714,(R Z5686 u100 100),Z1714,Z1714⟩,⟨Z2764,(R Z6891 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z268 u14 14),Z3955,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u94 Z1116 94),Z5325,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1923,Z5776,Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R Z7210 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4488 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5470,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z5849,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4935 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R Z5597 u100 100),Z1554,Z1554⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6764,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5046 u14 14) u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1760 u100 100),(R Z5703 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2843,(R Z6994 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4084 u14 14) u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5792 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7297 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4554 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1379,Z5497,Z1379,Z1379⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5868,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3417,(R Z7668 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z4967 u14 14) u78 78) u100 100),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1584,Z5630,Z1584,Z1584⟩,⟨(R u121 Z2551 121),Z6792,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5723 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2866,Z7100,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5402,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2033,(R Z5810 u107 107),Z2033,Z2033⟩,⟨Z3231,(R Z7418 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z578 76),Z4644,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),(R Z5524 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6589,Z2401,Z2401⟩,⟨Z3489,(R Z7740 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4989 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1605,(R (R Z5654 u100 100) u107 107),Z1605,Z1605⟩,⟨(R Z2637 u52 52),(R Z6829 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3876,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z5272,Z1076,Z1076⟩,⟨Z1894,Z5748,Z1894,Z1894⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7152,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z5433,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7524 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨(R u94 Z1476 94),Z5564,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2435,(R Z6738 u28 28),Z2435,Z2435⟩,⟨Z3547,Z7770,Z3547,Z3547⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5009 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,(R Z5670 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2703 116),Z6855,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z5033 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1726,(R Z5691 u100 100),Z1726,Z1726⟩,⟨(R (R Z2770 u118 118) u125 125),Z6895,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4059 u14 14) u78 78),Z286,Z286⟩,⟨(R u7 Z1132 7),Z5350,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5780,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7233 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R Z4502 u100 100),Z436,Z436⟩,⟨(R u94 Z1320 94),(R Z5474 u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 Z2177 108),Z5853,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3375,(R Z7613 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4949 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5609,Z1558,Z1558⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5050 u14 14) u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1765,(R Z5707 u100 100),Z1765,Z1765⟩,⟨Z2850,Z7001,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4098 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5381,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5796 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z7355 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z509,Z4584,Z509,Z509⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨Z2310,Z5957,Z2310,Z2310⟩,⟨Z3427,(R Z7690 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4977 u14 14) u78 78),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1589,Z5636,Z1589,Z1589⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6808 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z1044,(R Z5248 u100 100),Z1044,Z1044⟩,⟨Z1825,Z5730,Z1825,Z1825⟩,⟨Z2873,Z7121,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z5407,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2042,(R Z5815 u107 107),Z2042,Z2042⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7439 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4652,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5530 u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2407,Z6716,Z2407,Z2407⟩,⟨Z3501,(R Z7745 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5658 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),Z6838,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3692⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1088,(R Z5279 u107 107),Z1088,Z1088⟩,⟨Z1899,(R Z5754 u107 107),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z7158 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4441,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1268 121),Z5441,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z5836,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩,⟨⟨(R Z647 u78 78),Z4716,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1485,Z5575,Z1485,Z1485⟩,⟨(R Z2448 u107 107),Z6742,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3564,Z7779,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5014 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1677 1),(R (R Z5674 u100 100) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6864 u104 104),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R (R Z5020 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),(R (R Z5679 u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6884,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨(R u57 Z2947 57),Z7181,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4470 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5452 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5841,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z7578 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4923 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5586,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2453 u107 107),Z6750,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,Z7795,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R (R Z5039 u14 14) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1744,(R Z5696 u100 100),Z1744,Z1744⟩,⟨Z2828,(R Z6936 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z296,(R (R Z4072 u14 14) u78 78),Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5356 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z5785,Z1957,Z1957⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4526,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1358,Z5487,Z1358,Z1358⟩,⟨Z2208,Z5858,Z2208,Z2208⟩,⟨Z3385,(R Z7649 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4956 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1564,Z5616,Z1564,Z1564⟩,⟨(R u121 Z2538 121),(R Z6783 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R Z5055 u14 14) u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨Z2856,(R Z7072 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4111 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z5388 u107 107),Z1184,Z1184⟩,⟨(R u7 Z1997 7),(R Z5801 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7378 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R Z4610 u107 107),Z519,Z519⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨Z2334,(R Z6409 u28 28),Z2334,Z2334⟩,⟨Z3446,(R Z7707 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z804,(R (R (R Z4982 u14 14) u78 78) u107 107),Z804,Z804⟩,⟨Z1597,Z5642,Z1597,Z1597⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6813 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z5257 u100 100),Z1064,Z1064⟩,⟨(R (R Z1843 u44 44) u52 52),Z5738,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2878,(R (R Z7132 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4302,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z5419 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2050,Z5820,Z2050,Z2050⟩,⟨(R (R Z3258 u125 125) u128 128),Z7461,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4662,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1461,Z5545,Z1461,Z1461⟩,⟨Z2418,Z6724,Z2418,Z2418⟩,⟨Z3521,(R Z7753 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1634 94),(R (R Z5663 u100 100) u107 107),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2665,(R (R Z6843 u28 28) u104 104),Z2665,Z2665⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R (R (R Z5024 u14 14) u78 78) u107 107),Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5683 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,Z6888,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3931,Z247,Z247⟩,⟨Z1108,Z5310,Z1108,Z1108⟩,⟨Z1920,Z5768,Z1920,Z1920⟩,⟨(R u121 Z2957 121),Z7195,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4479 u100 100) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5462,Z1288,Z1288⟩,⟨Z2145,Z5846,Z2145,Z2145⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4930 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5591 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6756,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3591,(R Z7809 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3791,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R (R Z5043 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,(R Z5700 u100 100),Z1757,Z1757⟩,⟨Z2834,(R Z6982 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4078 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5371,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5789 u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7273 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,Z4544,Z476,Z476⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨(R Z2213 u44 44),Z5862,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3412,Z7657,Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R Z4964 u14 14) u78 78),Z758,Z758⟩,⟨Z1578,(R Z5623 u107 107),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z6787,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5220,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5719 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2863,Z7088,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4116 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),(R Z5805 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7406 u104 104),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4618 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),(R Z5521 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6489,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4986 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1602,Z5650,Z1602,Z1602⟩,⟨Z2632,Z6821,Z2632,Z2632⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1073,Z5269,Z1073,Z1073⟩,⟨Z1879,Z5742,Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7140 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4336 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2055,Z5826,Z2055,Z2055⟩,⟨(R Z3263 u125 125),(R Z7491 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z620 u14 14),Z4682,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5553 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,Z6734,Z2427,Z2427⟩,⟨Z3534,(R (R Z7762 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z881,(R (R Z5004 u14 14) u78 78),Z881,Z881⟩,⟨Z1640,(R Z5667 u100 100),Z1640,Z1640⟩,⟨(R u116 Z2697 116),Z6849,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R (R Z5029 u14 14) u78 78),Z932,Z932⟩,⟨Z1715,(R Z5687 u100 100),Z1715,Z1715⟩,⟨(R (R Z2766 u118 118) u125 125),Z6892,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u14 14),Z3963,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u94 Z1119 94),(R Z5328 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7217 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),Z5471,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5850,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3359,Z7597,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4940 u14 14) u78 78) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,Z5598,Z1555,Z1555⟩,⟨Z2507,(R Z6769 u28 28),Z2507,Z2507⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),(R (R Z5047 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1761 u100 100),(R Z5704 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2846,(R Z6995 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4086 u14 14) u78 78) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5793 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R Z7322 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z486,Z4570,Z486,Z486⟩,⟨Z1381,Z5498,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5869,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3422,(R Z7679 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z4971 u14 14) u78 78),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1585,Z5632,Z1585,Z1585⟩,⟨Z2556,(R Z6796 u28 28),Z2556,Z2556⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5237,Z1025,Z1025⟩,⟨(R Z1817 u107 107),(R Z5724 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,(R Z7102 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),Z4216,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨Z2035,(R Z5812 u107 107),Z2035,Z2035⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7424 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4648,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 Z1431 84),(R Z5525 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z6597,Z2402,Z2402⟩,⟨Z3495,(R Z7741 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4990 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,(R Z5655 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2640 116),Z6831,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3877,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1077,Z5274,Z1077,Z1077⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨(R u57 Z2933 57),(R Z7153 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4416,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z5436,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z5833,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R (R Z7526 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z641,Z4704,Z641,Z641⟩,⟨(R u94 Z1478 94),Z5566,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2437,Z6739,Z2437,Z2437⟩,⟨Z3548,(R Z7771 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5010 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5671 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6858 u104 104),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z5034 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1729,(R Z5692 u100 100),Z1729,Z1729⟩,⟨(R Z2771 u125 125),(R Z6896 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,(R (R Z4064 u14 14) u78 78),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5352 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7243 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,(R Z4504 u100 100),Z440,Z440⟩,⟨(R u94 Z1331 94),(R Z5475 u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5854,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3376,Z7615,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4950 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,Z5612,Z1559,Z1559⟩,⟨(R u57 Z2521 57),(R Z6774 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5051 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1767,Z5711,Z1767,Z1767⟩,⟨Z2852,(R Z7011 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4099 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5382 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5797 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),(R (R Z7357 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z512,(R Z4594 u107 107),Z512,Z512⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z5969,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R (R Z7692 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4978 u14 14) u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1591,Z5638,Z1591,Z1591⟩,⟨(R Z2585 u54 54),Z6809,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5249 u100 100) u107 107),Z1046,Z1046⟩,⟨Z1831,Z5731,Z1831,Z1831⟩,⟨Z2874,(R Z7123 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),Z5409,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2044,(R Z5816 u107 107),Z2044,Z2044⟩,⟨Z3254,(R Z7445 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4654,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u84 Z1438 84),(R Z5531 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2408,Z6718,Z2408,Z2408⟩,⟨Z3503,(R Z7747 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5659 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z6839 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5283 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,(R Z5755 u107 107),Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R Z7164 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4442,Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5443 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5837,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3327,(R Z7534 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z649 u78 78),Z4722,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1487,Z5576,Z1487,Z1487⟩,⟨(R Z2449 u107 107),(R Z6743 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3566,Z7781,Z3566,Z3566⟩⟩,⟨⟨Z897,(R (R Z5015 u14 14) u78 78),Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z6866,Z2719,Z2719⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1700 65),(R Z5680 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6885,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1104 94),Z5300,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1911,Z5763,Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7183 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4474 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5453 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5842,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4924 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5587 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,⟨Z3575,(R Z7798 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R (R Z5040 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,(R Z5697 u100 100),Z1746,Z1746⟩,⟨Z2829,Z6939,Z2829,Z2829⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1145 7),(R Z5357 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5786,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7256 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4528,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1361,Z5488,Z1361,Z1361⟩,⟨Z2209,Z5859,Z2209,Z2209⟩,⟨Z3386,(R Z7651 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4958 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,(R Z5617 u107 107),Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z6784,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5056 u14 14) u78 78),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1787,Z5716,Z1787,Z1787⟩,⟨Z2859,Z7075,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4113 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,Z5391,Z1191,Z1191⟩,⟨(R u71 Z2016 71),(R Z5802 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7385,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4613 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1422 84),Z5515,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,Z6457,Z2336,Z2336⟩,⟨Z3469,(R Z7713 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4983 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1598,Z5644,Z1598,Z1598⟩,⟨Z2613,Z6815,Z2613,Z2613⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,Z5258,Z1067,Z1067⟩,⟨(R (R Z1844 u44 44) u52 52),Z5739,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2888,(R Z7134 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),Z4306,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),Z5421,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7463 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4666,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,Z5548,Z1464,Z1464⟩,⟨Z2423,(R Z6726 u104 104),Z2423,Z2423⟩,⟨Z3528,(R (R Z7754 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z859,(R (R (R Z4999 u14 14) u78 78) u100 100),Z859,Z859⟩,⟨(R u94 Z1635 94),(R Z5664 u100 100),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2693 116),(R Z6845 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R (R Z5026 u14 14) u78 78) u107 107),Z915,Z915⟩,⟨Z1706,(R Z5684 u100 100),Z1706,Z1706⟩,⟨Z2758,Z6889,Z2758,Z2758⟩⟩,⟨⟨Z263,(R Z3939 u107 107),Z263,Z263⟩,⟨(R u94 Z1110 94),Z5312,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1921,Z5774,Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R Z7197 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4484 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5464 u107 107),Z1296,Z1296⟩,⟨(R (R Z2157 u44 44) u46 46),Z5847,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3353,(R (R Z7592 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4933 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5592 u100 100),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6757,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3593,(R Z7834 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R (R Z5044 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,(R Z5701 u100 100),Z1758,Z1758⟩,⟨Z2836,(R Z6992 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4080 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5373 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5790 u107 107),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4545,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1375,Z5495,Z1375,Z1375⟩,⟨(R u108 Z2280 108),Z5864,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3413,Z7659,Z3413,Z3413⟩⟩,⟨⟨Z768,(R (R Z4965 u14 14) u78 78),Z768,Z768⟩,⟨Z1579,Z5626,Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R Z6788 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5225,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1814 u100 100),(R Z5721 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2864,(R Z7090 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4120 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),Z5398,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5806 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7413 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4624,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5522 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6549 u28 28) u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3475,(R (R Z7736 u28 28) u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4987 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1603,Z5652,Z1603,Z1603⟩,⟨(R Z2634 u52 52),Z6822,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3874,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1074,Z5270,Z1074,Z1074⟩,⟨Z1885,Z5743,Z1885,Z1885⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7145,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨Z3317,(R Z7522 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z621 u14 14),Z4686,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u94 Z1474 94),(R Z5557 u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2430,Z6735,Z2430,Z2430⟩,⟨Z3545,(R Z7767 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z882,(R (R Z5005 u14 14) u78 78),Z882,Z882⟩,⟨(R u94 Z1646 94),(R Z5668 u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6851 u104 104),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5030 u14 14) u78 78),Z935,Z935⟩,⟨Z1723,(R Z5688 u100 100),Z1723,Z1723⟩,⟨(R (R Z2767 u118 118) u125 125),Z6893,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4055 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1125 u118 118),Z5338,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,Z5778,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7222 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4494 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5472,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2164 108),Z5851,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,Z7605,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4944 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,Z5602,Z1556,Z1556⟩,⟨(R u57 Z2509 57),Z6771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩⟩,⟨⟨⟨Z35,Z3808,Z35,Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5048 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1762 u100 100),(R Z5705 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2848,(R (R Z6996 u28 28) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4088 u14 14) u78 78) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5379,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z5794 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4578,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5871,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3424,Z7686,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4972 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1586,Z5633,Z1586,Z1586⟩,⟨Z2560,(R Z6801 u104 104),Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z5245,Z1028,Z1028⟩,⟨Z1819,Z5725,Z1819,Z1819⟩,⟨Z2869,Z7115,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z333 71),Z4228,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),Z5405,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2036,(R Z5813 u107 107),Z2036,Z2036⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7434 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4649,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5526 u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2404,Z6713,Z2404,Z2404⟩,⟨Z3498,(R Z7742 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5656 u100 100),Z1614,Z1614⟩,⟨(R u116 Z2642 116),Z6832,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3878,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1079,Z5275,Z1079,Z1079⟩,⟨Z1897,Z5752,Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z7155,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4421 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),Z5834,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R Z7528 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z644,Z4713,Z644,Z644⟩,⟨(R u94 Z1481 94),Z5570,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2441,Z6740,Z2441,Z2441⟩,⟨Z3550,Z7775,Z3550,Z3550⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5012 u14 14) u78 78) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5672 u100 100) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6860,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5035 u14 14) u78 78),Z943,Z943⟩,⟨Z1734,(R Z5693 u100 100),Z1734,Z1734⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨Z292,(R (R Z4067 u14 14) u78 78),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5353 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5782,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z450,(R Z4508 u100 100),Z450,Z450⟩,⟨(R Z1338 u122 122),(R Z5479 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨Z3380,(R Z7645 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4952 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,Z5613,Z1560,Z1560⟩,⟨(R u57 Z2522 57),Z6779,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R (R Z5052 u14 14) u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1768,Z5712,Z1768,Z1768⟩,⟨Z2853,Z7046,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4102 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5383 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5798 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7359 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4602 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,Z5506,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z6001,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7694 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z4979 u14 14) u78 78) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1592,Z5639,Z1592,Z1592⟩,⟨(R (R Z2586 u52 52) u54 54),Z6810,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5250 u100 100),Z1049,Z1049⟩,⟨(R (R Z1839 u44 44) u52 52),Z5732,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2875,(R Z7128 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z337 7),(R Z4278 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5413,Z1222,Z1222⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,⟨Z3255,(R Z7446 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4656,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u76 Z1439 76),Z5532,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2409,Z6720,Z2409,Z2409⟩,⟨Z3505,(R Z7748 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5660 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2646 116),(R Z6840 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5285,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,(R Z5758 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z7166 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4458,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5444 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7541 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u78 78),Z4724,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨(R Z2450 u107 107),Z6745,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3568,Z7784,Z3568,Z3568⟩⟩,⟨⟨Z899,(R (R Z5016 u14 14) u78 78),Z899,Z899⟩,⟨(R u65 Z1692 65),(R (R Z5676 u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6868,Z2731,Z2731⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32686 ok32686)
