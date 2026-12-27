import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s41637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 999883785980543002) (lf 57349)) (node (lf 4228112407) (lf 109960491941960) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 112162669690938) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 8265123239698251857992) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187435657) (lf 3359091) (lf 855777393594843178) (lf 110511187435657)) (node (lf 12148056227) (lf 1116976278524887064) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 8043618184630142189620) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 7453151213295266594824) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715081) (lf 117656804573212) (lf 999913472794427462) (lf 10805715081)) (node (lf 103915460010125) (lf 1117004867975446552) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 8486367065097252634678) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147447) (lf 87970325725196) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 900819990360948790) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517749035156) (lf 954868679756480540) (lf 99517749035156) (lf 99517749035156)) (node (lf 120960574849172) (lf 8486466146488078221370) (lf 120960574849172) (lf 120960574849172)) (node (lf 3293455) (lf 81369766608916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3227975) (lf 127554087092256) (lf 1204359)) (node (lf 35736342749209) (lf 1008922874092453972) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421873) (lf 954873083708735560) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364418639) (lf 117661435412566) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 909823887658270768) (lf 1206973497100812292)) (node (lf 56628540203047) (lf 7084360455804573614104) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 7896107282434980642868) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 738665110377365512) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013723795) (lf 13691617419) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 8486511163792654336024) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 112162400878646) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 127552744914956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48930482233353) (lf 112162668757003) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161190) (lf 123158993305628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951382) (lf 8486403099391829803072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 96767089967126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 114360215797796) (lf 4630618117)) (node (lf 123705863954585) (lf 1008926172627337306) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644342851) (lf 1008922876307046484) (lf 6644342851) (lf 6644342851)) (node (lf 1843297) (lf 8486484175180238897236) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 837753102903230488) (lf 14898937926) (lf 647215)) (node (lf 11879620745) (lf 819738703521300504) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035209) (lf 954862085505450036) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 837768490630152203) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 11543756828) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 1035927978309894198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884026638398) (lf 6125012668180596998164) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50029859676187) (lf 112163072041024) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 1035947767908483100) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 8043744292016778559552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 1044917583902081046) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3539291) (lf 127554489745446) (lf 188423)) (node (lf 3422871587) (lf 126452897923174) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 126455380951142) (lf 13490495683) (lf 13490495683)) (node (lf 1153045214564942032) (lf 1117010363788755030) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7600842271574581133446) (lf 1116976279800709144) (lf 1044939574134489150) (lf 7600842271574581133446)) (node (lf 102815948431523) (lf 8265006119719660945432) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 7084387493895012302902) (lf 13893198019) (lf 13893198019)) (node (lf 663601) (lf 1044909887320686600) (lf 663601) (lf 663601))) (node (node (lf 954862087250813060) (lf 1008905281906409524) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170899) (lf 954863182198259740) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 900822188511789114) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 765693306419363860) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 1116998269764829248) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 981883686356729908) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558295504352788506) (lf 981896882375311432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 104463939911706) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 7674593220167616217120) (lf 548869)) (node (lf 10805829783) (lf 119860458373131) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299327662) (lf 1008908582655885370) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3375481) (lf 999892582073565226) (lf 1138699)) (node (lf 12148121765) (lf 837764098891923480) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 837768495193604148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 5682272789415183171592) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027071633) (lf 136348502523932) (lf 130849266401350) (lf 14027071633)) (node (lf 846771849111306380) (lf 8265096191712208519192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 7822320307239519846454) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 91268860657676) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 954863182198259723) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 1035933474257109020) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 981886981804605498) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 999880487445659668) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3408201) (lf 87966836375584) (lf 1597579)) (node (lf 35736342732817) (lf 116557293273172) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744801) (lf 1035937877001551944) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195727) (lf 119860458668122) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 774698310208405636) (lf 83571943604235) (lf 12751257662) (lf 774698310208405636)) (node (lf 11745419427) (lf 7896017195049270280216) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745221) (lf 9150485879449511854132) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 747672310840082440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 117659288002646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 1116976278928293912) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 9150539923744552026166) (lf 6510223433) (lf 6510223433)) (node (lf 140754200477928) (lf 76971720097804) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88520954929301) (lf 1008908580172857402) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 963886874261880860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 963882483328925760) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 111060741341206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 909817290588504100) (lf 9463472261)) (node (lf 123708011454617) (lf 1117012563684425818) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 981902378054402134) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 9150593983432754987092) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1302673) (lf 900803493189845003) (lf 13959364688) (lf 1302673)) (node (lf 96768164659336) (lf 7822257240352062128152) (lf 96768164659336) (lf 96768164659336)) (node (lf 127556839309448) (lf 9150548929844295155764) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438291535) (lf 8191210127429340741640) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516071190675) (lf 900818890580885556) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 900818886352863260) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 7822284280641524072506) (lf 5839167571) (lf 5839167571)) (node (lf 141303889002688) (lf 693635712381304852) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 954868683447631936) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844155546) (lf 1117015860944044060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426767385) (lf 8265123235300205346880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 720660607472500762) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3277151) (lf 855775194571587622) (lf 1237127)) (node (lf 11476967587) (lf 94568200765464) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 7379517383576880857140) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564843680) (lf 9150621008329054142554) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288473613) (lf 98959536390155) (lf 8191291221909447508030) (lf 3288473613)) (node (lf 12550791339) (lf 918844285347495960) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 7896044233139708969014) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 1116991672695062580) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 100064014286876) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1008918479200059450) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305635348) (lf 105561572507659) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956079) (lf 98967590256692) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 112163608838216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 10335485978) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 765699903489130528) (lf 548883)) (node (lf 12819095707) (lf 126457528541286) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 112163072344128) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034719) (lf 981901280690258004) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 614411) (lf 3473785) (lf 114361021104176) (lf 614411)) (node (lf 1482917) (lf 954857689203769368) (lf 1482917) (lf 1482917)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365787996326) (lf 84671522357256) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1543675923) (lf 98967589650443) (lf 999913472794493008) (lf 1543675923)) (node (lf 3288719399) (lf 8043744270026546003992) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8486403093894271664182) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 765688907164893196) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1035927976698888203) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 954873077803057180) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 9150620990736868098106) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 693636811892932630) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 999887084515426336) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 1035945571099918422) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151792) (lf 117661435789398) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 122610245099727) (lf 126457528434790) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 918828891447050372) (lf 83571943637016) (lf 122058542137406) (lf 918828891447050372)) (node (lf 15503646887) (lf 9150395792063801491480) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 1035940076561678388) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040041) (lf 792708307113869320) (lf 2040041) (lf 2040041))) (node (node (lf 29139004465171) (lf 126455380754443) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 109962706092060) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 963870384271835190) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 999876089399148556) (lf 2105565) (lf 2105565))) (node (node (lf 720660063086346376) (lf 1116994970222805003) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814629402) (lf 1117009263874179100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882121) (lf 1117004870659801152) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 127553416003606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 96768163708966) (lf 10000375941)) (node (lf 1008911880453079192) (lf 1035951066443415563) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734143692867) (lf 117659287928918) (lf 46734143692867) (lf 46734143692867)) (node (lf 1585320401054597152) (lf 1117009264277127252) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1433739) (lf 954846689523597323) (lf 14898937944) (lf 1433739)) (node (lf 127555161342088) (lf 8486340027006813945880) (lf 127555161342088) (lf 127555161342088)) (node (lf 12175256455500754599946) (lf 9150566944242804670516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909417) (lf 7674728314962298044424) (lf 909417) (lf 909417))) (node (node (lf 117108257235077) (lf 954862082686615563) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 1008905279020367900) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 8486367067296275890234) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 981890281211904064) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 136347898544156) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297449857048) (lf 8486511185782886891584) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162411) (lf 738675007189975066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 936839987864404006) (lf 9739988966106397196292)) (node (lf 12013887651) (lf 864774695634042904) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 8264961099116549947444) (lf 13490495621) (lf 13490495621)) (node (lf 15637979301) (lf 1035951068054077536) (lf 15637979301) (lf 15637979301))) (node (node (lf 5435957257) (lf 100059182235659) (lf 1044939574134636606) (lf 5435957257)) (node (lf 103915728511147) (lf 8265042148516679974936) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 9150422830154240180278) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 675616914617319436) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 98964502642699) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 954865381221548060) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531270608053633044) (lf 7896161328929044070458) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 9932832788) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 981894678989979720) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 112162401255478) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867210) (lf 8486457146985404858440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408183) (lf 7231979445490303877146) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 10737991712) (lf 1138821)) (node (lf 14966841503) (lf 13691314302) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 1008911881190768704) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909938767) (lf 116561923784788) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1663115) (lf 3219847) (lf 130853695766576) (lf 1663115)) (node (lf 12148056197) (lf 1116987275789402136) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 9150449850652492824628) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 720650713075810312) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 109962706092039) (lf 1044957166320730200) (lf 10403094675)) (node (lf 4228243499) (lf 963853891597418520) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 981896881167351862) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 9395814412) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 100064014286859) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 1117002666804314140) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060220809366) (lf 7822320312737077985344) (lf 122060220809366) (lf 122060220809366)) (node (lf 3408153) (lf 90170020102166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 93469494558756) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 1117010363385823243) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620096835744) (lf 136353133461624) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1008928926708973726) (lf 8486466160781729382484) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 385041) (lf 810731504870522904) (lf 13154058308) (lf 385041)) (node (lf 15637733541) (lf 7379517368183718068248) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485861384) (lf 8043735278220454035508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1949898) (lf 9127378952) (lf 1949898) (lf 1949898))) (node (node (lf 46731190542357) (lf 11543756811) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477615) (lf 119858310889500) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 8486511180285328752694) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438225983) (lf 82473304375316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87971199107208) (lf 102263910547514) (lf 87971199107208) (lf 87971199107208)) (node (lf 105016045559963) (lf 1035945568885194780) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 8265096213702441074752) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 909809594007109654) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 111061815083046) (lf 13221666949)) (node (lf 1335331) (lf 123154631475296) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 119858311184474) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025113761) (lf 9150593984532266614870) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695879) (lf 1008889888475185176) (lf 130857453863016) (lf 1695879)) (node (lf 1342097980609806346) (lf 918839887300919320) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 13893214411) (lf 1008905281033994292) (lf 13893214411) (lf 13893214411)) (node (lf 7449944113) (lf 1044909887320539144) (lf 7449944113) (lf 7449944113))) (node (node (lf 954846693886673028) (lf 981883680853491723) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959873587) (lf 837769590141796380) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 7822320309438543102010) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 738671708655091732) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 1008911878976176192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685058221) (lf 900818893063913524) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1035933475868033088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 93468823470106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143287027277830) (lf 3539297) (lf 104465013653546) (lf 9740205143287027277830)) (node (lf 160531180961796) (lf 963853888912588824) (lf 160531180961796) (lf 160531180961796)) (node (lf 14295801989) (lf 7379535397975390371892) (lf 14295801989) (lf 14295801989)) (node (lf 15570862244) (lf 5534689829625983565832) (lf 15570862244) (lf 15570862244))) (node (node (lf 9731940489) (lf 109960223064092) (lf 909834882774548548) (lf 9731940489)) (node (lf 103915460059277) (lf 963882480644571160) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769924) (lf 7822284278442500816950) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023543) (lf 84671790792716) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 837769590141796363) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995733) (lf 1116994970222805020) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960574963908) (lf 9150539925943575281722) (lf 120960574963908) (lf 120960574963908)) (node (lf 3162383) (lf 855765298966937620) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1117002667811340360) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405495) (lf 1116992774689718326) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 8265105225299742343240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391803) (lf 909811792090808346) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90170691190816) (lf 90117)) (node (lf 6375596055) (lf 116561923440651) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 954865387127341114) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 8486484168583169130568) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490069641) (lf 3391859) (lf 882798991359115306) (lf 13490069641)) (node (lf 1351843) (lf 83571339657240) (lf 1351843) (lf 1351843)) (node (lf 56630687883331) (lf 8264979113515059462196) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 7674512142180183867400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456905) (lf 119852807454727) (lf 1044949469739221062) (lf 11879456905)) (node (lf 846773498580123812) (lf 112160387612696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7010483400919983849484) (lf 8523800679) (lf 8523800679))) (node (node (lf 6715326495144419672198) (lf 112162400952374) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846776247694688404) (lf 963875879145439260) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 9150548933142830039098) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 999880487445512212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3260743) (lf 130852622024736) (lf 1335431)) (node (lf 53330676293663) (lf 1035944469373550603) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 963880282963492936) (lf 106115691421857) (lf 106115691421857)) (node (lf 105784551419033653416149022) (lf 1008926176989413466) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1206980094371930122) (lf 3441023) (lf 936845485422542896) (lf 1206980094371930122)) (node (lf 10846928735012479320070) (lf 7379508360984463310872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 8043681235024925491252) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016103) (lf 7453223270889304653832) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 116559775956999) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 9150593950447406153752) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7896161326730020814902) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 855760899712466956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454868) (lf 954865381221548043) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107989974220161174) (lf 126457528238108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 9150485886046581620800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 792716003695263766) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 11006574628) (lf 2483200005)) (node (lf 123708011454623) (lf 1035947767908483083) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 1035944474071318612) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 9150566961834990714964) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 864774695634010119) (lf 15570108486) (lf 81605370723245044590002182)) (node (lf 15637815461) (lf 7084387477402337886232) (lf 15637815461) (lf 15637815461)) (node (lf 127557309112516) (lf 8043744285419708792884) (lf 127557309112516) (lf 127557309112516)) (node (lf 8523735143) (lf 855758700689211400) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801122309) (lf 837768496066019380) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460911) (lf 819754091852234780) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322158224) (lf 1116992771602710582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018081) (lf 84672327663636) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 112163071459339) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816351084699) (lf 1117012562409111580) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 8265105220901695832128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309861) (lf 8560289131788860375062) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3162463) (lf 130853024677926) (lf 319495)) (node (lf 6644097059) (lf 126452293746699) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 136350985601144) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714698912) (lf 8486511200076538052698) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187857) (lf 83571944439832) (lf 1071961172301365310) (lf 1187857)) (node (lf 11611234467) (lf 8486367048604578218008) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 7379535399074901999670) (lf 14698537163) (lf 14698537163)) (node (lf 7047094321) (lf 5534689831825006821388) (lf 7047094321) (lf 7047094321))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 981884780365135900) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 954875283671515194) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 96766955749396) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1116998268757737483) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 1008905284121002036) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 1008918480139583560) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309873) (lf 10335338522) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 747685504979615776) (lf 155659)) (node (lf 12819112095) (lf 119860458774618) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327646) (lf 1116994973712973882) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690034775) (lf 1008916276150272072) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 106507) (lf 3408249) (lf 104465416306736) (lf 106507)) (node (lf 11611185285) (lf 864785696656195608) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 7379562419573154644020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 6493929528659879837704) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 136347495137291) (lf 936859779073704010) (lf 14027202705)) (node (lf 846773498580074636) (lf 8486457120597125791768) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 7896107283534492270646) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 747674508655378444) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 963870384875814966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 1116998268757737500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 8486511182484352008250) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 1044916484390453268) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3457353) (lf 999887084515278880) (lf 1335443)) (node (lf 53328528777233) (lf 116556688949259) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 1117002670294368328) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195679) (lf 1117015866581385312) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918813498284261508) (lf 9328361479) (lf 111063425695806) (lf 918813498284261508)) (node (lf 12282290339) (lf 8043591147639215128600) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 900818889976905780) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 93467615510536) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 117659287601163) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 98967589650460) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 954863185017077814) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181909238) (lf 999876089399001100) (lf 17181909238) (lf 17181909238))) (node (node (lf 84122774184073) (lf 1008908580441292858) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 981901273039798300) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 981896881838440512) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375389) (lf 114359276273686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 999889283538681892) (lf 10000343173)) (node (lf 123708011454609) (lf 119855828156506) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1008923975818674262) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 1008922873220038740) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1433745) (lf 900803497686532120) (lf 122059750096976) (lf 1433745)) (node (lf 127555161342116) (lf 7896044216647034552344) (lf 127555161342116) (lf 127555161342116)) (node (lf 127557309112456) (lf 963869284760207412) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040911055) (lf 8560145008904202862600) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 112162266734644) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 112162266054684) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 7896071256936496496698) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 8191048004439824875540) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 963875882433953856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 123153758814236) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103971162662587912732344344) (lf 8486484164185122619456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260711) (lf 720660608680460314) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3318163) (lf 8560145025396877279270) (lf 1368199)) (node (lf 12013838499) (lf 810731499300290584) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 918834391621746740) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214430625952) (lf 1035947769519194202) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5435957261) (lf 98965375057948) (lf 8560226103384309628990) (lf 5435957261)) (node (lf 12550758563) (lf 7822320290746845429784) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 8043618185729653817398) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 666609715362562060) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 1116991671687872523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 864793387331960860) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1035940076964331578) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 9932685332) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635340) (lf 112163608911944) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 837769597792239670) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 7896161336625625464904) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 122056126218266) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 96767761055776) (lf 548899)) (node (lf 14966579355) (lf 136353133158520) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 954868685662224448) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 1008922878454530132) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1155211) (lf 3506553) (lf 11811881008) (lf 1155211)) (node (lf 1351813) (lf 963864888458526744) (lf 1351813) (lf 1351813)) (node (lf 57729259987013) (lf 8043645206227906461748) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857454854310) (lf 693629114103578632) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 1812111379) (lf 100067101294603) (lf 1044949469739286608) (lf 1812111379)) (node (lf 4228259887) (lf 8265105198911463276568) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 9150485880549023481910) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 765688908372852748) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 1116992772206690358) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 963880277192015900) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 1035930177333149754) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 87970996813846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1044923081460219936) (lf 1089541)) (node (lf 53330676293649) (lf 1035945568885194763) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620231151776) (lf 119860459044954) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 122610245099679) (lf 136353133084792) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 139275) (lf 83572212072472) (lf 127556100358206) (lf 139275)) (node (lf 8486322024707295297670) (lf 810731504266543128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1117004869854494772) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908937) (lf 8781442887394336833544) (lf 1908937) (lf 1908937))) (node (node (lf 46731190509587) (lf 136350985674872) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 13691617308) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 8265123229802647207990) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 1044912086343942156) (lf 2105533) (lf 2105533))) (node (node (lf 720660063086346376) (lf 102263037575175) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 116556688949276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48934106505241) (lf 112163071967296) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522845) (lf 855766397270605846) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 104464745218086) (lf 11074117765)) (node (lf 1008911880453079184) (lf 1117015861950873696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1459212463588810818) (lf 1008926174841929818) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 123710025212113) (lf 8486484176279750525014) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695883) (lf 954846693215076376) (lf 15570108504) (lf 1695883)) (node (lf 127555161325704) (lf 9150422813661565763608) (lf 127555161325704) (lf 127555161325704)) (node (lf 1486230763019452426) (lf 981883683269722164) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 909393) (lf 882780299661443080) (lf 909393) (lf 909393))) (node (node (lf 117110136316053) (lf 954862086377865268) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 1035926877187244060) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 9150449853951027707962) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 720657308937617428) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 1008911876090232839) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 819754099771097140) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 91269800181786) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 999890383050309670) (lf 79791760533807327459983364)) (node (lf 801734203301724323) (lf 900803493189877784) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14295867589) (lf 9150404814656219037748) (lf 14295867589) (lf 14295867589)) (node (lf 1900740) (lf 1117015861346893920) (lf 1900740) (lf 1900740))) (node (node (lf 3288604689) (lf 102258473926663) (lf 1071961172301512766) (lf 3288604689)) (node (lf 97318390292621) (lf 9150485864056349065240) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 837769594705231926) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 675616915825278988) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 98965375664180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 963872580610506780) (lf 169328347856916) (lf 169328347856916)) (node (lf 1531272257522401300) (lf 8043735281518988918842) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 122055723565076) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1008916276754251848) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 954863188104085558) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867162) (lf 9150539933640156676168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 855768597501820954) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 114359947362336) (lf 1204357)) (node (lf 1318945) (lf 963886877550231636) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 1116998272247857216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451415) (lf 1008923977966157910) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1155085) (lf 3416479) (lf 855780692129726512) (lf 1155085)) (node (lf 1368103) (lf 94568201568280) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 864790092957876276) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 8191075019440519381000) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 109962706092043) (lf 1071984262045827160) (lf 12013707411)) (node (lf 7449468971) (lf 8265123213309972791320) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1008918478931623990) (lf 14966989007) (lf 14966989007)) (node (lf 1117028512710705334) (lf 114358605185036) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619751945) (lf 864793392096739386) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 109959619084316) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 7896107289032050409536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3424537) (lf 738672808166719510) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 792723700276658212) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 117656804900950) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 13691617406) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 9150548947436481200212) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 647185) (lf 810731505138958360) (lf 127556503011396) (lf 647185)) (node (lf 11879637129) (lf 918834389742698520) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035269) (lf 8265096207105371308084) (lf 128107132035269) (lf 128107132035269)) (node (lf 1949866) (lf 114358336749576) (lf 1949866) (lf 1949866))) (node (node (lf 29138736029701) (lf 819754097288069172) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362477585) (lf 123156845821980) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322191048) (lf 9150593966940080570422) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884563640414) (lf 675621312663830548) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87971199090824) (lf 900825483422728199) (lf 87971199090824) (lf 87971199090824)) (node (lf 103916399583387) (lf 1117010363385823260) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332377) (lf 8486457142587358347328) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 936831191771381782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 114360350015526) (lf 13221798021)) (node (lf 2617548835) (lf 1117019160485757030) (lf 2617548835) (lf 2617548835)) (node (lf 1459212463387459588) (lf 1117015864433901664) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 141302345490593) (lf 1008923972731666518) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1433759) (lf 1035911486239457304) (lf 936853181466984510) (lf 1433759)) (node (lf 1342104577880973322) (lf 7822284261949826400280) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120410282221763) (lf 9150620987438333214772) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449747505) (lf 936823495189987336) (lf 7449747505) (lf 7449747505))) (node (node (lf 954862087250813074) (lf 981883684142137396) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282405043) (lf 864791188308672540) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 7896107285733515526202) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 1035933476472012864) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 864795044787683500) (lf 112162267037748) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558297154224275530) (lf 1116998269160849472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326251) (lf 765696603746287642) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10268778629) (lf 3457383) (lf 11409080362) (lf 10268778629)) (node (lf 1315079680977813508) (lf 981868287690506264) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7822338331541218279556) (lf 918836590645035060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 5682263782215928414216) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 13690437643) (lf 936856480538820676) (lf 10805715085)) (node (lf 103915728511141) (lf 981896879154085912) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 7896071254737473241142) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985504407) (lf 864791193073483830) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 102263037575196) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960574963860) (lf 954865384040333370) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211535) (lf 882786895523250196) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1117002668079775816) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 100067101884470) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 8486466154184659615816) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 84668301492250) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 738678305724858400) (lf 155653)) (node (lf 6375858207) (lf 117661435486294) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 963872586382098490) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 9150566955237920948296) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490135177) (lf 3424627) (lf 909820589123387434) (lf 13490135177)) (node (lf 11611185315) (lf 810742501127651352) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 8486340042399976734772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 666607517547266056) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940553) (lf 119856096296988) (lf 122052099637318) (lf 14026940553)) (node (lf 792728653582860428) (lf 7896161310237346398232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 864791192469504054) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 720652910891106316) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 112162400288779) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241058964) (lf 981890277923356700) (lf 103366241058964) (lf 103366241058964)) (node (lf 52232775721031) (lf 963872583295090746) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 909808494495481876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3293511) (lf 855771896036704288) (lf 1597575)) (node (lf 35736342732825) (lf 1117009264881107028) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 981894681473007688) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424395685918) (lf 1035947774753685594) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 112711552868493) (lf 3506559) (lf 1044931877553242160) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 918833290231054360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 8265042163909842763828) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 8781388844198808289288) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 116559776374868) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 1008889887871205400) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8043735279319965663286) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 855760900920426508) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10330573015638421454856) (lf 963872583899070522) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1107986125593821334) (lf 136353133035548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 900825487046672448) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 104463671476246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 855774095059959844) (lf 4630683653)) (node (lf 106113677861009) (lf 1117012563415990362) (lf 106113677861009) (lf 106113677861009)) (node (lf 6644392003) (lf 1117009267364134996) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 981901275455766612) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187979) (lf 864774700399067160) (lf 15972810822) (lf 1187979)) (node (lf 15637717129) (lf 7379535382582227583000) (lf 15637717129) (lf 15637717129)) (node (lf 114362699776136) (lf 8265105214304626065460) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449927727) (lf 7674701293364533772296) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 864790093561856052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 837768490630152220) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229187940496) (lf 7379562422871689527354) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018049) (lf 7010456383720266088468) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 112163072073792) (lf 50029725442067) (lf 50029725442067)) (node (lf 855787295844221098) (lf 119855223881756) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287234073) (lf 9150548936441364922432) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 87971265249306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3211615) (lf 855775193363628070) (lf 581639)) (node (lf 6644129827) (lf 136348502573176) (lf 6644129827) (lf 6644129827)) (node (lf 13758931139) (lf 6863008549512073887796) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214564941984) (lf 9150593986731289870426) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1140957193) (lf 11542953995) (lf 909831584239665214) (lf 1140957193)) (node (lf 12550774955) (lf 9150449835259330035736) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 918836590779252790) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 6124985642184786214924) (lf 974947) (lf 974947))) (node (node (lf 47830433718291) (lf 1035926877187244043) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 1008906378532012060) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 963882482926272570) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 792714904183635988) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 1035926881885274164) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350171) (lf 1035940077903855688) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375413) (lf 111061009776666) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 8191102054232423186464) (lf 548875)) (node (lf 14966595743) (lf 123158993625184) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 102266125140026) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 1035937873914544200) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 221195) (lf 3424633) (lf 107763951239216) (lf 221195)) (node (lf 1417381) (lf 900814493675225112) (lf 1417381) (lf 1417381)) (node (lf 1646665) (lf 918839889179967540) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 82472499068936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7674638256168252833928) (lf 136348770959388) (lf 999910174259609674) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8043681236124437119030) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7453232280287582666764) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 963870385144250422) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 105561572507676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 9150593969139103825978) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 84672461881366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3162443) (lf 909815091565248544) (lf 1597587)) (node (lf 53330676293661) (lf 981902375571374166) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 109962706534472) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162959) (lf 123158993551456) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7527046280383705464964) (lf 117656804573195) (lf 114361960628286) (lf 7527046280383705464964)) (node (lf 12282355879) (lf 8264952076524132401176) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 981896881033134132) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 96766150443016) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944596496403) (lf 119858310889483) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226795) (lf 100067101294620) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 8265105215404137693238) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712122600) (lf 909804096448970764) (lf 16712122600) (lf 16712122600))) (node (node (lf 88520954929289) (lf 1035930175722176523) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 1008922871206674460) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 1008918479602712640) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391773) (lf 10067050518) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 1071946878650351652) (lf 11074084997)) (node (lf 864779649745617040) (lf 119856096591962) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 115462278512835) (lf 1035945573582946390) (lf 115462278512835) (lf 115462278512835)) (node (lf 1585320401457315872) (lf 9150621005030519259220) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695889) (lf 112160387686424) (lf 127557308317776) (lf 1695889)) (node (lf 1044931881714614408) (lf 8043618169236979400728) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8781505937789120135176) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 112162266054667) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 954862082686615580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 8043645209526441345082) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 6125039689778361270292) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 963875882702389312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 1117019159478976540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048106303450790821912) (lf 9150566950839874437184) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3309863) (lf 90170288537626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342687) (lf 8781505954281794551846) (lf 1122313)) (node (lf 11476983971) (lf 819738698689249304) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 7822239241346715402292) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024067) (lf 1117012562812010586) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 100059182235655) (lf 8781587032269226901566) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 7896107267041817853976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 8264979114614571089974) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 666609716570521612) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1116991672963498036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 900822184887795740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522516036) (lf 1117004870257147962) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 111060607123476) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 954873081225707592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 864791195556511798) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 8043735289215570313288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 127553684439066) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 792721501253402656) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 136353133035531) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 963875884916981824) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701903) (lf 1035944476218802260) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1269899) (lf 3539321) (lf 122057602613296) (lf 1269899)) (node (lf 12148121765) (lf 981879286968041496) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255501365414) (lf 693629115311538184) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 1812127763) (lf 102266124582923) (lf 1071971067906162768) (lf 1812127763)) (node (lf 7449485359) (lf 8486466127796380549144) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 900819989488533558) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 792710506137124876) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 1116992771199516683) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 1008916274136809500) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 1116994970625966138) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293463) (lf 720658409657204758) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3342667) (lf 8560289137286418513952) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 1035945571368353878) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 123158993928288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1008928926708973774) (lf 8043744303011894837332) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 139271) (lf 94568201642008) (lf 130854635290686) (lf 139271)) (node (lf 11879637157) (lf 6863008534118911098904) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485877828) (lf 112162266660916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016073) (lf 104462731952136) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801122323) (lf 136350985551883) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 116559775957020) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 9150566945342316298294) (lf 123709085556937) (lf 123709085556937)) (node (lf 1810621) (lf 5682272796012252938260) (lf 1810621) (lf 1810621))) (node (node (lf 87971199107220) (lf 102263642112058) (lf 87971199107220) (lf 87971199107220)) (node (lf 1414162721943142426) (lf 981902372551442460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882073) (lf 7896161332227578953792) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178785) (lf 855766398478565398) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 107763280150566) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 1117015860944044043) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953868501719538221060) (lf 1035947772606201946) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025212065) (lf 9150566962934502342742) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1302663) (lf 963853892201398296) (lf 15972810840) (lf 1302663)) (node (lf 1400875) (lf 837753102030815256) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 8486511179185817124916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909361) (lf 936823494653034504) (lf 909361) (lf 909361))) (node (node (lf 117110136283269) (lf 963869285364187188) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 1116991671687872540) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 864793391492759610) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 720657310145576980) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 1008911878707740736) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559221) (lf 837768498280611892) (lf 12953559221) (lf 12953559221)) (node (lf 52232909905995) (lf 1008911878103760960) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 747682205236772890) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 1044926379995103270) (lf 9740205138888510980100)) (node (lf 1351717) (lf 112160386809880) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 819754096684089396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1900708) (lf 1117019159881777254) (lf 1900708) (lf 1900708))) (node (node (lf 5436088337) (lf 102258473926667) (lf 8781695118660283990078) (lf 5436088337)) (node (lf 103915460059301) (lf 900803496814116888) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 7379562420672666271798) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 87421443301523) (lf 837769590141796359) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387137825643986964) (lf 981886979388424220) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 8265096210403906191418) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 127553281785876) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 1035937874518523976) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 981884785868357686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253801626) (lf 954873080621727816) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 882790194058133530) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 10738139168) (lf 1335429)) (node (lf 18144022470681) (lf 981901276328181844) (lf 18144022470681) (lf 18144022470681)) (node (lf 1441187619047604256) (lf 105564660023360) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451407) (lf 1035945575730430038) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 882802289893998640) (lf 9887580933094851559428)) (node (lf 30239724199971) (lf 6715425574329711493144) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745223) (lf 918844287226544180) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274569) (lf 6125057697579801018376) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161191059) (lf 13691617415) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 9150566928849641881624) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1035940076695896118) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 9395961868) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 864793387331960843) (lf 48930482233365) (lf 48930482233365)) (node (lf 135801968320663) (lf 116561923440668) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254360342678) (lf 8043681241621995257920) (lf 135254360342678) (lf 135254360342678)) (node (lf 3490073) (lf 91269531746326) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 104464611000356) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 117656200593419) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 963886880033259604) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 963886876946251860) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385031) (lf 819738704125280280) (lf 13959299142) (lf 385031)) (node (lf 15637815463) (lf 7822239225953552613400) (lf 15637815463) (lf 15637815463)) (node (lf 114912455598217) (lf 8486457135990288580660) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973564586) (lf 9127526408) (lf 15973564586) (lf 15973564586))) (node (node (lf 46732801155093) (lf 819754091852234763) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430800) (lf 126455380754460) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8265082710607389065360) (lf 1008906380545622070) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640382) (lf 675621313871790100) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 900825487650652224) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 117656200593436) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 9150539929242110165056) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 8191291199919214952470) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3440987) (lf 11140792358) (lf 1105927)) (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 1459212463588810756) (lf 123156846067808) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 123709890896033) (lf 9150621006130030886998) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695903) (lf 1116976279532273688) (lf 104459510792254) (lf 1695903)) (node (lf 96218878664867) (lf 7896071238244798824472) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980291) (lf 1035926878798266420) (lf 13758980291) (lf 13758980291)) (node (lf 860241) (lf 8560226073697495678984) (lf 860241) (lf 860241))) (node (node (lf 7822230218758660702340) (lf 1008905279020367879) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 900819985864507420) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 8265042167208377647162) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 747678907909849108) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 1035933474257109003) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 954862088592457780) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 954875284611039304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 765696604954247194) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3285391) (lf 11409227818) (lf 13490004101)) (node (lf 160532187619332) (lf 1008889885857382424) (lf 160532187619332) (lf 160532187619332)) (node (lf 47833655337027) (lf 7822257255745224917044) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 81372987424776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456909) (lf 116557292929052) (lf 999906875724726340) (lf 11879456909)) (node (lf 97318390243469) (lf 1008918476918358040) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 8043645207327418089526) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147495) (lf 693631313126834188) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782161559) (lf 864791188308672523) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366241173668) (lf 900825483422728220) (lf 103366241173668) (lf 103366241173668)) (node (lf 117112082825364) (lf 8043744288718243676218) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244303) (lf 882786896731209748) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 109960223506504) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 864793394579767354) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 9150548940839411433544) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 909811793030365210) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 91270202834976) (lf 286725)) (node (lf 10805829787) (lf 117661435084811) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 981886984891613242) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008927827197329612) (lf 981894678385999944) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 936842186887659562) (lf 7379382255801213173892)) (node (lf 12148056227) (lf 819749700382408728) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 9150422829054728552500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 8191020976244990836744) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 126450682527755) (lf 127550328864838) (lf 11879587985)) (node (lf 846773498580123788) (lf 8043735262827291246616) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 918844287360761910) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 720652912099065868) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026202252887867526) (lf 954863185621057590) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 1008911876090232860) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 9150566947541339553850) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 936830092259754004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3342663) (lf 882793493800976416) (lf 1204363)) (node (lf 53328528777241) (lf 1117009263874179083) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744817) (lf 1008916279237279816) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195735) (lf 1117012568046501978) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552835717) (lf 3539327) (lf 1071953475720118320) (lf 112711552835717)) (node (lf 10847144912192639614982) (lf 7822230218754297856024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 8486403092794760036404) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 91268592222216) (lf 1908967) (lf 1908967))) (node (node (lf 14161240211) (lf 116559775957003) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 9150620972045170425880) (lf 12819243183) (lf 12819243183)) (node (lf 6510223439) (lf 8265096208204882935862) (lf 6510223439) (lf 6510223439)) (node (lf 140754200477928) (lf 882782498684698636) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10330573015638421438472) (lf 981886979388424203) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1107989974220062870) (lf 13691240476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 954875284074168384) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 10066903062) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 90165859631140) (lf 4630814725)) (node (lf 123705863905425) (lf 1117012562409111563) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 116559776301140) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 900803497418096664) (lf 13556711498) (lf 1187975)) (node (lf 15637815433) (lf 918836588765986840) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249731208) (lf 8486466143189543338036) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 855758701897170952) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 864790088797028363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 864790088797028380) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 918839889582620730) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 693635711173345300) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 954868683179196480) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 1035951066443415580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769369) (lf 963875881829974080) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 7010483408616565243930) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3244383) (lf 7674701309857208188966) (lf 1122439)) (node (lf 11208532131) (lf 136347898544139) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 7084369478396991160372) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005126304) (lf 1008926171754922074) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2214731789) (lf 98965106622492) (lf 936853182003937342) (lf 2214731789)) (node (lf 11745452195) (lf 864774699795087384) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 7822257256844736544822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 81373255860236) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 1116991671687872519) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 1116992771199516700) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 981896881435787322) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 104463537258516) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 105562176995392) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 1116991675178090548) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 1117004871196672072) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 114359544709146) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 93469226123296) (lf 286739)) (node (lf 10671579287) (lf 126457528238091) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 900825490133680192) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701915) (lf 1117002667207360584) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 352267) (lf 3449251) (lf 11811733552) (lf 352267)) (node (lf 12148056197) (lf 112161730002968) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 7822284277342989189172) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255904026855) (lf 675614716802023432) (lf 135255904026855) (lf 135255904026855))) (node (node (lf 1204243) (lf 9060728860) (lf 1071967769371279434) (lf 1204243)) (node (lf 3288719403) (lf 954846692342661144) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 8265042165009354391606) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 747674509863337996) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 112163608395804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1008908579568877626) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 693636810684973078) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3195211) (lf 8560226086891635212320) (lf 1597603)) (node (lf 35736342700049) (lf 1008923973335646294) (lf 35736342700049) (lf 35736342700049)) (node (lf 869299194305052832) (lf 116561924161620) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025162911) (lf 1117019165116268646) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 918828891648401546) (lf 126452897726475) (lf 12751405118) (lf 918828891648401546)) (node (lf 15503581351) (lf 8486313005409049673752) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 1008918478797406260) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016073) (lf 7010555456314998652936) (lf 16712016073) (lf 16712016073))) (node (node (lf 29138736029715) (lf 123156845821963) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 105564659515420) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 8486466144289054965814) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181909224) (lf 936825694213242892) (lf 17181909224) (lf 17181909224))) (node (node (lf 88520954912905) (lf 1116994970222804999) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 1035944469373550620) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348761) (lf 1035940077366984768) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440925) (lf 122055857782806) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 93469628776486) (lf 13221568645)) (node (lf 1008894837821472912) (lf 1035951068658057312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1117010366875762774) (lf 1613893) (lf 1613893)) (node (lf 1585320401457250336) (lf 1035944470984310868) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1302667) (lf 954846692946640920) (lf 130855843250256) (lf 1302667)) (node (lf 127554490237064) (lf 8264979098121896673304) (lf 127554490237064) (lf 127554490237064)) (node (lf 50033081278531) (lf 8486484157588052852788) (lf 50033081278531) (lf 50033081278531)) (node (lf 131407076245678) (lf 882780298453483528) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516071190661) (lf 954862086109429812) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 981883680853491740) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8265006138411358617658) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 87970862596116) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 981890280943468608) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 126452293746716) (lf 12953559227) (lf 12953559227)) (node (lf 103972048137830297584074776) (lf 981890280339488832) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326247) (lf 738675005982015514) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 91265371258918) (lf 40133852209157)) (node (lf 12013854883) (lf 837753097467166744) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 8043600170231632674868) (lf 14295834821) (lf 14295834821)) (node (lf 6913024035) (lf 9150621011627589025888) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 100064618266652) (lf 999903577189843006) (lf 3288473609)) (node (lf 97318390292645) (lf 8043681219631762702360) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8486340043499488362550) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 82472767504396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546404981246148614) (lf 98965107228724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 112162668757020) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 112162669314106) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 114359142055956) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305586188) (lf 963880280480464968) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216705583) (lf 900819992575541302) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 8265096218100487585864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 130852219371546) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 104464342564896) (lf 1106053)) (node (lf 14966579351) (lf 136353133191288) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 981890283426496576) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701855) (lf 1117009269511618644) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1400971) (lf 3187075) (lf 127555160834096) (lf 1400971)) (node (lf 11611185285) (lf 1008900884732313624) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 8486367063997741006900) (lf 48933703852103) (lf 48933703852103)) (node (lf 135255904018598) (lf 87970057289736) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 10134659219) (lf 105564659515403) (lf 8560289163674697580624) (lf 10134659219)) (node (lf 3154468903) (lf 9150548914451132366872) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 954875283403079734) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 104463000387596) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 100064618856502) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 1035937872303685660) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145746) (lf 918844288031850560) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326231) (lf 8191075027137100775446) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 91270471270436) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231053472) (lf 126457528811622) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8265145767599913156766) (lf 8265105231896812109908) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 253969) (lf 94568200732683) (lf 13153910852) (lf 253969)) (node (lf 11208532105) (lf 7084369463003828371480) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877768) (lf 7896161325630509187124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040681643) (lf 107761266884616) (lf 16040681643) (lf 16040681643))) (node (node (lf 29139004497941) (lf 136350985707640) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 117659287601180) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 981884782781349942) (lf 123709085556881) (lf 123709085556881)) (node (lf 17181671612) (lf 5903633724897170210836) (lf 17181671612) (lf 17181671612))) (node (node (lf 84122707067016) (lf 102263037575179) (lf 84122707067016) (lf 84122707067016)) (node (lf 11584834533905444192282) (lf 1008923970718318620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287332425) (lf 8043735284817523802176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 82469278236694) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11140644902) (lf 11074183301)) (node (lf 1008911880453030032) (lf 123154363039840) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1459205866317692932) (lf 1117012565899018330) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 141302345490641) (lf 981902374967394390) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1433735) (lf 981868290710913048) (lf 127558247841886) (lf 1433735)) (node (lf 10994520702000933650442) (lf 7379562404179991855128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410416455883) (lf 9150593965840568942644) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449944145) (lf 74772696842248) (lf 7449944145) (lf 7449944145))) (node (node (lf 810731505810817156) (lf 963869282075574283) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 98964502642716) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 918844287629197370) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 90169885884436) (lf 3318163) (lf 3318163))) (node (node (lf 837756402512576650) (lf 1008911876090232843) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559213) (lf 864790096044884020) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 9150620994035402981440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260715) (lf 747682206444732442) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 792726998811541546) (lf 9740205143286557491204)) (node (lf 1315079680977813508) (lf 954846689523630104) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13758931077) (lf 7084387492795500675124) (lf 13758931077) (lf 13758931077)) (node (lf 1605796) (lf 76974940848136) (lf 1605796) (lf 1605796))) (node (node (lf 5436219409) (lf 105562176487452) (lf 107758045675588) (lf 5436219409)) (node (lf 95119232770189) (lf 954875281389813784) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 918839889314185270) (lf 121509793800333) (lf 121509793800333)) (node (lf 16510501042) (lf 6272586616372495335436) (lf 16510501042) (lf 16510501042))) (node (node (lf 100615582834835) (lf 837769595309211702) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 1008908577555300380) (lf 169328347742228) (lf 169328347742228)) (node (lf 121510330671253) (lf 8486457139288823463994) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 130851816718356) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1035937872303685643) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 1008906383632629814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 990912328639266970) (lf 8043744296414825070664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359035) (lf 882790195266093082) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 122056528871456) (lf 1597573)) (node (lf 35736342749213) (lf 1008922873824018516) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926222913568) (lf 112163609215048) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451359) (lf 1117010369023246422) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 96762929397808) (lf 9887580933094851559428)) (node (lf 56628540137507) (lf 6862999526919656341528) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964745) (lf 7822320306140008218676) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 90169080578056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 13691617291) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 981868290106933272) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1117004869988712502) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264484952) (lf 122055186694156) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48929945329673) (lf 900822189115768890) (lf 48929945329673) (lf 48929945329673)) (node (lf 855784546461073558) (lf 117661435084828) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135254830145686) (lf 8265042170506912530496) (lf 135254830145686) (lf 135254830145686)) (node (lf 3522841) (lf 765694405930991638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 11006427172) (lf 2483134469)) (node (lf 106113677910169) (lf 117657073336406) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033730115) (lf 981901278542774356) (lf 5033730115) (lf 5033730115)) (node (lf 1004422578034032798) (lf 8265123246295321624660) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 647199) (lf 837753102634795032) (lf 720966) (lf 647199)) (node (lf 15637733513) (lf 8264961083723387158552) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 9150539922645040398388) (lf 128106595131529) (lf 128106595131529)) (node (lf 1654954) (lf 122054918258696) (lf 1654954) (lf 1654954))) (node (node (lf 46731190509573) (lf 837768495797583924) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 136350985551900) (lf 11879702701) (lf 11879702701)) (node (lf 941365585509941392) (lf 9150620988537844842550) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563509310) (lf 8191029990041315360788) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437673631771) (lf 900825487919087680) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 1008926169741606940) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 954868682575216704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 999881586957287446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3490139) (lf 122056931524646) (lf 73735)) (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 1117019162968784998) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345375905) (lf 1035945570495938646) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695919) (lf 1116976278524854283) (lf 999903577189695550) (lf 1695919)) (node (lf 11745468587) (lf 8043645190834743672856) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1116991672091082804) (lf 14698520779) (lf 14698520779)) (node (lf 860209) (lf 999873890375893000) (lf 860209) (lf 860209))) (node (node (lf 954862087049461892) (lf 1008905281637974068) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 112162400288796) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 9150485882748046737466) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 93468420816916) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1116998268757737479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 963869287847215156) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 963882483865796680) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 792718202718519322) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268844169) (lf 3482023) (lf 127554758180906) (lf 10268844169)) (node (lf 11611185315) (lf 1035911484024258584) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 7896044232040197341236) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 666607516339306504) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940557) (lf 116557561364508) (lf 114355115524166) (lf 14026940557)) (node (lf 103915728511117) (lf 1035940074682630168) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 8265006136212335362102) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 693631314334793740) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 900819990092513334) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241173652) (lf 112163071459356) (lf 103366241173652) (lf 103366241173652)) (node (lf 990909030104334484) (lf 8265105217603160948794) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260687) (lf 936830091722801172) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 109959619084299) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 900822191598796858) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 963880279876485192) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 936833390794637338) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p41637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e3c180c2a563030c3bc88970ec201d2957c05f032a05b2956c76510754aae3bc80c2a44f489c15248039006030a441c89b11061bba952c05f25494aa607692a780be01e2952c03900e149560ca80ed062248c602f925510d61f34151800f000e48c292ac05f0ed21e5492a48038efe21f44015235818648d411d52a38f221e9291cc015018648e43a747d990d61f6240cc8871031209e40388268f8b1f14061477b8ef6030a950c3ad2477030c91d81caa53f4a2420f409d80be039404e8073253b1d943b8529b822a05aa94cc3ad05ad4a5e2a6860b0bb94a5604782d6a5270f8c20b529191421fe644d87f8a51f20fc4038776a51b1f644358774a467024c07e82fd24654a2e124866aa5132234406475590d61d52943c54b0b82483a3adc75b108d4a162a2864ca5071bec39052819142216e44d885a911b223c44647818f02030a427c84f10ee2292421c89b1085479e1a983728fef105c8f387f6a4ff47d41b8527d8e0a184c39f527b86a60dc293cc211082149de1ac83ed076149d607d9246913b227c44e91f88f0f1e1c44c8762a4e70d4c1d887f7113e222439052718a3a0382937c5230c751d5e07c8756a44303240679220a4cf0d4c933526d85b2030c91c87d28fa3225c3e847c9910e1f22935c7b90ecb221c3b2526980c2030c9268172a4cf0dc48e783b0a4cb227c3fb526381ba1042930d1f50e4146260259188a3ef47dc390476f91321dba92cc8990fa549260319258904b07cc0f180c3013e1f163bc88970ed91d5e049804901511d363e287cd0e9a1d5c3b088252491497e3be80c2a493492403a525d910e208292dc7cd10d6209292cc25f0549495e08a924aa4ab01c4002816aa4a7027419e876f0fbf22643ef52518132493e28c80e0a497492c0614791910e1e42926c791110e1df2925c77f230605aa3f1c7570fc549260048486a48f024c910478d912e1e32922c0712447030c9118760a48721f43d3524183f605aa91fc331074948f644b87c48f4722643d1481d912e207291dc7a3247322643bd52378f6a08da91ad2230f6948ce02980a88f97045c0c147938f2621f43e5523182d601c4917c78d112e1d82916c7b7245722643c352298eae1f32913c7cd01861d5c3c041db812a076a0efc09503bd489612f82a283bf047c0ef47dd867a030c3ee9223912e1de2910c0510151487e06480cb0821487637d873d243744e438f52198522465a89ec09503bd102e37d913c8813102c06d8408a42f1c640be83650745469e2e185290d42469a90ac4690feb18142bc475d8eba1fd28e7d1cf0fed484e13786f6a4231aa4393520f8ade483642387230eb71d6c449520ba3be1d7e3af889ca41301fc0dc5207844e1932902c3b10dda1772901c17d0749480637e869f0e3d47fe0e381e8a3fb211c1a9875b0fd60dca8fdc12b036547e637d873ea36f46dc3fb51f786e647d644587e791361f9a3acc88d0eb2203420b475f8ebe222439151f38e1212042c751f186b60dfa8f7c713238547b63768372a3d71bec39151e9a2f600c28f3c75f10114796422856ea3c721d43ad880f083147862a585dca3bf1c1c39f51dd846210628edc419071a20243f7c89f0fdd47661ae837ea3af192c8eac843113621c28e9c22d08311fa63f484190eb220328e8c89d239f227c3f251cd86a20dca8e5c085099547260a9837ea38f17fc39b51c582d20e328e1c7450e55221644286eea3831ebc422c88f1089216642c889f0f5546fe08484388f3b1d6c3ce51bd90be21dc3fe51bb908246e644f8858a36f227c44451b58eb21fcc1c651b38b1e2104425c89f109546c63d791af911e1fa28d6c32d05d946ae19d822f083d15462a5855108aa005440a88970e9546a62ff84df09f1469e38f91a58c961516446888f10e514ee29d80cd0a89468e38383e7071546862d2919f8a9215b28cec01b005a11ea8cdc26905ea0bb28ccc7310e6a180c128824f041610c28cbc3d506f946560d49193822e055a76aced51db6126476b51918e861cba76aced91dba127476a518f87a60f2a8c6c3d70e6d462e06680dd049d3b6625684971db146260338101035e021a8c3c009000a000428384970b1212140b691859046460e43e8792a3030f441ae837ca2ff083431d517d81a60364018517b84d61bda8bcc101041206b412651778a4603828bac11d0ac945ce30184fca2df146c8b751719f123cfc2c48f82a2df083431b516d8e8a1cba8b5c70f0e5945a60808209035a093a431c89710c5459e0d49165822e05628b1c6030a01095e06380d504a5094612b80c904a1458660d83d31aa5457e32c915d8a36150a8adc0db04a545662159157820e0d328aac52d103a225c41b515386521b3a2cfc59f0de216628a8c65f0cba1cda8a5c6570ca61cda31cc099088e452a31ac63901ba18d28a7c20d0cb2146c31d514d80ce041425e8086a29713a428c84e6a29315742af86f5228f0df414cc299050e00c28a2c26d05d9450e3018736a28314cc29c80e0a27f1bec34a86970d321b0489ec72122771cf489cc889226f227c44e51358dfe16d43915133824e0762898c7010e4544be2ab8559006144b63748370a2570d641ef83aea25309b419582b2a24f182c892c54d0bb5448e89185ad0b62367a891cd9b0b86370a890cdc51ba616ac6d1511f8a5238aa88ec4810969) (q (ReplayFast.packedGroup 6 0x21749c1c88d0e450ede1ac83ed076d4e062a585e0a4f30cb41e09278a6ff0244288882ca6fb024c07d80e0a6f717fc2fb537980aa02aa97ac10925e93b363b7881e9d67121c96580749d5f3b3475783211d654dde106810925a94dd63c6876ca6e7079c04f53718082226a766c31506263b329b7c03b092a121c9b6d2cb00e54dae02480aaa6d318c42ad85f0a6cf083c08f81d6a6cb45a40d6935d030919a62f591328cc719a43988662a6c704941ae81d6a6c345b48c88252a6bf08041c4816aa6bb156c2fd86270be14d6e0dd8182a6b304649abc20703ad4d560eb81db024e17c29a9c42504994d4606d824ca69f0c9c1a652a1811e0c6495048038c0613e23cac38910061e4c151427784ee1f0c3ca50ab87120444912879302d53ea67d490aaa69b49cc23d442d885a10ac39b5229871248a29a5c5530af14d262a585daa68f1d8c3a98278a68b0d6c1be53438a1220b29a0c069042a0382891d12300e54cfe10b8182a67b0ca41a652378f1a48da914c06311021e549149224a67706a4126514d80d2453298bc0e5006a4c5a99cc0e5266f00d40385335875a07f40e543fd87fa0382999c32704324b5a998c21922ed4cbe11b87bb00294cb60ac816102360df2995c55324294ca6324852ca64f10f42425325822e062a974c21500d24ba2991c237013e1dbc3db53218a464be298fc39b07261bda8bbc33522ed4c763c48770a6374a9c98cd2ad0a594ade3b287890f224adc03952c181e6079c01e92c0a62f448c038531586a60eba989c09f0f9b1f343b853118c0a15ea987c3710fce202c20b530d8c9208da985c0cb01921032984c3010e6d13d607f84f501554c1e10d81b2a60b20b491b53038ad6051a980c35d06d6055a97fc16d2546073297ec76500e94bee33882d0a5f30cd436752f7a2a2094a97ac65904a54bce08b8182a5e30cd420652ef80a603ec18080a8a5db1d9495352dd8eca01c2969c0ff09e602b2960c09f251a0b62402c25d0086201295bc1470b4a05b295ac03f255f0974402c80505b14aae4088418a4e7112437b525b83fe20b2917c071245e490292ac7ef0fc9494e435864a913f0c44074803f113d489e1d38184a2471d8c3b7809ea243065492043a78e320e821cfc39f0de60e9a76cd25b090d3b5692c82d887ef08141fb407980be01e244fc08b24a5226e04592d29133018c91348978e0249ca412c0e7104915462a785508e9b01943a6488f81e24b02268c09109a10276045809c910f1a6476a4885a2464482440c1f525b921fe0fa92ae90fb07d492a487b8a0e4ad243bc08b256d21d62578ed880eb017c03a407180be01c203bc05f00ed01ce02f8072839702340e542a380c60a8a050c08b01410b6604782d8839b02340e641cf811a073a243c065090d134e04884d2890b0194242448b80ca122a244c06509110a9e03182a682e701840b9416d80c205b20b7c06102dd05c6030817082d701840b5409f8116027a051c08b0145135604884d490db223c442484d911e21323f9c88f0fe51e6e447879a8f5b226c3d64751910e1d42429c88710a51f0644387c08f13221c3c4482d912e4aaa3a5c8970e95204e44b882c9023204c40847ff90261ffa3f6c8130fd91ece40987b28f3f204c3cf486b90ee21d242fc87710bd211e43b88468f6321dc3d8486990fe21ea415c87f10551bbe44f86ee900f201c4364857900e215a41fc807107d206e403881a8f8721ac3e1485590fa21a240bc87d10a91eee43e87ba8e9f22643a747bf9132205a3a9c8990f7d1bbe44086ee802b1d4c00a47518ea200523a7c74f00291d2e3a58014a44b018c9125241822a018492052e583e64b92975c7110e5547661e891d8a35b025c8d6519b812e466a8afc10922bd139e04c84e68163024c05840ad812602b2159c06b05650bb604b82eca28b025c8a2418380d2060a0c4c0690311062e034818a810f019c04340ab812602aa054c093015102be04980ae830f01a40c3418580d20612899c0952265076604a81d883af02540eb41dd812a0772894c06b22514ba619a9270a5cf068411b47cb841201a40d487caa5cb023408981e1039501e632484af00f14a6e279853ea2df0f5c18147278e221c9a402c7cd0fa91f7e18980f325c91f4e3ef87d2900707f403183892535186632c916e85af023416b42db811e0b6a1fbc61924d205cc30e8795100a0fda30cc61b0c32200c1fb52e5882a0cf2400c79110014b8e31d863d25c3156c2fb480590d6201221bc7310e6a10c2217c4370e6610ba7d4d05907123ea2918c201246120d640388348f43225c3d052df8a3a13f23e6c8870f8209e23aac0150eaa1f3296ec111031e05aa96dc09504264b5a96cc1190061453610480e08faf05dc09447a7809e45323bfc0e90fb90a9603182a485af073c3d3887d0fae0b5a061c77f01854b5e08592d58a360382969c7c501414b465ac83e716d54b3e1a180e0a59b105411a52cb903a1d82964c24d0cc9134622184d0a44b0c5c91252c7903e20be44c882ea58b025c19180e0a49b041c12748218c8214b23bec0c3249a05b23bcc0c30ef21df444b88870ec22084039800909094b0e41b852ca583129c296407980f24afe935823aa57b10545be52bb8a3618fa95cc38924614ade01a80a0a533023494c52b38a0a017c22192b2a56b017c959c49b090d) (ReplayFast.packedGroup 6 0x50262ec84d4a51b027c9469294a80f1d0c39b540583f604540e55303808a4c0aa01c097065a0382a00c56b0b951e1e255856b0f0e01ca9ffc3bf08111e1e3c38146a7fb049489e53fb8e9e1d8a3bec0610ef94fe638b86f6860f0d241eb80a5060d1f4e187833d0fa64a529fbc30f04ba0b62243c5150cfa121a9fac20f023e062a9f9c3c123594fc6389872aa7df03f405653eda35e20329f5c3f906c60f12905c3ed24154fa62919152a7cf44dc39d49318492180449853e58a92168c2b753c98c264e4693e919b8c9a443643588a4a10f0d1421c4f2d85120df2531c7450e6d2976300873694a318042bc4a438ab617ca0b0c11903ad056e0b0801b02b5283e2358672920f1eb443842e1920e0b8452e86af0ce611ac5074a338aaa4852511c32d081d27de2aa857893bb0cbc8cd49658a461b3a483c2e114ba241c3588672926319ac3328439266610ca483ca0f120e11cc5114907941e24c4483812b13ee259452885b727923cb426f8a4292cb298c1708a5d0e86443439b4907920e27dc5198a23272229442db808b12ca4e9c2948f2f09d214ea4b2c90713ee28cc511939114a216dc7968a0e920f27dc5198a232722294449885b714c60b8452e8091011e283c483908509fe0bdc3588678920f27dc5198a2314c64e4452885b7126244342948a0f05c2297404589650a021cdc28c874513ba150c0848f07045a241a4b2c4eb120e023c8438f8705ee05041c289649e5b02440458f2d09e614a488553a780aa13bc9cdc44708f54e464fb8a331446298c1708a5d0e861cdc498910d811a022c9c883d9274d298e5318a510c06283a531c08d0122298c9c0910c94c7298c886ca430bfe283a531c85b10e216dc531860f0a52192a519d39b27a6290c5318091011616042bd85531466186c9f293e70c6a443479884ef141d4f9e37882e127c629729f2c6f105c229742d58a5127c71d0c39553d98c1e19329e9c5fd0aaa15ea9d6c4df26b94e761ae83caa72b1524421856c85c30b84531939511162224421885b226e4f64528939d141e4f8c52193ad14464f0c26f85470ab61afc35c8a33065e1b3c2d3851d0ada113c8d453ada75a4f4a9f1c08d01224e042f08a230a8e4f4a9f0c5550afd4f7e1f183b2a7bb0a541c153d992624e54445885b05c24f6451187f90f5a4e44483808d011607b40a0896527b70a541c253c38bfe1bec26f85f127861ae29ecca63011a02449d693cb148617f42bf8473141d4f4e239857ea72b4f4c4fb8a630df64e5452885c30e454f5e38c85a0a7ab1c641d153d3a72a29441708a630df61c8c2dc85ad144628cc23793d18aa615f29e7c46f0b014f1e1ea829107094f163a38660a72b4e5450753c38d82182439d53b986a20f9c1c653a38cea19cc02d844908f54e862a9857aa72b0b8430193c3272a27dc2de8a2308e616029caca630a6a11ac261869925054e161ea8736a4430d6c1c0520f87aa0dfa87cc4730ced0b86095808d01160b849e349ad8e3205f41d142e18f5602344d68a43012246e42f093811446151c1708a51273a1ebc4468a630df64e82841c2e5231d404630485f29fef169c90749ad8256023404589ad0a8e15542ad8a231466169c2b788490f664f1a4d6c2e114a217ec09589ad274617c24d6c5fb14c61bec046808f0c124044450873f210626b41f189dd0e8e1cdc1ea8ff712ca4e543d5508394c6182437d901111421cfc1ee808d0116241c0f687af0f5646bc932908321f20f141728930a1f34e444985083869e0d749dc42e182560b8444590118f5a3fda793c5ff09be17c2170ca6305c2288c2dc91ea915f210c3098f1285c30b8453188af0aaa154c9d68a431466216c30785ad1e2721c432548af82560234045890703da1ebc44688af2785264638c817d0b3522be2e188af13ed0b869e28a2305c216b42e18a3313ee154c457d215141d1296237867285c3298c37d82e10e3e222c3d69083120d0b869e28a2314c622bc044808b011e12947938a4321f21824309864714660b842fe85550be617c402c8447023200c48088f131e0e09c413693590dee3c3c1e087191e4a26443e583891de5404608c805909de02ac06480fb03ae0bac80842e1915e022404680910116023c9e882e0a1f3298c37d93cf0e45420e095808d011607b27fbc08d01164f1a793ca630df60234048860f270a177a170d08321f23c9c7fb857900a204642f7912f226607741709220a7a3023404585fd0c0a3c9c7fb80510156046406481d8894b1a64292844f094a130c4fb53cf911244dc9e6c6d70e754f2e30785dea75b023404885470aaa4eb29e4c08d01224e042a591e5a3ca21729e2c12b011a022c9e2888b0f5a4f1e0f68906a78b16e49e1d1eb14c54f062358500a77f0cb420653bd8f7e20e29ddc87110e6210c446856f0dce1c8a9dad3b506e54ee61b98964a76f137401853b58dd21c8a9d9c6dd0ca14ec62aa85f0a723023404783d307b24e429d7c21b0cc94eb62f08a42a7571bfc39193a9a51210629d0d3a10e414e9e3fe8965120e1ec49d2c14103d94e8e26f8a0ea7431a844fb939f88de15e29cec08d012217ec3008a432702288a9cdc605141d4e6693287aaa72f0b9435d539586a649941da539385ca0f129c8c9ad12ca4e3e1a983b4a71b0d14218538ba7061eba9c4c08d01164e1e11681eaa70b))) (q (ReplayFast.packedGroup 6 0x1a479d848d01b2031c7e486591f0206cc0cc84ab1ef652ac46a85a5119e4f4ca85929b1e8e1bbc7a954ab80ce39fc0348f3b1f02066432c81b31ea6009400b91c50c4e11eca8584f31e8e1bbe3778eea9f17098c250849f1f16098c24694ab299e127c24d8f86a95712341318495093e126ca558f891f0e01a403386591e7a3d540d981950d4e5362a97c0d9018e14faa55cf89238a189c7c3806700d2009400b86591efa3cf47aa81b308f60654279950b1dda3d24377c1e31161098e0338e7c84c3098c13086eea63b065c2c488d4a60f019c03493069d07123406c80c700ce1904294931d2956150c741552d904649748c1925f001605b2a55c6410a52440403480672a5a170c2e294ab11ba086c0dc552d8a524c7424680d9018e019ca95c5431db552ae2e185b70b8a16ac46e8a25146e054ca7f89690e32264c32794ab239954a6484822d13c120960468824a5730c7495c55278d861ceaa92c71529fd548e2a190feaa431f9c1bb551f806a491298ec529091a0364063931d0a52123406c80c7093e150c85e551daa3a12cc24f90c2aa3b42fc25090d2aa373eb40ca901ca63b150c8644fc9891a533a782c1e726393bf677e8fc903ca3c1277ec1e703c23bf2a8cc1951e79545e2a99310aa2b1bec39d551389be1ae2a88c5550c6d1d3612d874caa1f0f8c8fc550d83f650a2a85c0d500420762a33d4670e4953c606a80c7031a0954a78531d813e4c740a35505aa0a3ae2759c7e923cd004e00980071d65542622b95078f7e1d8aa78c06900ce53c2a82c49b094e42daa81c761103a1212766cecd013d54063899480a61f0d44987536f887a4dbaa7ec0d9018e53f2a7fc069287153f63578542a9f71efc22a510180ce53dc75f94f729f53ef6034859f01b2031c2a191111f7a440424f858913dd53ee034859f00d643448608faf20be127c2c489ef29f21c3c51886810d6a435aa7cc6b50e5953de06c80d500d218f431d87110ab61672a77d4ef00d2019ca7acebd032e3a32a78d4eb29e239f4034806729e7063c74654f180d253aca77c0671d2d53b6010801702b153aea75819503363ce2a75cf4f03223e4aa74c0d5018e093aa73c73f24a7494c45254e581ae03540358069073e1c4c1d2948106c61032a71c3e723be538620b94df9022229aa6ec7e706e552ae8d7887291fb23f4a5554db80d2019c7d38eb9032a4062a6cc8db118e120446a54d78076125404e54d5852a19da8ccc3d5270a466421c54d380d601a41ad83a4a9a301ac34a54cf81b2031c2a148998ece208c24d8485001201ca3a6c31111310a963a682a4a3b707ec0fe91daa99b1bd413954cb86c60f4c1e354c9887a124424254c784b6531618f82a4a98714b497e883aa983012407c8086a97f2064418528d89de1ea622384e683970eb43d481cb000a003c94647a98f52490c3ec87732532001c04f528d861e4a320b9c1fb022a05caa5ec0fb015152ee2ae86f6a973031c062844700b200c2a5bc1a9030952d62ff84d726d14bfe0fd811503c2063c97f54b388f2015c33b54b1a7521c92a57c845101952b60848664a95352a43fe53eb879e4faaa55c8b1119e050445c48fda956239c09e88fca95704e409b894ea953217c2ee54a78bba216642c81eaa94b0f3c39b54a38dfa1c7aa50c553293f1c6437b549d8e8e4632a2ec6e70dd25172a4dc5550cb217cc9ac93d2a933082ca0154978df61c7a4eec6bf13ba1ae2a4ac4df09fd4e6e33a867300b64e6aa49c2df0d75524638c8596a91f00c4897857b02960932a46c60f0bb5522e23084710061522604281b6a90f0f9c20c548580aa02c2a41c70f29031d143944f458126025c7a2547f88de1322a3ec84b0b2151ee09c945ea8f31a943395477888648e2a29c0d3018a02640499452a8eb09240da5473849210e2a38c5350cd551be04281b8a8db086c0da546b8d821cf2a34cf4f1e86078c773546791161f9c8f3546586e61fb444a8722a8c74eec32654618aa6515e38a859ca38b18049d04f3787da102a4a9c88b0fce49ea47fc5bb11d7152c2b748d3813202542fe9456916722cc47588bb0282234a475c139026e254a459c8b311d604f447f4ee39e6a3b8c0f18f368e1b1c348e2545f8a9216a42b7545d8ade516e1b994598fda2122a2bc5550bed515630485dc9e8b0a241844ee99dd23d128dac70128a93c0e7bc81e51e493ba67748f5103ca3c0a7e3d1b511453d167a28fc6a8ab0e34391875d1129514e2a184fca8a3127c7f1544f8c1e1772a26cff3204a078c792544b806a01cc94e8876a4ab1c041ac837324aa0e32a24c70106b20f7c8ed54478132025c35f508787ae421aa22c7350871510e78e81e32039510638891c29e8b3d140f38efa9dd307840f18ee8a87f0794783543d9ee23fa40f28f1c815b0154056543b82fa50e62a9859ca86f09c437b5435a24e16b4305943390b621c43265431811e0c3c3c0542f8c7a03242a0542d82161502a15c51108861a0c2455429822a1df2a13c14f070950960cc8170a84703f417980aca84308441e081d6a83f1c0c39e541d820e506e10580e0a833041ca0bc20d01c1505685c84a721910bbe19182ef282709a41765411a032423c854820b064e1094203540f809a021a44ec89d11115036034859ea8174ea4898536da6da1212940d2810bb9215e2e788570ed5) (q (ReplayFast.packedGroup 6 0x98c095848d00d206dca678659281a43442c688d4804b1d843c6876304c600dc76b849f02561234035806900ce01740d888a908fe40747d6905d004a22040fa8111218e1434221829c88ff019c131812b00d206c445487610f1a1d8c76b849b006e01ac02e901b1f56416c44081f5022205b423e847f053b0a743a74fcf840616340b6429d853a20b2778ced7092a127c85c4ed7a822098c0348fa703223bc4033812b091a3b5c85f81b7299e1964a068ff521813e3e3b18070804b009400b8f2b89d218e49e9847a9de33bc480c4f2384024ae2788c5ff09f93bc67de80691de207d47d34ef1891a036406385432822098c0cd80ed006e3bc4785d2dd0f713bc6320941104c6066c07680d500d601a4010823703ce3e3c7858efd1de2075c79583b907763c8c8558f109e57098ca088f8f03ce066c09580691de2019c8a58f2b03663ca4a068ff49f1f078406a80c70042005c05584f309d63e3c7e78fdb03b13fd62c388d49fb7031c00b80ab09d613cc30180a9025601a4033914b0be206cc2c086f527ba23f27e7cff509563fea7c7c0c7002e02a40f0819b01da00dc06a806b00d2017401082f906020f4c0eb8ff91f9e3f6c7fa8fd51f1e10fc9528111245e1d8aa08c0671d7146660f39198a5df0bdc054522f811e097c3a7519981ce027a87fc719075143f6a068a36a16f00f40f28146a0f71e243d24f05807a039c7824fe380d61c5434a4fc9871221f278cc623100e1e5a75bc25b054528363618686915b1d6c39244b38d860f9ca0f4263891a03640638025002e098c7de84b3115a13c423d86010a7922b603387958cbe3ae425590b68cbf127c2488eb689673ef4131848d00ce3dc475e90bf0966125485c44a98dfe1c8a131c2631f790cee289805d0406163445682fb81de0c44416877d0ec200140384263891a0364063854304c60bec2548609281a01ac034806700ba0cec85f8fad20ba424c28990fd0406163418880ef0e6622b4332882d05921db497788771e390ceea8e806b00ce12ac24f90b70ce20b22131c2fb09521824a06848d01b2031c035806900ce098c7568eb91d4e3a3475e85130b0a124418882031d6e3f2429f84f31cee52ac06a80c70042005c32f833b049a46640ab433b915a01740c6824913960cec44d80050ef90bee03382fb1cfa0bec7b5849f1ee10bee25490ff1f7a1ccc19b8609091a036406b80d5018e01ac034949b0a86199410d842d22b2093417883d305f60bfc0c69359141a3e9c82b903f20f63c647f1803904b60c5c072922f0f2a0e1ca084a0d80d601a4289849f1f5a417478e907d1fd2080c2c6808b01ca2832a4dc7330c12503424680d901ae031c03480670042005c75c8e8d0b1a150c332915912020f641e9815f29364d644d28a2d038e3a4287fc4a90c12503424680d9018e01a40338fbd21fe3ae47468ebd0a864544a55c1b9263a3a5a87fcfbd0c12503424680d9018e01a4033854321fa42fc7d38587033223548a881b8a1fb3ef4304940d00d2019c24f8fad0b1a45440dc951b11a93ef67de8ed7a9de127c377c49b21911a1694e80a08ca7127c24d84a1222512a637784a90d0a52ac24d849f1dae4324246849b092a127c32990ff01ae031c03480670042005c39b950b037241c41a683d502ad41c6010801707b2055a329d07121fa194c87d4ed78d0a52ac24f849b21921a14a55849f092a42e434294ab093e424c25486852956127c76b950b8cb2434276bc68529563b5c279849f1e3a03bc24f8069006a02843b887652a3601c2a55c685295653be85f94ed895e42f2a55d4ab217d492618b9248a95712a4377868521821964246806900ce12ac85b81b929da11cca97543b8e3250eaa14c2d522554f9e01a922ea1ff43fc24d849f21a2195c86450ffa17e4304257865721791a163428fbca1ef22749415071804a005c2bb860308f53ef60338eb91d7a125c75d468589521a14035806900ce195c32c8eb91d4e3a3475e8e97037253bc24e931d25d6238c46e86fb250616f444488cf226e549439d868311b53b5e246952e9d9f0f5c1854ea9832e07d411d4e838e0249848e64a0d862e50a24afc021002e057a342c0671d7d12ce012801709e215dc23d44a989523a0c24680d901aa12cc4af849b0942127c3428a4f2a4a18f47de4685891a01ac34294cf20e1257e2598e832202294c0338a0d1d52293c34f895f1dc13aa68808a53091a036406380672a4a28bc2d88ee10a86221a506c4b309523a0c06c80d500d6019c34c895f1dbe3aa43428a4f2a4a18f2342d10114a61a14341871f11124f9c52b44b389523a0c8808a53091a03640638067143e16f450684b31da6123ca9544b39d0644045298a1f0b7a019c506848d089e533c44384b2941b3a0c8808a53143e16f425484950942287c259cf7b0e4912a6741910114a6123406c80c700ce28342548a1f0b7a3b5c87b84a72a4512a6506806709663b5c76784a912bd12ce506848d01b2035406384b3220a43dc25390ff0a7a18142bc85532a2112ce259895e941b3a0c50684732202294c50f85bd217d257e741910114a61bbc2e485b111b228bc0a994ff12be295c38c9283131e3e2e4458f838fce47327bfcf7f095e12c48834f7fa1fe12cc88146ef9f16019c73f86ef1efe12bc7c04f7b91163cee42185728ddf019c7c58e7f1f06) (ReplayFast.packedGroup 6 0x504ae2563180a602aab13c3512c4d58be19b8302ac5b16e4ae2562b8a321982b14c2b10d295716a2e95c4ab6f0f9cadb562784ea0dc2b12c56303aa17cab11c7150d1d58861b193f8a5574aac453561f851a0c0ab0ec5a7176d586e8c783c504220762b0cd28324ff0d4493f5533aa66167ab0bc7150d2d563e1eb958eac2b08b48185521aa421c8ab09c6d5082d58463d681eea3eb47d4392560f8e761b4c325560d8c36176ab05c0dd081d5826373873e8a8b19342a2871ea5b302642bc857b088e4b62b03c7fb27071bec9c14a6387ae298ab02c11902ad580e9ac8664ac0308b4affc5290ca127e601289f8abfb00944de55fb87ce502aafcc1c7271d57de108840cabeb216c78955f3805a007c0ae55f1827a57be1a88374abd31becaf455ed84361062af5c55d00614a7e94f8722abd304f494355e782fa167aaf2c70707ce1cf2af1c85f114a1ceaaf0c1412bb5577e8e79314abbb0f8c94191b72629576e8f395d9a3ea4a0aaebc4470ce5575634d95272b03560445154a38d36528aae9d1d10e795746350871eab9f11aca3c55cd889e19caae5c6c30d364872ae4c3a32b8f083c08f81d8ab8b1c8caabc88b0fce210caab55c38dda15baae0c2752b7f113c33b55bd8212150aaddd27f0e494e2e9c5956aab731b7c20b55b78fd24732adac6a70ce556c635195b0ab671a8c339556f868a55baa93c7032a4d56c6387868eab5f183c3098e34ab5b050409e8a82aac716ecab155ab8b5a170c6f55521aa42222aad4c54b2919569e018836b10eb157c37b46538ca621d2ad2c54b270246ec2b655a38c1e43daad0d1cd2b3f4fb420f558b8a92562aa0ad4151d7956768dc886eab3746bc42e4ff78a923fdaa91d5230371566606d8254ab2f4e3c8e7927aab2b224c44a886b10221944370841eab27227439153918c26168c1f1822d272156464238893292d563e1a2830a9feb168c0a0822d1fea4f92ac6c5350cc1562e0a08ff6ab1311ac33b55878d4e19d27fbc6ff1fed52bea5793e49f173e2c898558588ee560e14b86769ee71b4439e47399ece3ddc39c8f72ab032234941541f8d86507aabfc20701c155f68d791ccaaf704f40a08a7caaf31a0490d5577851a19da4a4c025129155d61468678aae716dc2dc8b98aae30a3433a556f851a0c2a47cc02511f155b601289ecaad708b40f45569846229aa483c22d0ca2241c0f455678232057aab2c5b70b72168c6fe55638b6e168c57655618b5a2c12aafc20704a555761a3830aaab70fb493b9559a5221cf221ac21b07ba10d2aabd1ed0add55562db85b91951554e2dc85bb156155462d190eea98703c4a6141cb8626072a905c7072415553e0739322a6b7085c9ad52a183fa4a8203cc0f100f144860769120941b1c0c506489981e22262973c0ed25cd50be28d942ea6cb08249b252c1861e4b028bbc09322ed42de08990b6aa9b00fc05054958bfe5252aa5c0eb013d5076193941ca5330c6494c55498a1a1342a77c50529dd531610994c4aa8f084c78653bd81fa4ef214ed1c50539466601e9198a96f0824a5b51c987aa4722aa2c3e723bd550e07f80aaa5eb083497a488180c2220243bc0e510ed3d161ec8f44aa831d0c9754669842619a227ac05109e94516195914480271a0c009553f811a023c9c7553d8a460cbc070553b8eb644d2a9cc6a30e5154de1b183a0a8bf04f4a2f55358d6a45b2a99d4910f951de63bc8003001a4db2a98c7170d2954be1b886ed0ad954ae0778012aa4b1bd41d2435d86ba0f441e3552383124c940dd42a581fe02ba009c013054950fe29182190c753dfe02b815e9e073c0c7f9465f8cbe50fc7e54edd8c0215ea443c7090dfe1c1473a46538ca6221a43ac6531dba21d477046538ca63dfa8bbc06701f245daa8ec25b063a0a8a9b5c0f926d5546e025811703560562a88c5fb2a1715542f954f78426058290dc6fb24361ceaa77c43f09a9533e208840f079e0f2a91bc1050982021a890c1fb032a48dc890533b841203ec99d54c58a3e17b431d54ab89ba1ae2a4dc01f29760d6c0ab543184ce0acaa08c2e506054f767b18e7d05823d5a9dec2f3263b015405452dd894601040758507087a4b74a64881f24ba1efc41d84550b7614b296ec4a3008203ac2d485af08aa4ef429652b98b5216bc2da8e48a54b013c25f8086a52b093ca4e824ca45f48bc50f85ad143548be2dc85a7145d236646c80690b4616e446a88dd29ee167a855c68329893fe62a5856c9feb210c438865088ff11fc449475f8ebe1cea7edc7c705453ef63ac87249e1b17b40ec4ef183ea03cc3be47d9a52a1f64a184ed7811602447864e778aca1bda32fc1e703c23bfa14ec0690b3e036406a829c88ff21ac328429da7a618ea131c41f0ca221ac407405d81aa031c126402584c6019c012805d0322064c75e405d9dae01a40338e8d093e3eb2012cfbd00ce009476b805d0cbe3af202ec48d01b2031c2a1826300ce0094246805d1cee00f40348e8d022211fc74b829d03ea46642c187710f2205b223fc0251dae098c095806900ce196475e81b7281a3afc2c288d4853b019c03480251d1a3b5c131812b03623a5c98e8ebc80bb0364063929a804b00940728ed7092a127c24680d9018e3ef429f8f1d09e642e2012c263006e01c47de8ef1004a3b5c24f80691f5a3b5c24f80671dae)))) (q (q (ReplayFast.packedGroup 6 0x3ebc43e901eae3b354c1f68d02ae2b42b432490169cab184c72a55afab5e5c72b6fc60b1c795b2eb6f96cb2e2a39221d9c3e30e7e4a441d957a594ae292c3058a3aaeaf28a42d18a3a9b6b36d4bab57a3a9165e6638c855f06ce1bda8f9c54d0c3647cabcbc6092b015b76bcc97972db95e860be839eaf3f3af498b8f1caf3b524438c979b8dea0e82aacc3e32ab20eca674c3e307ce33a2b6cd6d91a515b4eb698da31b7a16dc6e956d3ada616f42dc8d9eaf33383c72885b71ce55e5e2de85b91c155e16af297850e795e56555861b15515e4e8579093082a4072bc8c3e3075d5e3e1ef8ad4ae3b38dc30d8e3eae075c7458d861b1625558eab19702af1b2c7cbc5c60b16311de60328778af1335241f68cf8af0f0f9cbc2c3e319e15e0e6958d7b225636fabc0c18127ad5dfe1f183af25221d02bbecdcd0c1e374abbdcd710c3635cabbcc7f311455dde08d811d0ded5dd61b383a0aee7083431e49a987da42c24d2c9a90c262692bb8c95325055dbe090859caedb358c70a976b87c6507abb4c06901aa10341cf57678b7a3302bb2c6fd1cbd3376390928319b95d8e2948de0ab035604a8a43fd87f60ff2babd7631b7936d66da85a71b6a170456e4b11aeae169c2e08b109b6b36d42da8adaaeaf2c1c2da8e34aeab5d5cbaa85bf0b5237f2bb1cdc50b522b92bb0caa70b92327abafd75f0b7a1704546575f984217245484b058b7a17245824a93aebe169c2e08a92aebf30f42da8a90aebb5d742de85a718455d7661e85b118415d6e6cc85b11b695d662d285bf15515d5e71d8b0d0b6637cabaacaf30b4a2c5aba9c59d267e165aba8c74327e15d3e3818e5cae9b032c064840eae97105444f574985a2503c1655747ad8e1c7aba2c74727095d0e3049544ae830f9c20b45918e0a164439d573fa9be1cf2908c70f0e864842940c7050c361534940873aae7b033431f573b8a96153471d57398a6e14c4070528584364a12b9bc8410add5cd62d38e5aae67118c2bf4591909e1642b98cc8d2656322aac9c6fb2b254e0e93e938311455cbe2d685b9187951f6a3e8888a4071c64901572da51e14b2b95d1b923c11f6618787d8ae5317042d38b12ae4f51642b85707ae0e1f92b92c51b0c6d5c8e06188550c455c86382854d0c364a0439f4e1b8c36386a393c351027a0dca354c6a90e4d466e8cd873eae3f55148e8963eae3b183c3098b10ae3747749f6d3ed06e55c668dc9126a8b704f4a2d5703ae0637ac2d78aeaae0b5c146fc85a915e15c5e066863ca27744ec39157158b8a37ca29ec0dd0a795c4e2df8ca4ae2350b408580df06995c3e3578726ae1b048c0c3570b8aba1132b84d22b103d5c1e8dc85dcae0b16942df8b12ae0716ac2e28b04915f16dc45791a0ae03475c7fc56ff8c26549ab7ec44f1ff15beea45867294470f2c51183c6adf31c0c6fd5647827a591ab7bc3230789597e2e0965eadeb1d2c40a8456ade70d441c656f18c125452b77c60f2bea5232b76c701241a3fe2b75d243002946968d28722a1ff05f487f56e9803a00bc23d544f8a96513ab73c4650ced5b7eb6f96caadcb16e42de85c115e15b8e23596a8adc31c1c39e56df8b7616fc70456dd9c96170c6fa56db9c96171c58756d99a7616dc68956d786a21c041c556d58f961662b69d6d31b71337637e8cdcaaab55546548cd70b6e32faaaad6d52aaa170c64f56d5994a16f465d56d38b863662b68cd270b7a343ab65cb2315e616dc58656c98a3e18f2ad5c025118d5596b6595652b565b22b67c067037140ce88990330c8e4462b66d6ad07895b2eb6796cd2d955b3e71b8e490b6237bab66c5a70b7a37e2918cfad20ba3af48498f71215e0c741c4819101de48c2b65ce090b4a3962b64ce3b0b5637cab63c6fb0e021bf46a056c5850619dab61c6a70e355b062d68ca0ad7f4a5c30595f4ad7b5af4669860b19955af6309860f19855aee1cf871aad731a8465256b7878e0f2404b96acad6b025404b83c8ad67171c2d685c315d95ac6b5885b50b9237e2b58caf10b622c4ab57c0cd0c6d5ab61b4836b00615aae0a3922d046d5aa63598672ad4f1beca3256a586d21bdab51c6e70bc15a8630595f5224d495e0309256ad3f47b42ee569d858619dab4dc6a30e595a6630985ad24a65452348c71705621a9c3485697869e0dc2a70d4e10e7954de1fc9536ad2b186ca8a5693abca0f9ca70569182565192b47c6130b5a486ab46c46f28f15a2e30d873aac1b1534b0656898436106aa41c6ab29055a1e355916a898f1d5c26349f78bfa27dab42c613240d5a0e8fa8376ad0308b4326567f844e07a2b3ec137044a56dab3dc61b0c1e3962b3cc2312ce959de1b194a0aceb4a14391567382564732b38c2830ce959be37d86fd1c6159b638a86f6acd708b4a43566986c61c4c37b47598eb21c82b33d1a5292d59961f3930eacc704f42b75661827a5482b1bc2b12c6d597e09e95c4acbb0b54184565b845a56dab2cc1391565595ea2d8572acab184c39d56538e260e82b28c4810d3e16c4391889110d21a1ab27c7170749593638b9628ac9717bc37b5649827a29ca93fd27f2261570eae18374ac8f516ca2f479f90921e7c0d15645845a0894556564380a602c2b20c2490cc958fe1a88370ac7b112c37b563b837a17cab1cc3cf06c60fe41e356378e2e54dab1ac5b92c67) (q (ReplayFast.packedGroup 6 0x27ac012984f0c2628b44b186f1121e61749f28a29242a2862c2ec12b02824f4c5144fc3828204ac9e98a1a92c7263c4f5895501b2035431e896f0c2643044c789eb12aa25bc30980d901aa18f4c2685ad00d641cc37c806b2af2258c38b893b28fa162c7e186990d261b043af4fc380d23f0c3568948aaf31a0cabc547dab260e24a3e84a8b0b701a41c48faeb0b303b411a9857a4d601cac2ac5250989614e37c873f0e760e2434189930e2e296abd2c1bd24ed28b64c797a50c26183c516585191c6184c46a584d93d6263c012984d220254d4c27c9ef0c2627f2c26c9eb146e263c06c80d500d218f45299285a1823ebc2c490d094a729943098a36949f262c309899693e71c444fc932b142527ae37889f314a61fd44f98025149e27aa529c025149e11cc4f54a4f81b20354a06983b0c75252e995894a93e71c4437c898f00d2019c0108017281a18244f98969129e16e452788b902ba3a3c10d8a56949f253c37c806900ce008400b928493e7263c5278a5313e54a1652b821b02be06ca4f9d40d0c12160c20986f900d2019c0108017309a06e40ae88cf250a16e40128f711d7a3eb40a089f2b09b503430486f900d2019c010801704364a14b3ac15f036d4a164678a578b7259d2529c98f149e503430486f900d2019c0108017031a171c0ae8723250a3a3a527c0d50e22263c063806900ce28944af8a2f11ba16ec1278e8e945f01a403381b693e703b40fa82350f721d943c88073000a05b24eac1410ae5263e4ea8a53131e28bc4f98a4f0d36295c36195810c125032c23c71929a5287e304889c93e7263c5178715004a27cc35694d0931f287c5279847131e01ac01289f30d5a54c2c23d8470b06036406a863d309e0e24c26584f80d6287c527802513e61ab434986c1308e160c4ea8a5301b2035452b863d212a161c2c490c0b09b611c0359849a0ae163482f4a1f93aa294c37f85833092613c012872113e6222c421984d0ce6113c237919f143d613e4ea869b14a56136033947f245d612e1fc839eb093009435989f2b08f01a47d380690b06036406a8fad0b0a18f47d758458bfa1cda9fdd3fb00e9610e2c6858720dd27564ea91010c125034517858d0b0e42fa4ead1010c12035c06a80690d6253944c78a573086167c8b68a2f13aa103c2c283e71f69610e0348fa6b0830d641ef838ab07f4e54445539387a64e4ac1ec71729a560ee23789f6aa3b0f648f8475584b61d54a8e556f87ae55baac6c6032b1922662838898ab3f063cacf5177843245daa08c3d328215536074954ca9e717eca7954b7822e52da95bc193256d4bde07f92f687ef01841fb524b80c2492a8edc1f323b524c63a38930aa5b0184a9655398e1e54e276cc6831db242aaacfc1f52f95129e253803b00e54db60ca88990936460c43f8011000a4db2a86c08d2a190d26acf91e686830d241a080e0a8bf1804335545ba8be0d4ca2d583980b246740ac5837844a4702c1ac13723cd60ce02580869e5b0f6479658318ce659c4a45582f8282479ac16c05908f560ae8ff91b1a362479ac14d3a90e41609e1a99825826e51928e0c54b027215bc8e091feb0470ca4a0c53eda7da5f0ac10c085303f05f40db581d9ee23af40c88fac913b2274a4b581b8c1e477a34bc6bb228a1a5ac0cd09320863c7444f905cb02f024c04c84feb02b025404c85f6b02705fc1d25811a1a2163485f44d18bb21342bd8d7a72f61603e0be89910dea4f52c06c6f10de604a2c05c4730ce560263d2879102e5601e2338672839703a40e5580587c631e2c01c28305560d94139580185065ffe1558272affb0e941d182ad08195fee3d18762ae9f1becba757f98d1a1bdabfbc6090cc95fd61f18ab4afe7086420656d9820a0b42b68d6d12db15fc62aa855922795fbe1428674ab33032cacc567b80b2057272ad67b1caa3992be3d7c71bb55d961b19202a9771c64a5d4887910e5d92709c5c71c255d6ebad85a70b7a366aa79c627148553aea758e9729e639f2916d22d028d5fb62398500afd7189c33257e988ce155c2bf57e78dd21cfa43ac71510e95f9604a809707955ede04c97b6afc708641e34beb87ce0f8c5f557e187c60ec2befd7a7293d5f7628d863cafb70f7c63a57d98de21a52a4fc55b293d5f5e97185f486470c8c19486baafab0c8c176453d819214f2be9c20f03095f4602d8672aa970104aa557cf837205f410a8410af9b083c08f8182af6f111c0185519aa3235742de8d74aa3316e4bdb4e8f9d1e3d54a8c8e84801705b4005882caf9704440b64e8faf963a3c0cd8f94af97063c0c88e988897112c27357bb874a0e8410a8184ada35b442e197ba8fd31fa41b8573d81925cf22ebc7f91106175c1d8574f910e5d3ab64d6c90bed4ee638393b8af931634a8657c79b2a0f7c6a157c58b3e5592be1c3e308315f061ad949eaf7f139435c5227a44e0e7abdec1151de15eee6848d0f0b72344abdcc7172f0f5e9c37b571daf0e5c72b59c3e319c55ac6b5996b0af6f170c6ac57b5874a5ece09186f6af631c6443a57af984e16e461057ad86be0d8401857a786ca5e9abb4c06b01ae5da2969c05525a55eae6158c5b0b6e3112bd4c21703715e9e1b38030a27744ec57585c71bdd44ee2e085b915e1425637d913a8ebf1bec3af42fb80c60bea80fc6e70ad93afe82f8ebf212a) (ReplayFast.packedGroup 6 0x1ca2917c5a7307e47aa8fdc08d0002001491d51c38d0619fc8614fc78e0e3f1c8ef5127a6ee165a87ec207012a042492750f3849e0934301842c802b10fc0238014a0e7017c958502b806e044c0f080ed039a5fec039500d8406161cbe54fc38a2653227cbc5070b1253227c1c10500ce086496a4f51820219aa75fc0970656038274dc50d08861212530c11303e6073252dc4ab2245294e32281f925cd1e1e08f9546885300dc3c344238852108c39b4a2d887a12442b58454943303fc28c84eb0156007c27349db8d6619d24e5c6b32ae126f6c2f880a92f717f4a854829908620a24b1d05d071242ba47bd45927c9239e23488cc8b1709d434c82ce87eb036406a863d059a263c034806707ea06dc2c588e711ee23744a2d851220123de2d7981c91cf01a403381b7146e2354395874529e1162e0348067036e162c46a85c73039162e0348067036e16b4c0e985121a10fd61fa8a3b059a263c03480670b1616b42d78a6511c6470c12b81b88b170fd451d80d901aa18f44ed858a918b03949f343f58042005c0af80d901aa18f4166806b07ea28b488088c512aa28dc473898b11ee616c82f48f7825647e4477cf831141239e03580692182417c1cf83dd21ee44fc3408a30918b0fd451680d901aa18f42c5c06925090fd64c780d901aa18f403580690aaa17f42f988c5220223dc38283f512d216b488290731f7e162ca3e893b11ce617412b961512890fd62aa82cd131e0fd488089f91003485450943f58e0a15542fe85f3037a04ac06a806b00d2008400b85ad220a41cc7df858b28fa23bc9c5815703ae06341d594652b260d5c18e820126be20041fa48ef80d615542fe85f301aa01a401081d711de0d8cc3083a891ef155491748c5931e184c2aa8025140a613a166c2cd01ae03544b18713081e1c448808a2d118a263c322806900ce095c47b81b327a66144bab88fd0b5e481c7a848f792c6095c03480670042005c0dc8156859b23144b1898f11ee16b42dc85c3059a272c4e389bd26562702166c98f118a23dc2d68fc312c6095c4c788c511ee171c2e185b90042005c38c82cd02ae0a7446742cda81a182403480670042005c0d9815f12f60b344bf932b130525ee4fe932b14310b36035806707ce5514a7190f7114e0cdc34c8811059a25ec13a971e91ef258c4c7952911ed27ce8e891e691ef25a44b188f7118a242412b89f3146e263c06c80d500d2294c31e8f970b1240aa4f9c71913262994adb89f3028228924f3d545139f537cbe148c593ce258c46289cf01b2160c06a863d220229944c788f700d601a488290731f7e614c452886b2d0224224f3c963118a23dc4e7910101b2035c06a806b146e1c6438a899314b6299420783e721ba41a434186cf21e5273e4b188c511ee263c06b80d50c12273c87e87130e22103c5278a3b13c30f9c85749cf918a263c2c189cf14a5276e03490bf0b1a3eb24e7c98f0c26160c035870f14c20094c2786b521a642fc340905c91ef263c4f091010e22273a462c96311ee2314304898f281a273e4e5861313cd24061ef89a491ef273c4c78231045a22c44c788c511ee1be44e7822d12020d44a32812b260d24064c786091202184c4874901920201a42cf898a92031c6448049cf8df2263caca87229337224c43586e10ca125de1f1897691ef231447b896e92f7474c47348f78c12263c03486130b3e2552462c98f12c61be406c80d50e46222c42d88f70b06231431e897b13ce1d7c36086b9099a449c4e784df138125ee1c386f90e462254408806b00d2019c4bd8419082e086c19b8ebe92f701ac03483dd073d231637c8723111244dc4bd88c512de551449d48c592f6263c37c8723112621acb4088c512c601a4033825711de06cc1a8969092f723144b186f900d2019c4a2897b06a2095c8fd946491ef1be44b180c700d2005c4ed8e9b201a25144bd89e706a2167cac9875f07da1b044cd86b9272e531412b88f70152197ca32500d93b6263c37c8723112621ac44491372d0223bcaa2890e9d371be43918889226e272c4c595451475276e06c80d50e32619431e984c918b263c4b186f901b20354063806b00ce0954b3c88c5004a40344ed8719139618f474d49dba01a263cb3c8963118a564c06380d504aa01aca6d92070e2a407411889db2af24172903c9cb07ce262a806d67901aa23144b180c704aa1be44c78723112621ac903802501b203542c1863d00d6019c47b8e9bab261d7c1908231201a40ac74d929f0a2a55e4a9548c5931e258c37c88c50e46224c43596811161619638c8a3ab097145412d8ed8acf3258c4c786f913ce59e447149eb899a1ae24b1d84b01b227ac06a863d12c64342c31c02513dd61360359073220a55e451887171316618cac9584b93d6612cc26586380d601a483983891f7d61861ee9592b0bf1fe44d2585d81aa0084c2e83f903ad61760358069073d4a5e0e39296b097263c2d68fc2ac7705048e6522f804a28144f74fc3804a27bc378922f140b485450249a586a60ec24b1c60912c661344f58a2d30ba28ecb1d89a506a61be4378984b28ca3f0c480584b81aa008491785fd03ae17cab1dc98f13d66174516860912c6613437c86f11202612c52783511f864734a3287eb245e19143d885fd2c7607a2c25c06b00d2612ac2ed84d131e16b4254888b1086))) (q (ReplayFast.packedGroup 6 0x544474386390a261344740585d8826039c2e88641054e61747494e799d0a39e40cb858914f1620e8e28601042e15ec2ac8184b0bb07cc11c87b70ede4d0601a809e8ba3086c3a381e303ce17449a0985d1d523d2424f8f469e7f07e40fa8f3eb0bb4d0410d80e7054e078c0f387471d5239ea9a0c7470c02529430087470ba2039c15381e304361994a7b93411d21616ea1b91aca8a308641cd85952a454d060f1945130b53b8ec498e95032a3e42754c6010cca19a42bd4e939e8e39ec24f8f48957316242e545d1b11a18043a3821b1dc6199428d805903c6039c15384130c82159ca5294f7270a2ae42e8853926826244c2e8ea90f721d9442998970b9616247495341882653dc55c81e301ce616cc4c82170826159c3dd88170476172c0fb8583264a3f8410b83ff31064d02c2ec1e31f192ae60f1818d02ae045cc4998908ba317443a3860101ce0a9c0f1821b1dc61994a5294f7270a62340f384130c82159cc2e98970ece1eec40b823b03e207dc0fa985b0b96160c7f08575157206e498f93249573232c57488c7158a2a8cb9c925507fe2ae2c2ec7470c02039c15381e304363b8c33294a529ee3a422e8c7470c02039c153821b1dc61994a5294f7270a527420986410ace6254a7b81e30136086cc2e818d01ce174440b98998ece3a44c4bc03500e5625602c81e302ae045cc488a8d312706840cb8e88b123039c74a8f91006a07d40ca985704753b8e7718edcb11f032406e853e9dc7086c07382a7037647140f381e301361d1c20986010c82156433286691cf63d2401a81a100e61d9c3dd8ea904763b8c0f881848247048c0c5588d8436622e3a3945eb1130d641d858878426075ac42c2170311620e06988d30c7d61f602d937f88ce00c296dc397085d0a9e10d87470c020a9c082866a9def023c0468ef68fa709743e9522d822248b27c1c02f005a3e0a916c1f5031e079c01e922d04753e0e1b69272854f019c10d87470c0261f433282a7012a24c41e7936729ee06d2153c6010e8e086cc3e818d054e19ac7c193a103563f5477786010e8e086cc3e818d0826190496d81f304761edc3b781e301454b6e10d87470c0261f47c193a1035606341538f8c9fab13cc9b54f838c021d1c10d987d031a0a9c33586650a36019c20986411faa0d141a182c125a63e0ca2381ab01c207c411d87b70ede3bbc7cc8f8d2483078c7f2c03f013d3f5628d84bd085e08647f285550c7d3e0e3a386010cd6199428d81b527a6085c31f42a78c021d1c10d987d02c619ac0da81f50cca146c25e80670826190411d87b90f6e1ed43c887c91f0649040b8816b0b06003c9bf842f05760d0c29f92db09d23f5415386b90cf6454a7eacfd50b123f5a9bfc5750a3608647f2809507fa05827f2c2190a363f9427485f70c7d3f9628d853e9f0718043a3987d02c619ac0da85750cca146c25e8067310610e421783cf0432511ca7b8f8326620c347f28fef89d214fa7f2c0610bee18fc2c1816d022a3f949bf8feeb10720bc0b1851b097a0aec1a1853f09d2511c7c18fa930fe6206221850d09a561fe82b8389215161f63d3866ab0f7206c3bb58798e2653e25c4cbc714fe08c45c45877955a2aa43098ab2b0eb04041048254a61b03d498658738d4619d2be9c11f2fa5464e0259192b0e3012c0ae586f82020952c36c61330d761ac118822d14f161ae56e8227170561a6c348dd515ce089c5c65869b0d22f2c1128b24b0d308c41168a82a653125c99458678a2e142c325438f80c2018c1c75861a9820b22c2fc4df26f5061e08b8186ac5718a4b1585f0b0bb3c7480e985b83ce078c7b894f71fd1614e0be81b8a2d7054c1c2491da2d630e4350869b183e30dca3c916b18721a8460f846f185e113cc29891d18621d6e8cf875b0951614e48e8c3122d630e42d38c2f0b62307cb3cc699094924768b58c39123a1c54b3c491da2d630e448e86a1183d247634c891d124260c4bb7c55f2ede1bda9cfc0830995493e09b8b32a2d71a643978699249e307c34e916aa49f1d0c61a87310d3230ecc268c31249e30bc39686f1273d493e30987050d32168c92788432b9a467ac26c7110e5960fe36f94e2a2d745ac61b5757852219d29c1c5ad27055a46bd6803102920dfab3cc69b186d56462a485a72b2215bab13c51f09cd585637a86f30b3555e6abc8a970b722a42acacc4518b616ec54c55798b8e1704620552b8c4607343d188649e6f1b0c34d8f36aa530cdc168550b8a86136427f521d8d824872a78c23f279b1004217538b87aa4d12983cb87260e222c3f3938b0d625404a408b650de6486433a962716a14e2e9c58b8716ee4f3459d94db868a50429e6c28d16754e2e5c393cd17924c1c44587e729b6102ca78827505224e2aa6dcb87260e222c3f383ed16ca51f45a8927b04ea53c4a6d83d7167553c63619587178d536e5c3930711161f9c1f68b6528fa2d4493d827506a62f241ee8889226e210c3fc95150c122cec1a2956f086e0c0c16a83b5037a2e844ed8677172a43e422784ef175a17d42de8ff9177d51f61ea945985224d129f3c4e50be14f365e4869b0d422f1c5ca95cf17414c1e9838b3aa71749ec5a853778abe1672983c34507ae0a3418192b117924a0c96ac6990ce94ac6a4186b12a0244a4165528580b65eda927c87111424f34325523b8e86) (q (ReplayFast.packedGroup 6 0x4a8ca024ed38d121bda6c9c1610af534066808ed3093643ea680c48f092a3b6a677d6cb22765b942e485c31611307653b8a7d0b722a02606c7cd28d12ff66808d9307be35025f6cd0107ce0f8c6774beb97d62fb45fe83ed18392fae5f58bfb07be3032bc7d6592f1e2b9aa18d43105a55966b2c8ac0b227407474b81991f255f1eb8e97c69a9f33fc1f68d4ea31f0f4c8c759118b7232542dc8141170d56566de8b8b02823262abcd5792b29643ead68b0eb21b5e9c9ea4a919522643459a813d1655643609b813917b92a465488a6902822a12c85c7cd1e9d642620a87cd1ec5641e0ca8170b20b460c00a4487887a121a925c1112495640e3c7925925316406072944ab1ff01440af58fd905e134ac7dc05902bd05d60ba8128b1f31df4a9698f7802212128c7d18f04220f12c7ac2410cc929fe53f8baf027a2d4abfac2130bca076ab2cd7f5156d56b6ad6965916ad47962a591e50bb563ce1f183e719d95f5e31d97d701c163c609281d6b1df0414c1958ed8ad6124457556b387ce5acac75cd2b1af60f7c6df58e99b0a34c41ef8dc6adf31c14b7c58e785320e02c72c22d23fd638e2a9966cb1c30a44ac358df8582132a751c5490b4e15ba1e4c099012e02541e483cd0e6a1bd42fb465f8cbe3a8ac0bc60508e6605ac6ec46f26954f3e30093ce9d533aa4aa257d781a6033c04c80952fad636e04980970e660c22c6cc3cf2fc946f68de85e08d1f1bcc34758d7a02e06547d253ed86a64fb2a3bc7130e59070e2869476837f06fc0e192389dfb025c04a8363231d3a8677e8ea0b1ab17ec2fb58d383c608dac68c8270f054e361eb938ca73b025c04a83d12739633e0a58179036d4dee016856126f6621c2f858cd87a60bcc19383cb04220382314c03103aa5ada26bc4d70c5217c2c65c02d05ca0dac9cb86bf231e14840ea84e6ab0711e4ac158c985ca0f4ca0898c7861203f405558c5850a43e2c61c28d21f163061e186f6ae7f0f8cb9f97c2b17f0f8c4de97c2b17b0bcc3ab58bb866a1aeac5cc52125f162de94e8876953b0404a074a6d953a2af40a08a6cb16b136435c58b384164f52c58c11102dd62be38092612c7d62b640e8850a5974b2c74d58ab85ca4faa983d307179562a63b79198b14f37bc0a08b94b14b4b2c03b58a3903a2052c50c50722ab455474d585d8992132cc2e989f89e64de2766c0eb1d9a3a6ac4ec2012f95129e07884a6b1370904c4cc62f0cc962563809828b1271b04a8a4e479c8e171c58558918b721704590588d976204f45aa585d81fe03e42654a2d808a28b2bc6d7032f1a2c92c11d0611f620e2485957e3840e4932be7c1192a8d5ec61ef912b082e0b54b17579baeee00c2b76d37b2d5753dc2f8564b80a202c2767c28d1d9d5446080824eaa1304ac9d054f58c0a11cc2bc54dfaf6200c2a5fc523304552b6291851f0d7120a610997e2896b12d44148ff8a8a30d541b942398c8e08e2a15c05f01de4cde18780c2a5fb1c64916c17d0b3946ce30795149fcb04440fa96aa9f0717ec0ec4f53887e134ca5f84569e9b154c4c84f4b8b725bb27a3d1c50c023d0602c85789e7f467c2a491b29e170fb41ac83ae9d27592c1e547cd9e161f347494f35823204742f94f0b83ce3a4a77ac1e703c23bd277cd0a90d02414a593ce5d164e16a47264dd98de25e6a680cdd91aa20fb468040138a2a004a776c5892b3d3bae01d843f2a123b9607280748f0707dc07a87828fef44ac1ef87f69db318142c04ea9a9be521a752d4ad0cc13a867508eea9d3b3a747724ea39dda3d240f18f549d433d4c0f18f469d3b3d040f18f4c9d273c040f08ef88fc3124421e825f0a2a3b623e6c1e51f891dd601f87cd2a9913463e18774854f1eec3f0423d81ce0a9c268823d1d1753d40d081951f5917462e881a1032a3e8a2e8ce8b032e3ac211ec0e70ba2104c320823d0f6e1dbc0514e8f822a05b2498d77702ad1346300874704361344332866b0aea01642e880e7054e104c3208069042e3a3c11e87b90f6e49743b2876f1262026431c84470c4e4c94bd386f7073610bc52ec32325ad24c630087470cca085c08b80690aea29749ae98150bee061449883cf02c129763a386010cd6199452e842f042e01a4a23834325ad29763a386010cca085c08b80690aea016452e83d5079e055ca2894471d260ffc19a8331264a3e0c2c1803122f64cdc7f28ea31d3a3a94a158ea09d271d1c332821700d219ac28d80e12f9e5cf252ec74714b93a3e3a3818d022e0164744d38502ad39fea1b82ec89a3039c153821b0e8e18040dd84d11cfe067433298831d1d3a1e28f85ed0f5139fe07382a70ba213442b38641082648b473f821b03761d1c11e87b90f1242dc30086651d52620c7444e7f8c82104c07384d1007a17440cd8f0b0479134610d87470c0213443354e798a3e1ea2268c21b01ce0a9c0dd91c50ba21d1c2688e79006a39fc74381f303f23cfcbe98f4a9d0f1d1c07382a70ba2086c0dd84d11cf200d4209864104724bf43dc4e7f882639fc10d874731063aa479e8f35034207ccc2c4e7f83ea0654c2c4e79a38a086c74098831cf239fa740c6010cc9134610d87471d52039c15385d10826190474981f304721edc3b784d1268239fa268c41301ce174432082a7238a086c0dd8e9303e608e43db882f30ba1344c418e7889a3) (ReplayFast.packedGroup 6 0x16c45824e379c6e16d42e08dea9c6f2bac2d38aec9bdf558cb828def161216cc71b526d811e49b2a99d5330cc55c56b8a90aeadab5b5433259c18b3a045cba959bf85d609cacdec35306e966ee8038f9d032a3a9acdcd04f075a414acdbc331056566ce1ea99b2b36b071c11283df23fe4e64c4459b386fa1bcc395488386b2220acd7d9af0b721ac432086b32f5566c62ad8f26b35f66bc3598c20b35f190424685c30d625eaac3dc04108aa61ec04f46e58dca51aea3586ba834b018402f81a4b35b171c8f559ab9f8e228445387e70ff220448f397c325fe5f82cd4c95323d5669e2d684a8b34b0f8c93e59a3a0a6416c803905720a23e74189993ab0335e4cc0c59a1869610e29b6c50726d9667e0fa8236b33b0674986599b833a4c0a815c19b2055666609b813d1701665e26f96eca1e7041c87951a9b29619dca4a805305ee46a2ccac46b0cf1664e8fc920591423f263fc885b24093d767bc8f651e7a3a147aa8fc91eb966460eb81dd042617c2c8dc5113235663e00e802b02b14d46065935094ff29fc65eccbd027205045574cbd961604dc65e598d81f602ba80fd01f0e45662e3a394a4b3130404a4c59878a2619142c28485315a172a05dc81f0ec6121405d8072add70f7c1f68da48fa703cc20a83ad0fa54cd6046825d2dd64cd2a83d50708b1661628c84e6b307143c32286228853044c21454098a1e5022a81d3470a0e540a0e1c091038566061559202abd70474af55919b2320e7a904c245241165fe15683ff2f4165f6316859eb1cf18040a9857b0dea155c2ac98e6ac370f4c17298cb2c355aaeb5592e09d9f0464767597b81f665e602880aab2ef158c2b08298b2eb5eb437b59738dea167267dcce919f55676326959d0bb550ce30794330bb965c635f83090a424a32cb7ce551ce565b67178e330966347acb5c02f05da0cbca55596985ca0f4c184596787be0894c4a51d1ac7e4744af2438387b25eb41c1596187aa0e12cafc35b029e0e02c4dc35b1359624611294b0b03b1ccc39a989aae530d6c90155a58df61bf473587011a6e0ac437c86a70d2955e61ec828926895586016801f02ad512e09c813d16a150d695c8bab026e32e295cc139027a2d3a888d2b9222217042e38e369c8f624472354178132147ca0b5111a572444472c513d8a6a458a888d2b90b7638ea767c20703b1232689e88c91d1a0e7c767913d1192444474651719f563dbc0c88ebaa27b44f408c88c903b2081c7454f41879e10ca464c8c902320e7ccb181d903ba081c1e7842f08661cc415a938b02ae3d040ad513d8096444408c874702ae07641ea8207086523261cf88c9227a3b3e3a38ecf03b60f3c15d8430a27b2324888c39f3232081ca8850fd82824792767c7470426081c3328735086523264648ecf0ce53ce6ab08b23161a168c58b48c9a1fa3b3c79c88c8a1fb658c38c93d50b360d8c1b3821322793ce631c839f00d6658c3a38edd1e72180c9e2866b0426147c12581db1d7e4faa79cc6390f5239e426580dd278a46747c148c98c723b3ca8081bd099a0e1c79c87a91cf2132c329850315ea2bbc5798af111922bb4bc696b12e4245c4a1a928122223b7c7df81f7064203c49254f398c72113c7679501037a1334cb184ed0af65314265865315de2bacbe295a49d9f0e7c0358ecf091a657c9ea83a30e26658410382b9057e0ab415e90fd086e07640ed802d02320f3ccb384310e8e093c8c580e301f6139ca08850108d23a34bc695791dbe512c7984e8db03a5ca479c819f1d195ca60cc81931cf95586ab09729161155862dc956095ef2bdc57e85b91601657ecaf839e9d9f0e7c767995f86c60d9ccaf913cb2cf10bc1b183cf27aa10c43a39965a31618f2cb1c6f10dea0e8acafc20732bd65861cf995f857a10ba767d5c707460e7c37882bd086e10bc10381d903b60f3c08c84310e8e15ecae383a30e2633bc9ea8635073e01ac15e82b9057e0ab4217938b040e462c0ad937d303a5e347c48ecf1521644e1e781d6aca71d14a809653057a10c2745ce8b322565761a89824b2b7154ca7a5959828247f42b9595788d23b62caac6c10d75654e8e891deb2a30e342c391deb29f086431e594d85ca1afaca5c4df0d7d46a605480ff235165261469586b28f1424102882ca8370cd4a0d594582320762bc7cf8d03c63bbab2cd6592f1e0f9c1f68ac28eab0e243aa534381ea4d0a8f8c3d523e1650e36785210d7d65066778f708c4b191c312593f907614b2a02c519280964f62f281d8b27364e4a4e8542a80b12ec7f75347893650123e1c25b00724d1ca0247698f861da2c9dc50703ea065c24b858932760034c7c593b832e125cc9d59178a420ca4c8b593b83ea1624a96593783ee64dac9cc53f0c06150ac9bc415047549c6085927085470e241515935905e1352c99c76b107e223ac98c50b0642497a994c507265164be282852ca4e30ca4938592d81da0684039592b86360b62a96d52d090964a62479326b24f1e5cc92c83f0a59648e2c68488b14b19f425098a5091164860789072b23f08540c5514d820e4532c8ec505323710fc2695919857610babd9c1212f65002e41d88370f22002ac8bc06702060382c8ac1f7062620b2b72c08f0632497ab65c217030951a600782a2a80b03c403a52a381ee0c7c24d8012a2770bf496950fb82e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9c9eb5213b38647acaca50398a2e54127ccd9d523d53cee8d899cc9ddf050456d4e9f8d6255c25afcb7b1af658d46ca4901846208945bb43b387662dc409e8a6e8767050409b8ac885af008c1ec83d307ae1cd43998b5f05ae3bbc74f890118f6358c5b781412cb656dc1d98d689d3f52d42ad8e9e9ddf156c6a394b51d3f137c793985f2ac618ccc78966c85af2d7c1e983d70e6a008c1ec82d71d3e3bbc1f68da7191a2dfcd0681410c12654c8f34eefb3c6008c1e983d70e6a0b5c5af83d91d3e0fb47d083590ab63bbcb69828d2ae219dc34c844f2426477c44e88a12b2a3cec6de4eef8e22165c2ce860902c63f1a74fc55b207236ca16bc3d307b2008c39a8b5f05ae160c2e99a0d0c123a7c7cc89009d3f0f7c1ac99ab2a890b5e5af83df0e6a0f4c1ec82d71dde32d45a58e9f045a1824a438a43101606f4cf94eef87a60f645af82d70e6a3bbc909c60934193bbe1ef855b24263bbcc4452138ffa1ffc3fc886b114e202caa28b5720f308b4ced864e85af1cd42ad90791f4233643838f2730be652c30481bd05ad41e6657903fa9e6189c9b3859e9a371c5437b812533f92d7e1eb83d307b2008c68d8b5f0ab640e67938f99a96a156c31984df30be1ae44ee956331e23b4c33a4eef837a617a5afcd2119ee345c6358b5f1dde339268dc7350e663e646908cf71a2e31ac5af8ce51a360504313866504364fb27ccc7351f4233b4638873325d63e627d0c62734193e668d493ad089e11ac6938b652da265627c7d3670b393bbe0a09a00920338645d38cb51ade34840a0835107be0dcc3f287e724ca202c4808419037a08b4a798e2c9d3f5514cf688a1195e1fe4bd294f28767086cbf542d785aa0eca151ccb3174a35b46d88e2b340238ca011c55b0e6a60542e983d907a61cccc6e89f708f2119c23982a3031a4e840a59a132d56008c12c8285341a551cbef863105c63bbc2ca91950356484c1e983d708123e6416b8e9f20850b5e75582d69d3f40fc81c8e9f1f9a127c1d68d569d570c7418c904e85af3e3c00280391d2e3a4475581f7075a0b5a7c7d2af04f2403c755875301da3e3a7ccceb520a641e481e831700724aba777d7ef0b3a515c3799a0885471ccc39a83d331ba27dc239847907b20f5c9e99603215641c4128802b1e6a045c08d81190c1218c4319979931c61024d0a9a0b1d164dac3d38087051a5f5c07182a33032668c0cb8fa11dde3e94bc7974b1f3160667f48f1d03c66062d0bd82716fd685656c8abb160629d4cf68afc8547404c7c99017200e400c780825b338e0a8abebc33f068e5f5ad09c55b302a4e84b0199d729ff0b34a7f5a11a6f20c12d07ca7316fa08c45ca5a0d8ab6290c9b38598b41744a415983330d75682633882e304e61aec19986ceb40f1bcc2ce49f393e6543ad02c1e12f85680e1f19592a6af53cc31393570ccd680611693ecb3ff55ac9cc9248ac0753cc3139602a4930f8c4d24793b1120ebc74787932491647e090991eb3fb66442fb59fb824a0772cfcc54d0c36163acfbc3ed23bd34c638086fb1a61676672a8e6c9c4714a471159d782960544018535f83e64d7acd6c60133b164ee11899aca05707cc81542a3863a0a8ac91c5133245641e07a993aacab07d4c83537b8e0a595226dc4db26f550ae047942aa483039c92059c9849206eab15c5fb2c55072e0fe81cab313042cce4593d8e8e675ac94c0673311645e2839928b1a70264c8b57338c0a5cca26bc5fb09ad464e0d59192b12f0394c4b4ee5806a3b92c3ac1ad30e940360c9900c9f8716147e14a6183c2298275fc06b1d7d221e38e8886a76317f49d84ef781163bda7a3c5531e8d077e10781deaeaf1ac4bab589f81fe627abe4c6010b01526e38c949aa56f044495b57b58a265f22baac3672f69594637f965080f3068403c48878df6221a582cb052ea951c63019470b0970d949fc55259bee381c3098e00aa0b3c64be55431a8620b42a63c0fb26f151a607d80aaa3d3015c8f4535f81ce634a855c15702b601644fb4e8f83f63a3a43dc23f085d1f263c887c928d24d7a3e7c05702ad1f1e12d90ab0f8e1d4c43d87cf001209e243dc6db21251f3e34194c70f9e209cc25887b09323af416390d29fdf14647f7449384260464c9e44278842109c39b44878926121a768c6f12a493406a828d01093e125c2488ed0aa0b541485e59f58c0614d423584f8b3671d14cd95361a6c2548acd6d7c3251266b2131c22d04c5539e30994e6adeb184ccf654f98e2253e2b33c6d32ccd19be33796f4b3e71fe4c4459f187da572a2a2c6090a8965961069964b3df1b04ac059ed845a3aa2cf5c6b1309967a635a9190b0631accc1859e788be15e2cf2c6c30815678e23595758d6655d2cf0c2252f85677e158839eb3bb113ca3c59db8dc2106aceccf4d238a154cb6a553b827254ec75159d78c025902cead2892f85587e1eb83452c3d674e3519500b3a33a9429f8660b39f66dc89483c4b39b05040f4511d8a524472ce5ce6d038e2f42c6bd8d71d69547e045805f01ca547ace4c51d0a854916072803500e21d843c6881d0116017c10185131f9e1634922801102e20a8424559c78f8e1dbcaa659c5a44e060ace1cdbf02822e32b82c12106d9525626f96ed0ac6056402c805129292c6671e85c11631558e35f86b91c6f0cbc3674b059c6e) (q (ReplayFast.packedGroup 6 0x23ce0ad806700d623f47ae43e1826e04e463e432587ae1cd439983250cca0ea6d04822e864b0c9411080230b060f641e983d70e6a1ccc31781db075219ac1f088f313662c7c0e389e11c52056cba58f489c53154c52849e18f4e627c74a865f1dfe01640ab810f022e3e444dcc87f0f1e1dbc43b49b3844a04dc6e781c71e92056c2a98a511e8e1e9c0ab81171dc523ce1d4901c87c31cd439983a90cd6008c1e9862f03b60c9411083d907ae355456a8d89044a04dc7e58f550382056c2a98a510c721e9cc4f902d1d323c1c072803507c226e44da89b31ade226c186973887c3143481443a980460f4c31781db0c120c9411083d907ae1cd4399821b26a2196494a840d01c6040407d810707c226cc56a8d89026e17440e083a9238a3e1c7428f031dce3d946bd8035062647943cfc50511350ea6110802307a61ccc39a83d707b20c94317929501f60f8456a813702b63d1c8ca879f0fda22541d4913125d636523cfc3d3239a0ea61d48cf28ba307a43d787ab235e46e4b4f43e18c5e4d4420686590436076c1f08dcf15ce071c09b91b103d10f8610d83e12e9660ac7229959089e458c71443e184363d1c8e2812b232a0f847f981c7276a4bac73643e1a38a04ac1ef982b1a6e0ea638c9438864b0884011858307b20f4c1eb8735064a1824317862d03b6326c6698973156632244b8896f044a47040e38cc11f963d1c8e293510cb24a540ab812b232a50642068fff01c6043ccda91ff1f223f7c7f987ab06260f848dc92690a0a177a192c22100460f641e983d70e6a1cccc0c8665045e086c104820b2c2a326c6698ab3191247040e38cc11fe65284bed422187b20f4c1eb822116ae1ccc5a28b47064a4bac5aa43258e6a1cccc46422f9d4a4b22110c02307b20f4c39999d5341e182411083dd045e564c9758b78845f1cccd0783d307b2008ccea8609045e680c19291c525d660da192da0f0c5e0f5c1e983d90442103406b80d108121c640ad95610aa63d1cbc3422f8e6a1cccd07862f07ae0f4c011822126160934335840d066a4efccd19a010aa6294431c86bc84430f4c0119a0f0c5e076c30487330e6a0f5c1ec99d5334619044f0866b0442154c5288f47238a1e9c095907102ae009c08b811b045e479c3f287ed0fce44dc9328895101647ac19292eb17150c961f1954524925f0c76391211f6908be2c18b6b045e40947e590fb1f2908be1178ec7032a3ed2117c41507ce17445ac92d70e320c941d442218c5e076c304858302b61e7cb538b7516d623cc5b883b3044208bc2a5856f1ef23d248f2884907d23e043f6850d06e651448fd835703855a9ed0083e3215d1e7e8128f550f3e0f8cccc49e187a6008cd07862f03b61824399873507ae0f64cea99a30b06086c32c9295020e27840ad879f34025f0c1f1880921ce426c89b86db0e811e7e5ba8b71076667cc2a5856f02c61e7a4f0c21b0e663d1c8e2812b232a4baca1c87192d4e2d644f08b6aad4f0d4c9f696a71715683e39987351d4a199494a9a098412167ad00cb85170266648fe59f396d60ecc79e8f791e9243ee1f390fab3ab2f145bd835333aa2ecc7a391c50256055c1b981170fda2254a1c86f90e221c8c5e859db8aa61662cead5ad23f9668e5378a8325d629c4540988d9f32680cbfbc21b2fed072607981c8b06f2f0cbf38bb123fa2de2c1ac84311d54ed620c880b101a1f9c44693b4a65f334cc1b8ab2a3fb47f447541c987620ebc0e4825d265d57a65c28b8117162d1caf48a70b0331cd43998ea50cca081c94a57e7afce623409c8137197d5f9e5868a8102822ac2b01d60323895f6ebed8c88afaf31dc93b8c66af4b04acc10574b826e643ab55d1af216959be34d8d8aa523543c9489248a9a30cdc182537587c648b6bf397e0a16b56548f38c98a1174dd40504f8f87be6222709c3e307be2da25bfcb7d0b6e2e1a57bcaf717662e045d68a7707c6477257bc137321e2b6c58482d7845a5f0a151d0ad21161b6c85a402385ae3e3cc3c96ab0c4e18241e982d70046156c1ec83d733460a8c5bf97d71c262bdc0be94572cde53449168da70b7236b2916c6990e42222489b922d2a1e5e3aa68cd630b7235a2916cc7b2a1e32d25bfd7d70d325d2c9168b7f1b4e358c5ce822d2f4948b66d698191ad12dfe34c974b2c6a2dfa151d9a31f1e5aac313860907a60b5c38c80230ab61cd4c0a83d907ae5fbca68922d05455bee1b396fa85470a8c57b97d71c27170470942a396fe0a8cb3787231116224c3f3886b33aa351c56c983519195346a3c93f929a20d9ca4559d5b0325a046b45819b032680cbc759a3b3c63e3aca9c4df1e213e3e16b87190ab648b4011873532a60c047c792e1274e19da7c7c3d305ae1c642ad8f8eb2a70f5c1e983d900460b5cb55860933461ccc975862719de2dfc128815b0e32156c7c7865e96ff2dbc5bf8b4b174e2e941a99952b3471cd41e996ab0c4e0f6416b83d700461c642ad85d30e6616749b399a325c166ae074889ab34709440ad92eb19de40747f48f7114c207849219a0f0ee6668c8cc8f1cb347530427593a71a01654e37d9a0328ca358c0a08b6eb03331ecd018cb4afd708b4b9f57d7974a0a8e70b8cb302820a8abd2cf992f1f38b45d396351c315d2e6468c7b196a32cc1f1889cac0f581c92456ab85ae156c1e987351486) (ReplayFast.packedGroup 6 0x1b44a8a43258e660f5c1e9862f11661cd433582470c5a0c949be80e1282e13f44e2432582fa030638c89b280670f5c1e980c1303a0c9445980329373112c2ce48b382fa1c6403580d70b3a103437a90fe80670304c0e87330e6a00cc330866b0c5a0c940be8719116626ce2ce996306623b42459c247288e03823eec1411af10c96060803307a6008c1ec83d72a820c923afcc6516b20504673475599122dec0a08d7a8a2331d45b481411a550c96399981d08121cd4335821b0cc218240ed83250eaa2dac6708c7722c235541a887010a22564a3aac75519e633c437d875f0daa4a7a3aacea9191236545bd835128161c04a32812b0fb90c9610d83250eaa0f7ca058ff313ce672a3aac3250eaa34dc5b481c71fd11f760a091c531d51d56d0183e316ce34d40e38ff2864b0c946828d0316b6319c37d959306a61446a32812b02824714bc4433d9b9e326c6df99c323f90c967f490af025a0fb40e38dce843f04b496841bf87a60f5c34d994917d900ce1e98023018260740ed8fe9043e424c39980c10e6a00cc33281bf035a05f43e581bd031a0bfca1e979e843f030401983d307ae087c2cf822182fa102210fc0c10e6a1ccc0198665031a1904011858307ae087c50c82f9060208840fe8325067a1f7428890890eaa3e7a3eed04b1f361d562ec850f1e323a3a288c18d0b06097494c87d50f223a3c7d6433da10a41247dc825d32063a3a192c583035a431c18981fd1d7a017c07790d1051702342ec850f2e45088687790e5210207fc2ec850f0c46219c42a879128563a3c76391791f69087e85780c10e661cd40198665037a0634011858307a60f5c78e80e9301e087c1108fad0f964344a1e85d9025a2dd2110c3132a1a143c868421f8e66030439a80330cca06f40c68023037e1f2c0d690c70c723af485c943d29ae42fa0e1c27f051600c20dfc59f006700cc78e80c1037e196480e81f30c5a18bc0c6864100460f641e983d70126286417c830105fe627c07f822100ce0124070830d038663fc0da817d08125e4c1538f65213e426c83b903b213a044c02181e100ca10f499a41c3861a07cc0c68583005a043c0bc81b50236070c2049793054e3e8c030821e854f03cc19e82a7047508860dc81bb02f263fa10fc08d20ee40ec850909d1f460974c828e8e843b1e44747412d9c2604b45c640338cb206fc0608641006504c68ce98fa806706342c180330261070e38c923f321900ce1ec818d02f240740f181f32a9e00cc01e815f1ee106fe060818d07a61ccc8e299ad1c5253dc32c989f037e06ac7f4901d1e3a078cbcf41bf8e6666b48e294f71fd238a4c4f8f1d0e6666b432c818d0c82160c098cfad1d1e1e443dc935f203904b61f68b5a8183008c2c183d907a60f5c39a8733025a3d1c8e28e2902ae41c4ab0802b004e043c08b811901823e4409887a7313e06fc74a8eff13723f2a098c0611e8e19843358fff0c5e18b49a8948f26fa1034a0c80e302023bfc7f98fdf1d2a0c4c10080351136141c7fd40c1825a47141ec8f4702ae045c013802b2ac241c4192822100460f4c1eb87350e6604c49a881bf0cc21824317862d2832523c206810101821a64a3081c325d650e4360871924365c7485741c3a38a3d1c0ab8117005650e438c82b321923af485f90d520ba4a8c84940c187ae0f640118221025a4714838813126a21ccc39a83251e8e055c08b81bf0cc218b4317937d07a610340159561004e523c0809419023638a42a986410182070c10e995b0f51070ea2b86ce8183038c2c180c131c61b3a060c0c11e5e3ccc3718f148183070c0608eaf043e21dc3bb883f0a5a12c4363911a843f439c18990a2843b428488786db2215070e10f821d0a0a070a10fc1fd03f63ed20e1cfbb1db644540fd8511038508760e18edb1d621b8c77041c3811a017c01a925f0f3e1e447dd90e7214605cc1f387dc837f453cced41318e6a1ccc714866b313e510a096c3250442008c1ec83d30e6a1ccc0ad9a0f0c5e18b40ed875500d204b47a48f81011a0194098866b0cbe3d5450c82f906020bfcc4f81f31f0a3d847ac8f651efa1434221830f04ba011c07981bf0fb104c603283d303b63d2403483d70e6a4d4432c929522f24df42068f8701c6041c7428f031dce141c7b2803503fa0c4c44d412d87a6076c1ec815b07ae0f843e981c71ff604b410d935126fa26cc2068f02825b01941e983d907c21f4c0e388b303b6056c1eb87350e6619ac32f8a1905f20c0417f80ff01c20c347e58ffd1fbe3f747e880f300860974098821d025a070a098c06502622a84553821f0266070a098c065028204c456d821f03851f4ea1a8b0702822aaa3aac3d30046683c31781db07b2056c11083d70e6a1ccc3aa930b081a4efc12683350cd6197c50c86bc8eab0f4c0119a0f0c5e076c31683d902b60c9411083d70e6a1ccc3aa866b04364a54071810101f6041c78187d313670f841f189b3026e3bba4d9cc931542470464743e187c223ce1d98a9e8fa73d2479e8f651f0e3a1477381fd00c20c4c01a889b0a0e3e023aac3d30046076c1ec815b229e197c0498a1905f20c0417f989f01fe23cc070875506661af23aac7d30eaa3f2c7c88ff31fba48a47eb4755811a07840898f95204a40b480290272016018421f80430ea91f4e7aa8f491ef23d647b087d31ec9))) (q (ReplayFast.packedGroup 6 0x33424e2c41925124a0a192ce450282334a060c3d707a60304c0e8325018205f438c99728fc32ecc2de8b9a8f3f0b54a68422f87c64fb420c880b10121eb489b91f9038b33448ff8b5481830304110803300460f641eb87350e660bd44f3822f0f3e071430487e115062ecc2e08bd08fc31f8458f8b0f1a062aca3f0c2250fc2170473689b319bd1f8666089c51c891e7e1ec83e1ab5a643c5d98137198108be1ec822101820bd44f3822f2fce0f8430483e323f2229c40892930dbe43da3a0c1c70fa50f861eb87350e660712117c0c104420f641eb802300660bd44f387350e660f8430481c58cca08bc0c081c487c30f8c3a083e10fc217043cf8b4c87c333445aa8ab1044a0f823a0c3e323ce1f943f3913710161d0436a929293cf1c647a391c502ae045ca1c47e194d62c1c555479f87c608941f08cd1139e47e21f0c3e3038e47fc3d5913724ca48b217ac73325d5030639992eb01810b6e0ad8f4702ad0306a2380c0845300b400f815e81831cd439980c10c5e060433281c5ac2a62ca060c9e70e320f641e983d72ed203047a391c52ac2055cbd381172ff90306399873507ae279c019822f07a6008c0ed822107b2056c67083e11e8602340608e7d00be07143358f6f252a03c498580fb020e3d9c7738f6303fa0c4c01a879f1eda08a417a8f5f05b649643bd85071ed508a67b183050d6e1b6c7bb41c580be02341e983d919c20f840ad86591e9e08a411281e315922b4c5668ee70b7a071450c82f90602627c7b68f5f1eae3da421f825d008e4fea060c3d902b60f4c01181db07c23d0c1eb87330e6a08bcbb4862d14e219ac08280e10182012477381e31e9d030601987350e6619ac08287a700da0f640ad822107a648dc0438535055a0cfcaa180c1059609d417a8adf15864ba43e68e9d1d423da47af87e11eed33865378b710b822de256fc15b15be3f1480790133216072c7804adf82b61054c8493dd07662d12561c15b202e3d9c77483b3033a29aa538c73502024a524f3c71907a60f5cc0e817d32e60c922e8c0170042019cb3a4325935a480c198840c84430f5c1e98221064a2794399873507b2008c97591c502563d1c47783730fca1fb4932889513ce29c42e88b8a94e30dcc3f688950fd61ec43f291b925062e346e791ff038e086c33286090bba1b9c8fb49e79aaa4a0c8b049e5869e0d441a994a119c117466e68ddb038e2694b8e83a9af3250ec0ab4375ab4a47da192c3d907ae0884cad8c8c844355041e983d706ea35240118db71702071c1ec8c8f00660c9439a87330cca19846de83a91b32172456d981d03b6167c0be87cb04423f847a1978933850ea629a8da686eb0c9439a87330cca0f5c1d4954107ae0f4c1ec802300660c941ba87350e66199410d85d113ca279c8b08c992b2a47fc3d791af305d279e2de8d45191626ce0e381411e751746192859f02f21742354c6cd0d711746a23940d30610dd639995411b9a16f46ce958d1b550c96019802307b20f4c1eb87330c120c941ba8adf1b6e17042df8dcd2e1e36721bac73306ea35246478b8115b6071c09b95411b7a17242e88d99043651c46d343758e660dd45388b8d0b7e57a4b878b7c86eb1ccc1ba86a9158617042df916111675c3c6a246a98a96071c2ee885d10be46bc45286a9216a1704c178aa08d5360bc55085bf19161aa4a938c9686eb152cad68d551936071c4f3432580660f5c399832525d60dd46df8ddb0b7a369429a8db286eb0f5c019873325d60c9401183751b9a36dc2de8d9d0a6a36aa1bac37502fa1c6445985470b3922ce4d983d90e664bac30483d7116636f46478b81038e1774430885f0ffe22949c7951513730b54caa48b393661ccc1ba92eb07ae0f4c31788b302fa1c644dc832493cb2e2c2de8b7c937318bc304803307ae26e470985bd171627940e385dd10be36c445297392926549c3668dd69c270f5c4df8b7d1b46071c2ee885f1b2e2294b9c9893292526e6011862d0c5e14d44dc944722820b7c35f49b38e664bac1eb83d300660c948b08d490b7a351429a8d4686eb008c1e9860907b20f5c4d9954106e9340e0e3854b13cf5c1c8f349e1838e152c709437587a60f641eb89e106ea04b45c590f711df1a64ab8437591de33f41ba8cf891df0fb44778dbd160e36da477c70707da0dd4649873f028223ba4f0c3d907a60f5c8b08b6b19c231dc6a489e70df60d440a087e523ee44dc0df91de843b08743dc43758a96071c2ee885d10c246bc3d987ff2fae4e3c4d2835302824e9418c92b506e926ce6828b8d1aaa326c6e78dbf3386152c0e385dd2afa2172192c60900460f641e983d70e6a1ccc335821b13c21ccc1eb83d3064a102401987350cd6086c01183d9136655046814e13a9526222681d161171632646e68dbd1a06071cce6939924ed26ce30483d907a60f5c4d9928321ee222c10f97890fce279c1f695e118cd279e670963b18ed26ce1eb83d307b2008c30489e7035e26cc5b58c771a92050436e8f6e93cf0f5c1e983d90df618240118e1313673a144d989e69d0b04b436e90ac93675e241f689b318cd384e1ec83d307ae2dac6708c771a920d442de814123ee351434c84ca93cf279c6498b07838e664a4f3d1f911421fe44d289b3038e36da4f0cb8d1aaa326c6e799c3138b071c2e849b38282479caed87e5226e) (q (ReplayFast.packedGroup 6 0xf641e98735088a4e841c38db91b6e2e0420d833c888b1cd41eb83d90e3a00cc38093a12da6323c222888b0e421a6c2edd9491b7511163f3837104ea56246d3441baf12183c583429b8e6a5422110c6390d7106ce1ac87010b060f7c0d99131281646d444588892b3e1fe43f7878f044244aa0d9c3df06b21c0409580330b060f6439a93a1088a1fe4895988905360d6438083df088a1fe4c44912b0e3a06740f08c1d03660e343ae87f3112a203420d41b384361f9c09581632b3e06cc3c78753010a5554b1f85d78086097413c444587be1c04405888b0837105c192c6df0e410a6e20c9449101a064c74787f30f1e08861c59259062e097c16c41c987be0d64898940b236a222c44a818f03f20444acf87f910221e448959889082e1ee4047830f03c24bfc0798ef10c1a08da0dfccbb0c1e32e2060c6bf0c3e1aea019c02307b20f4c1eb803304420304aa081bf088a1e4c20d829b07be1cd439981c90436199430485da83931c041ef81c92e7d0a6e2c187330e6a04ac8e2841b0bae0f7c1ac829b0fc20c94335821b312a14443f446e584ea19d2192c535174d0a6e2c1812b238a175c38083df19c20c943f8880b1116071cb6b84170e42499c14d83370d3209d416545d787be1cd439987dd0bae2d5c6698cc1038e2784c4486090ff2199440595ec8baf1a641ef864111da1fe4895988905aa175c5a685bd169219cc35f86bb08c211ac30fc52109cd175e1ac870123b6071c0f094352e7e3aa481c9448883704ac8e283df0e661cd420485832fce60740ed85d719be33445aa8967197e1c1c09f81c713c215ac93b86090c3e18747f887ff0ff21984332989f114e202c10d8efb2f0a106c07483151135175e2eb8e5102822f422ebd7e7031a0f7c1ac870710da5f0cc5f8ea91016202453887f9226e2f0c89585d705aa1b92436c3df06b2190410d86650c125514a718fc7114203cc0fa959f0ff21e44c4487b914e208da3c9c1bf044211141ef83590e661cd41e9803301825504011858307b21e4c43683730fca1f9c89b87ef24ca202c89598892a7e672c38393ed2f0a55149dc92930a2e0c6c0cb97bc90db337c6688b55038e49dc3fe87ff0f62229c0e297f72a891e4e0df8221088a008c3998735006655042c183d90d7a1f744368793043608bca24860902c6167a3c9c70107be0d642c186650c12543c1178fc7032e1a6c3c948ed8e6a1ccc40588a108325fdca87486d87be2d5c66981c731121fe440595b88fbb1c041ef98950e42086c44588890cca1fe489b86093112543c5ab81c719a51e4e1ac88a111461fe43f9838b0f260e3235ec70107be0d6492a837323ee1f943f387ef24ca202cb6b8419032e1a6c3c94445837e0f4c39987350182550411083d9088a23b438086bd0fba32241a891f731ba1a846b047dda38a154cb6a860907ce47e487b88a10fce1a84c6e91cd18f11af611081bf0e661cd41e983d92a820f5c060844511da008c3ee886d0d7a182433287cb0b3d1af61e983d9004608843998735037e550422288ed11e21c046c48c890d7a35ea478c3d90e661cd41e982212a820f5c06081bf088a23b401187dd0bb743dc36885da91db365464395b7239a086c3f28665226e5d0a436c3d701820f4c20484451ecd1f7638083e72fb663ac6c486bd86a2152c8e691f70fd61a6442395cd0ae1176ec1f9580888b0f4c1109541037e0f6409591c50eaa0f9c38385db088a1cf420588a710221b7cba0444587ce111430494e30db243da2edcc870fba2de2222c7350e66199410d81c98da262520dfd54101820884019802307b20f4c0e481bf025647143af41bf84420f6406083d3004600ccaa081c918ca33c4399873519e61bec0df8665043621b42228f731389111601183d301820f6401982212a82072467587330e6a33cc6328cf1037e111430f861d0cca086c2ed841f10161af440645db87a633c467985db112a1b7c94145db87a633cc1ec8c6516b21ecc3f681ef06ee0f4c4ba803f07d266aa222c86d2a2a199410d84451016222c20f86d92505111636087e710b60dcc37685da837f08841ec80c107a6008c0199541039231946788ceb19e61824222886d2a2a06fc44587e723da23b20dfc3d319e606fc94148ed8d82182442d85db93d6176a436c8a111461af63f3888d06ee4a0c288c27525a9111687b91f9114e2044adc41c98e661cd428883e30d7a182422281c913e62d9c69a81c7136a49220e4c3e3088a190409591c5039111166378b43160e31ca0e4c1c90282340c69481e1252107261a983e316c623c44768b6716c21beca8785c10a9604d40a188a11146229c43687e70ff2216c40883710bb65f0c949844503911af61f187330e6a199410d86bd025647145b48d0316ce271437d86d12e7d340e0a08d25038e62fa5b4c12b238a1ccc6398c6d0b7a31a4ac68c6a8d7b0f8c9f68c6f168631cc0e391ff0df61eac89b91b924ca1cf41d893df0d821bb416a85e1099a1af2288cd3716d231d428881c723ce1f943f591b924ca1ec49c781e905aa086c33286090bbe133435f4511825647142884ce186b21f9c3fc8373311204ac0e391c50649292e76a878e936b1ff43ff885f114e58242ee490f936a265c514890f14960f7c4f04adf804a25fc75489fc958737d45cd8cab1366381a541c093060929c60e38e430282) (ReplayFast.packedGroup 6 0xa6c019802307b20cf40d9871d07a60f5c3379555024e04cc1288883027e1d047e58227045a2a8209fc3d907ae2d1c535993b16ad04ce337813f043604ca09fc79307a6008c09380330e3a0f6414d833d2aaa0f5c0d9812b027e3fa4a1e81c705f2324c0a2907d075a52c2093c1dd024e1d520a2cca30d3e6524667413f867a0f64019871d0536555401181b307ae2d1c5a888ed169d04ce1e980230f261fc40be818d067a0f6433780330e3a0a6caaa81330b0604fc0a28b4d16922d3c3508725051a11120a2c7cd03c20be41808f8d1fb23f34088816f0086097413b413f8f2605f409581b107a6008c3f8818d07b20a6c19e81b30266160c7c98fc5022205bc3c7922b0ea605141ee88f1038e1f3465c8301027e09f480148f1867a0f64019871d053655541eb8b4716921a84a5841459f2604447e2812b202e0e7c1d682b7201e400c17c8043321605123f8d9fb03b608444d6466f85360cf401183d90fe223c433787d3169d23c61ec8033067a0a6c3f8888303660f5c6478aa732763302337c3d900660cf414d87f11106008c0d9871d07ae554c4788aa114d619bc99748f1867a0f6438e803305361fc4441955303660f5c09c8b4711db19bc5ab48839976512c55647f1af4a1e4a3eecccd0b7232e20dfccc107c606fc5834793867a04cc1ec8b43053631b40118c6f07ae00cc6338c71045a06cc0e385b90a9650cc63a475583b6084cbc0433d82561cd49d0803307ae0cf4099812b0e3a66643c98cf915b61d54c1096d28f3f0ed4436879f0bbd1d561eb833d02661e4c67c87190366008c6db8b81038e666456d89c9138e0f4c3ee85470dce1fc43aa86f7088e5e9cac2962713211fc635f89dd0cea0b5434c938f236e1c7a3eec3d7067a1e4c0d980231b6e2e040e380331b721f7444587f090db13343f9c2d50d7d1fc638e83d907ae484a3eec85b0bba1e7e3078dbe8eab19dc33982750d321d523c9c3d700460cf40a08b8500660f64c88879304ea19d434c8725088b1114445479387ae0cf40a0803307b264440d999a917191d564a98724867b272c19e461f8d4a19d223fd58917390ece35297ef2f4651e219ec1b306a6008c19e83b30c3e050409a847f07c63e64d0191eb0c2a581c33782230466222c44a808d039a240c3fc881124860ebc99b929288ff2e6c5e2847f0d3e65245e7461f87660cf439a812b274206cc011861f17562ecc337c60f3405187e1d9833d00461cd409593a1036608b47cc8e45067a06cc1d9822d1f32008c39a812b27420f640e3861f0d422b0a30fc22d06a61c94add888b112a09d43d687f910224e1c1da841f01361e7a1d9c73502564e840d9803300460ecc30f8e3f038e2eb230fc0330e6a04ac9d098a7067a008c0d9835302822efc220847f88fe1c92220c69f32922f1a1d9c033067a06ccb0383b302822f2a1d9c1b300661cd409593a1067a581c725433d8e6a04ac19e93a1036604cc38e803300465b440be8441314e16f471f8bad038e187ca3683b28c3f1cd409593a1006606cc38e83e32db9110638e80330e6a04ac9d08023036616e42e18b911bda08b40e398bf2db90ece4de8418867b04ac38e80330e6a0cf49d08cee867b110409e833d04620ecc30f86fd253e08c437e899b0e45187e095861f2a2e65245d1461fb2922eba220c3b303660d4c095802307b229ec539844114ee187cca48a7e8c3f1a7c900847fab76222c13a844590865bf433b4441aa2e29d21d9c12b03660cf40a08137076608b41eb803307b21104ca4812b197a545c57f44419f3204ac900889510222c0ca8b8af687672baca8b8ae8867b06cc0198023067a2c6c53e81c72c0e2c9219ec0332af604ac39a8137175a154c2bf8473174106ce0958735274206ca132cb6d026e2b120d9c2650e6a0f5c1e983d90366008c019833d19062d146408c7d045a152c1d9844f0ada210c438841ba7b232221d9c3d907a60cf4099875f07b20f4c4a1893f18f65e6433b9585050a4edc4ee433d867a0f4c011814116ea152c1d983d902661d7c132812b30422db43508725051a222c42195bf0ad90cf61e983b30e6a0f5c1ec81b302661d7c132812b07a62dc40198d75045a6084ca48d591aee14a423f94a284cb1cd41e983d9006604cc09593a10ebe546420d8c7d30420eca099c03307b20f4c099833d04ca106e2dc8b770282320a132c33d0ace1cd41eb83d307b204cc0d98033083605041328c828837008c1e9803307b22ddc5ba8b4508363d2a1c7c2750ced0cf639a83d3026604ac19e93a116e10cf639a83d707a60f6409981b30e0204ac0198023274235d46b9822d067a1c8409983d907a60e3c3078754871f1cd41eb83d307b204cc0d986dd0c9e21e440886df083d0cf6099803307a60f5c1ec8735036635d411688951022521c3aa4265845a57ec3aa41b382562dac63b814127423522099c7010066008c1ec83d706b206cc19e991104ca1234391888b1112210c3f78445071e04cc0a0813f1926251c646854b1ff2573c44184410cde325a132c3d707b200cc0d9833d3222008c1ac87010e46222c44488930ff2210c3f7886b071e11140998141027e325464989471916071c2a58ff9234e14a4c4483b51106110430686110ca20fac132822b247111161ec83d7170a2d1c7fc841bab8249fa19ec03300460f5c0d983590256)))) (q (q (ReplayFast.packedGroup 6 0x8c6688cd70c1e337a1f5c21303b50ecebbe8dda87631fec3fe88450f62217c47599cd0c8a47821d6ccf12cb636521d4d3ed1cd90cf68d898e4860347348e78f8e808f152c47591e1270215c42db860d008e3d4a17cd2492ad639ca0d9d8bf1ca105be9d08e48827f0be41808677274e1afa099d8351115049e099816f06a6049c01191e70fca46e493281b3027e47dc37395a5064b071c9c7886d0bc104fe350813e84ef16f439241b38266049c0b7813f006606cc22095db179506ce099812702de479c3f68895027e170c3508724827f04cc0b781270046160c39a81b304ee0cf4192813f31ba479c3f3880b16ba0ea48ee943b14e50ea61f18b9a827f479c3f3880b0fd61ec416b98e5027e381a192c133024e05bc13b91e70fd61ec40d980230752639419243a9824e04cc0d9962d17220a3423f433da3ce1fb444a86bd22610c96b1691e70fce202c5d582d71c8909de01183d7036604cc0b781270e6a09dc2a998dd29ea365a13bd62d23ce1f9493291b906a636dc5c081c70f3d06ce099816f06a6049c019802307ae1cd40d98d9f1b922e1c4e998dd038e36e42a5827719fe479c4d987e50fd646e493287b1108e4e042ee83b103da15c4287820507d6039c9b8427787ae00cc0b789d9131e04cc09383b31ba21bf41a9869b23ed06ce019898f026605bc1a981270046160c0d98277038e380452095a523ee519435e8d3307661a6c73142778266049c0b791e70fd6211c01980230e6a2e545df98dd175a152c2b8844f2ae906ce099812702de479c3f292650066492413b81b3179509de099812702de479c3f2926506a60ec41ee8f8f0066263c01187351c022904ad28d3331ba47dca328e3f0d321704bf78b1b2df626b20d9c133024e05bc8f387e524ca49243f587b1006607b404d8e0b0266049c0b791e70fca49941a99249237200cc39a98dd2f1e1cd4235867309fe1a6426696a323ed05be0d983d3006605bcc618d68836704cc1e9803302de049c6ba95c52a321acc5078d6882df09dc1e9816f024e04cc01981b30b725464cf18d6283670f4cae28b71045a06ca13bc16f07a604cc09383d72c5a35220b7c3d3024e04cc1eb816f04ee65246a886fd13ca519214dc227034e068c0f481ef0ca203c401c908b02e509de2e18d452656351a0b7c02307a600cc099812702de09dc2e18b6d26562dba13bcb7504ee2404537829b11161f9c1b9835128762d6214dd1eb16f509de13b94650df62dea13bc6e90e46224c43593d916f505be0998127045a05bc0d9c1b3083e4a7c40581bf8dd253720d9c6df045a266c392416f8e6a4e841e983d90b8e170c0d985530af20164099812702de474c40587e7239a63741d48ce283672b149958ac682df0f4ca1d813f028b5acc6b0413f8e6a6372099c1270066008c1ec83d307ae04cc0a2813f190631dc640816f18fa06cc2e18c79265631ea0d9c22d037e1064a05880f18ca21ac0d98f4c837f50ec63283e7191106ce304968082df08b42dc93bb083504fe019802307b21c74093813f199a05bc65d81b3108223acaaa99e3195d06ce39a83d307b2008c019812707ae04cc0a2813f192a05bc0d98ccd1976152c0e391b924ca4e042ee8f8f099a182463881bf11161eb40f6809b09fe32ba0dfc1bf1322157c13b41bf8e3a55540df427792c2263cc1841b3999a32ec2a581c7031a1c742278571108221248dc87b3270217740f684cd0c12026c65784fd036608bc0ee8f492aaa16f4c8084bd1cf508be2af81790b3106feb5c8724836763ec2af81170b3105be099803300460f6409f8ccd038e0f5c64a81450e6a154c9d0815102de06cc405888b082e0ea46388701064906ce3fc885b31120ec463886ed28aa26420b7c3df287631c209fc1450266008c1ec83d70e3a049c09f8c93045a05bc0d98609045e334a0d9cf4d18de0f7cc4a940b0d32170c2528ca282df04cc01183d907ae04fc649822d00661f747cc8cd2827f0514099803300460f641eb8127038e04fc116816f0366323c2dc88eb237647820d9c3d707b2049c0198133028a008c09f816f045a06cca1d8c6707da326a0d9c3d707b204cc5838c9a82df08b40df413fa3fe1ebc3d987b1108a21e4407813f02de323c0d981bf8c1e326a0d9c64d0b865cc20b7c2d70832107c1ef81b30c1205ba0d9c1bf1e9a31d20b7c6e10c9d0516099803300460f641eb812707a6051454f8aab155a2a840e3956b0f62203c16b8ab2828b0f641eb803300460f4c0a28c8318ee320448085c702de21cc20d416f87a600cc1ec81451906171c1eb8c771202008c6408127111a1e6c4228723034623fc37e816318fa51846424145826600cc01183d907ae049c0a28c95199a08948ff87b1101e5f0c66c41458266008c1ec83d7024e0514649993b19a5051611385c723fe1ebc3d9888d10f24ecc392413f8b7223aa099c03307b21cd45a881330b8616e45a498dd169904ce01183d9169e00cc5a883d3168a0f5c5a3858302662d0c1ef83592262502c8da888b1126225411882330ff221ac408912b3112105c187950d0c1a149c325413382660f641e98b4507ae2d1c7cc8b5682670f640198b5107ae2d1c10d823114d605f4099946f169104ce1ec803316a20f5c5a3823114d604cca1d8b4c82670f640118b4f024e23ac4238893240265245a941278f26) (q (ReplayFast.packedGroup 6 0x1ac7f196170d3267ba5a9c6f512020bac1e54b4d8aaa44ca5a3c6f7078639fa5a2c6ff0e02262a58dc1c72d7d2bfe0a98a2f288e054ccb091c90dea15f402d836115fe4dfa583c6b90d7e0cbc73f4aff86be4722252c6af09492bdeb5295a684cf099c33a4ac3ae5e312c2d38c4094eb2efc5db861b179529c636b86e3214d29be85291130db6446a401c80326d5292e04a957e8397078c0e546e7ad7a1b9c66649f3aaca434a4f2d0350c92445a4f0d0210dc6404a4efd75b1b8a16946de49d9b1f20034a9645e9811a495a225c5e90a3e112a206c1c72e41033e067939d0819271e28a8488937b1c642ce86f512cd26d63c789af8f7e115a4cdc6ff1a610286282852d251e02824c8c0eb01ea3c1a4bad12f0afd259ea5d94de92c3444479c4953811a5ed24a1c9430b1a161c86e4943a1be1624877493f8ad6661a486c6c3236511662b5804508b12426016954692071bdc480c5630ac200c247fc589215123c63578a0e91db19ac106866091671aa4ab148838aea45d2439cf7f31f619da3eec4f726f11f36ca68521272d091e03f810d848e04323e3c4811d410ea653097fb07511ebe17186ba8f3f0f649ed41918322547a3cdc0972a791e4e046925a8eab161c747474184220efcc78472981ca004a385cd0f1a721204696421f819203742a1412d843e04b45bd46e799b2186c66246bd8c1e182c6ff466fa26244e4af242f9af560be4308c5bd0b72309a2cdc59b205e190c819460d80ce012cbcd459b8c8a40ca2afc1d30c66290a27ec55b0b35133e19698ba896b445436c90a288ff39442dd8e72888b1024b568a2288831dc405043f7881242b21d9c5891d350eb68c28e8e875300dc076819b00e10e360c990c8867b042c2a143198b065ac470485af15e50c0686a9043219242fc3e3905c85f366bc62042f5aa924b1c74d42a1a556507a14dd6b1162e37f42e28e5883df16142c38fb2838b13f498e84f882df008c5dd816f0e1265245e6416f80462eec0b78bb1038a2e640f78bc90a5255dc22788af17a107be1eb8b8b07a62de40f783e317a107beca4816f176207bc5e181c517320f5c5c5802317762f3414d829f889e55da14dc4810d3a169439a87331ff23cfc25a88490c12149437088112d12199a0f7c1c5174a05bc484890d2b0a1cd41e984db027e137cca5917305c60b7c01897390ac6074cc2f41c587b22d545d2846b07a62de40118bbb0e6a1ccc33b8275261227748d4927b227a13345e187e52e322f220d9c27524f505bec618ba4824f0b8cbff404780fe0b22019c55902ad008e1e987350b0600cc0939949038a0c6417a804717922de45e6835300462ec49d0812b23ce1f943f7926502de08c4540943b16ce1c2c1ef8f8f22560e34c208e8f053e0a84525416f82564fb45e8402380460bd409380471786152c0198bc902de211c5d2828d0cee113c23595730ad905be09382f5008e0c64ca48bcd07a62de4452976b17a1011e019812700460bd418c81c507a6011c6c68735036639240f7812b02dd07be73281c70602479c69d87eb0f6247fc112943b164506ce73281c7028260bc3f287eb24ca1ec417c404780460bd40938047036607064e58e0483670a340d985b7063208b40e285290ca221c433b8843089e2752023c04703660c64116812705ea0f4c0e381c1108621c40f78d5f0b6e57fa0f7c2f5024e0f4ccf18d6c83830bd409383d3008e071c0d9854b038a050447585710b6e113caba8d5e808f07140d981410ace0c64116812700460bd41e999cd0f5e1eac8d7884523720704a278b5f008e66f20e0d82f1b0d06ce18c822d024e008c17a83d30382390c6bc81c707a6049c17a83191af206cc0e241c18632049c01182f5038a1cd40e081ef045a0a6c0e38d3527420f7c0958eb285374e8409599ff0602350a0f7c1c10632049c01182f5038a1cd4a1d81ef163a542419e41ef845a04dc1d983a88383008c1e982f5024e361c18c81c50b061cd41d68ad308821bb41a8835506ae07042e298dd1abd070609b822d08fe0ddc0e0829b101d070609b822d08fe0ddc4d789b123ba107c189844510e221cc3d6879b03d207bc0d181c101d200fc0b9926907ee1e3cace84cf0e9d1116116844485371e743d8886b053511fe3f5886b088b4f646ca4441826e26bc11683732e361fac3f3879d0f6221ac40581e903de107c0e080e9062663746af85c52d02069c306806f11350eb639a93a102560f4c17a812706320714a1d83ac876704dc19e4319824e00cc1eb873306324bac6e943198632008c1eb8733024e4bac6e6431987ae049c18c82f51b7a630c6d8431980660f5c0e283d30e660c642db83b30e221ca445984410d6a2dfa220c1c7136660bc322972b0fc90ece2b381270066008c1ec83d722c22e2c0e383b323c25aac42e4319838a049c1ec83d706320bd48b081c717150c6639992eb0a96159c8b08b8b13be56541d888eb134a4e3c4208849063246e43d987ed0bba6734cde860d0c2208ac12e926c838b0bd40e2441b8882106cb898cba88832a8c55685b7154d106e2e285bb193d0716019802307b2049c1e983d70e6a106c6438b5519a2071c64c8cd7045a0714438864f0a4a14a46548cb3265632fc2a594a701364f020e2cc8716aa33440e38c9919ae08b43d6885b038a478409593a1197d106e1ec8033024e) (ReplayFast.packedGroup 6 0x238c30488bd33da22c20e4ca4f00ba035c46e898f11aa669c449886b0b5a1bfc4e088b1045a0becb4040d78446203403580690466035c0e48ed1287628120e4c1c90466035c12b806700d220340dc8a2f043604ac4e0833b131656dc51d433b80d2019c99594390b3e1be497a835d0995095e4068a2f02a6252c4aa40d7846607240ae8a1b16ce035a119c23300ce01a440681b9043627040e4815d00d6095c4a78a2916d6261c1cf976907ba0f444e286990675095e1198069101a28bc035815312de2dac49d8ed108de2942119c1c90dfe019c034880d0372086c517812b00d60dbc2e88233073e101c20e8257302110760348fa71f5a16147d744078dfe160c06c80d500ce4bd431f84cb14660d7634c91f706a2260a12bc9c10436095c035805d00ce16242c38eb920ae430497a90bd01e23c8a12bc069276a23fc7d24233938201ac03383dd0b1507260ae8a4f144a072451b8a4f02ba28944068a6516d620044c941c980ce01a40dc8a2f149e054c4b4821b025627045b38a652b6e264a0aec05d101a293c4e0806900ce057446e81c9046628bc0dc812b0436095c2a58549148a28dc313859e84af1064033880b108615c422784c50a6a284a119ca4f02ba017446e822384ae27b20e4c06b00d20f741cf899307ce29920aec15d00ba27040358069039222e411183dd073e22f41f388e28447159c06a806b00d2019c0108017046623542d384a90446222c44a87f9108620440ac88b123b222fc0eb84171d4607847488f8f1fa621f47c64233a81a18244718b5721ee1a6c46d41c98392263c2b38a2f025608cc7fb80d7945e309c03380690372035c1ae859f080d0d764e0835d080f481c51d435d8c120f7410d86271d9e0d744878ea912ed035e10d805d101a2704035806900ce035c7d290a920a63ad4203869930ba132c78b92f5248a42c2203c9c5312a265a06bc0d701aa103a19dc06722a2132a119c06700d206e410d8567184e2704035839f16ce534cc1e83dd044661941508a308447169c9d541c982ba01740e48223043627b4034806b073e0f7476888b92f8223549c188e2844716e432080d5018e088c12a901c844701a403581c9073e0f742dc864102ba2704119822329a61be417d8a5684474eac4aa41c98b7219040e4822304662d1446c82fb80ba2704035806900ce095c7c99019200e3a5c19d929e846716e4034859f145e182409594628447072420385b90c82270402e80d5018e01ac03480671152095445e8f932032401c74b870122620e2452b88950a26080c40882fb0839072620385b91382057402e821b0466088c4f688b9117a1c04898888b1112210c89b87ef11ae04ac8ec88bf0392307246bc05d117a203424689c101ae0354033856f0dda238c20795452bca18541f391a31d6a0c7c3bc90a8880f16e40ae805d01ae035403480670952152444588430ade04ac46b821b036222e445e91d91f5a101c5bf48d78b7212a44458843233e113c449886b101a019cc2a865082bb01744068a4f138201a4033815d02562f3c0db88d691b32d1452b48d786de0b344c788dd11b20fd446b8609183a1bec4714c1d8e46222489b8c1d11c5235e0348b8d0b4222f42ad927f11ae09d4adf8f4a979f050c0a0812b179d307603580692b2655141ee8c1c979f1904246806b00d228bc46e8bcf11aa503430488e316ae236c34d90f707ba0f9c60ec39f11792f3e03480670dfe169c2548fad1d7a22544088bcf03ea03b4c2b8236979f01ac0348067253e106419b83dd246105761b7856700ba008400b8bcf183a309c46a815d0b4e3dc2613c0690ba13076527805d06de159c0348c1c979f293c02e836f0ace01a45e78c1d8ba223725e7d40d0c1201a41b785670ba201ac010801702ba238c7b58f5b16ae236c34186812b01200603580691da220025b5c9c101ae03541c383e7081e2daa4b1c9631f592f1e0c6806900ce008400b815d1d190176034806700ba3a2a5c6c06b00d23b449eb405d831a017256fc06900ce3a32406c80d179d27b603496ce901b0354063824d00d201ac56f839f07ba203410d89c1149e27e40128b6713de27b49d5480d84360094406897f171a28ba406c80d089e01ac0348ed114a2095a406c9c1149e27e4012806b00d22f1c1cf8ed107ba2f3c10d8c27183a50ec4f786ff101a263c9d499a6901b086c03580671dba04ac0a989490b171064405880d0fce22341bb858b0e4130766138a4f178e01a460e89f8984f01745e74c1daada30742e84bcf80d2019c5e74c1d80d201ac76880252f8227bc91789fc978f01a40338bc7179f06e474595aa978f0354063824d15bf00944bf821b00d2019c0db8b8d149e27e438089c10042005c0af8bc7253e27b4a06860915bd2f1e0358067066e2e7614882c8971b04ac52789f90e022704035806702a625241a891f72b421a64a944b8780d2019c0d894eb2b552dfe5b5806b30fe0e245bdc58920b92dae0348b6b1f4a162485749ed93da16f42d88a1a93db27bc2d389ec949f293c35894e496d701ac0348b68949f1ac44e080d701aa031c035806900ce103c8c8984d131e44045278b6b30a2095411899bb31ae0e247c94b6bb09a0354063806726c12da6c3f8fb296cf01acbb29768938357f403386b3099211ac4e04b5f88de5aa25acc5a7233d250e4a18fb496af))) (q (ReplayFast.packedGroup 6 0x32160aa8c8499c318142ab858b131611d42c04ccd8c7a084c2fb4cbd8b8216f45514cb78df6183c8d24c9b99362a9c2da8cb69937169c2e08aa896332c642d385b5161d325e08c81dc99130d8c1fc95c92c7132160a6803098fb162c63bc98b1db9319e125834b085d31961fc8f4098970f8c8f5889510224254613c6d9082d30761fc9636979f045c1d24bc782ee00c25ced7552f751b4636e86d12d312e36147995e970f23644b34b7f8aba59b25b5c24b33412d9e08c815896af09d4b2e4b538dbe1b44b49418f831e3f925a2c40b0daa1d6257bc3ed3036183c0e3920495bf152cb9391e694cb154c30096d523892976124842e94af189c27e4a4f8c0619aa525d5250c1e186c6fc4a458c02527251dc1e124ed28de1a298612b1d28ce3a39472946353cc313936709f928be68995911a1528a636586cd01c105160a28cf5028a5bac6a24145828a0f7cb598d1490b321642f04a258b1615ea50fcb9914e6171c5ca4a1b9e6a42aa509c33f068e0382502c0cb22b527f6104818893f3033406e824c93eb176417a49f18b6a377a4f7c09b0a4a3c424f6c103010d27062a2964892770d2c49d49bd81fa02ba00bc01716a525d600b89748f37005c3cd499f802e292a4cbc0171379240e00b89029203005c4804967802e259a4c9c01715ed263e00b91e88387005c0e1498b802e675a222c0170889261e00b98e68707005c1c14983802e65da4bfc017282d25de00b95ea92df005ccba4969802e49424afc0172509255600b9270929f005ca0d494b802e63324a4c0172f7118a600b8628928b005cad3493b802e4b3a499c01714b924a600b987c924b005cb664341802e0d02487c017224d23fe00b969091fb005ca5f48f9802e60c2473c0172f6d238e00b97de87fb005c1fe48dd802e5eb246dc0172e71236600b97a691af005cb5648d5802e5ada467c01725b1233600b948a918f005ca4c48bf802e4b1245ec017283122e600b9402916b005ca0e48b1802e4df243ec0172661200600b93328e57005c96b4299802e0a62394c0172291038600b80e08063005c018458b802e44ba2a2c14102722a8a254c8471d45118e9aa85f487eb17646fb431988f252cc2bf42cd8162521402986768537652c1e0985e84471a9c9cd40d9802e24049f3803081ab005c8a340c784a6548a035c319053501a664e8ddd02822e3a033d1e30ca1017623187f4804b045c0c24021af66061200bc05d00d6005c01299b2802f0354035954100d60174a9a80d500d6031c37880170042162c0ab8edd00d2019c74688cf11fa1c3cc31822329b216947c040d580d6009402e99b3059a031e03586b100d6520402e402580d6031c2a280252a82618a012c02500d64404304898f0a8a031c03489ef0e2216842ad89f10c1e27f2063c05d07ea01ac3a284a9018e036406a80690e52019c745887d049d1ca62c180d900d61ca44a2898e8e530174035874507ea21f425443f58952160c06c805d00d61d14010801707ea1cac37881571db912a6254854580d654d402e44a980d65d5c06c802504472f1c46340d980d6162c02e944122da01ac880898f00ce53f435786711a02613a035c05d01b20d1403588b500d2019c745806b0042005c111805d15be056406a80c7049e1804ba24223802e0084035815715be01ac06c805d068a22d20aec31f0e51035e21e845480d7162c0ae806b01b201741a282c301ae1514492815307e9035e06c806b058601741a2858b02ba035c34c898f0b72088c445884300ba12a40958545b2c20fd2254d3e51251088ea4b871f0dfe28ea0aec05d00d2019c254815d01b2017411183451249088e4c780d700d61a6403485b9044620044f6859f04361512400d8470df61c044cb422382ba309a035c06b01af036402e8345126501ae06c80d700ba01ac03480670042005c0dc8a2f0b1610940af82cd073e088c34a802512fe27d434d982281af01ac03380d6853b1d1c124843281b3200414e88b101b2031c359858b0a8522c6458829d00ba0364063806900ce008400b81570d6664e474688b49163019c0358b9c9153180cba2487d8c024e12400c06b00ce0b423adc6b309950a7614e806b00ce1acc168429d853a1d6c45489f9238a019c02e99c90c0222c443e805d00d601a403380252b5625244f7880112fe0e7c1fc82c913fa267c13a99a890031bfc40048b1ae8a0172454c29d0eb6180402e87470042005c33582491d1121f643e85c90b62235243ec8c70b6a27ba3adc29d0eb621f40ae94e9170d21f63ad805d278e0fd23adc9f9053a21f4012815d0256263c0358067118e0b4416485c70d3209d43ad897f2262222c3f395ef0522252243ec29d004a0fd406a80c700d2019c0a9824f1d16231a14ec29d00d6019c5ce895e901b1bd4d034801b2ba23e214ec06900ce06dc14e475b80d601a41cf8b8d07ba287c4fe429d80d601a40338e8d118e0b4416486711a0105760ae829c8ba344dccfb458b80ba01a403384a9849206e220ec5fd27c1101e08a82fa86bb141c242433b8ba6139a17dc5d30399095e14889da846743d4836868121c5088e033947e816f02dc03941c98b4e1d6a0aec15329fd035e14882ce80bb2034033805d01ae07240ae84c50a6a23320aec05d01ae20340ae88e7119d072602e815d01ae233c4e0898f0392154ca7f940d2f82) (q (ReplayFast.packedGroup 6 0xb3c1af82b286f70dec9e38291047e465c16486f50de60d7ccdb90f5085d0dee9e39447047e43dc02b837b050225dcb3650f78d4e0b4a87ac7cb0b39439638a99c096ff21d45bf8030a1c71ea4ab150d5aebe31142df8a98a18b504c35f50c1ac720fe485cd7d3073d08fe11f83d5214e0a448cb8385288e3cea345c68b05911bbe84586ee95fb14a457e50a7852219da711d0a71d4d01ae711806aa1471fd4c0b858aa1131da42174e5991ba4222711d6b11cb1386e71185291c3508fe11f83d505220e148cb86f3288e0d7c30690a3088e19da851d0a30522465c3799181216b1bd458350a387aa0a441c2823f232e012c3798f112b1e0e0c9b54f6d8c6a428a6b8d05d03323e723cac795209508fe11f83d5052226a66b8867684f7341c6f48d5704f626a2270c4e10cfe1a0486244e1a0ae19f4831427b9bd2378430d8dde847f3db4148938b288e465c46e835f216a0b2413d8245047e1384d0550b59eda0a448cb836106be46041a297d5215719dc47386be89c328a415786b909c203824a9c31112a51bbe85f86ef1d79429e82b849b20b54296ca186baa1471af486850a1865e0bb2846c0e501da3c027b9c0e724691256847908d092a3ab2525cf7308651da606580db049d09ee7b9842e80ef01dc3b4827a8d7b292ca9286bd1c154276076823a96d71d1c5b54e599cb217142d58b169cb32c8c2d98e58a117422c75d84971d71422e24f94ec94df11cc29d44b5896a29ba844cc8506fd412e82590b8a10b037c93150818432653c06f8410a0ef04242a0507186fa0dfc02b9164a0db4314831868121b1412e75e8495217d35c66b883849e071acc2378f02a0932364a50503b9aca182c6b45027a49268148f3438387b20e0c7a2829529aa0df40a79026a0730fb4a0f4975a1f211ccc62829712e90e0e14a96e7052a3d14ac283829e9b4d8c7a650358b6230c2818c291230140be1b0835f0cee119423b8030975f03c40394ba997522ebc2408b90a05b0a547a283d929aa0df4230847111b940a6c0b8ce188e653d4b628ce0a04f119446e50179dc6561a807c6d52e8129e653b85a714f1402e53e85c314e52be657c85b115d1401614286769833089c60c500388e627da7fec46711b90b2eca4828d060644a47fe86b305953efe21e8fbea00314a461a4ea59d4a33625a4d8ef092a3b024e0d129059115162a289c116913ffe359829133292d46b228b509ffb0c0c185912930c1296e24090c2921f037c487436b81ca296a0bac36b02e93fee2fd96029fef1c14cfc4ff381ca4d02312c5090c493fc607a9328847303d411c4fe581da4db2352c6a52c453b6e2ba8eda9bbb1d1c6ee48838892220a26dc5ff09b53f8e1c9991e9fbf155cb994fdd8e0a65427ecd9710d753f5e016949a9fa317fca4a400b80c2002a7e6c5153149252e049894a921f034c4874a5b8082296a7e5c1ff2a553f1e01b92b69f7f126ca814fbb8e0265727dcc1f9330510a60cf84289f6b03ccc8a4d9383f24d0a312c1f90c4918a6bf88d9287930f243144b278bfe5bb258acb15164d004e18f8012847307e411c401581220052356c6ad2c993ece30897aa9267511c4994925ad6a24927d3c6a730153e8e5ad822719fd2d46ab48b5098d70d646354f9fa176430c24790cc8c235ebc30885c318813a4674885b90b5a2ea26b8c059265916d62da85a70b822b2a2dacac90b6a35c27cdc0a52ab93e564b090d29f2710248784f918dee49cc2ba982c9f0b0f9c85940d18b7a172458740cf81a2033a4c6c98d1bfe169c6fa4f7d8e3a5ac476e8b04931b16c42de8e3c930f26344c38d22848300c407082411eb9035646e80d494e30a341a282d2896b29c425a40d591fe00ac06a4f7985fa4fba7b9d523042a06e27b6c28f029e65827b4c74725153d963a3824928e13d861ac83b49d4705047514f5f87ae0d145194f5d8376045c0dc4f599f4a066475a4f5580ae160274ac57b33ce262a5fece950b725cd21d4c5d907512fb65f68bfc9a5f1bf46974f4d82c20dfa6d9cdb307be35ba697c6ff0e0234ba532c62714c93d2e0a096569e931a6c6f84f4388f2119c0184f41838e0ed26edcddb27a5264e38a85531e8e38a423389929e7b1804cc54f3b88ce0d7c64241d193164e820bac1d102e93ce637d873c9e6317eccfe44a9b05e050425487ea9e47045cb654f19819a0d32788d77702b13c1e34d8e469a87119c6a14f0394a219e42ab8efb8ab23b8a778cef10d3219ccab8869b1df611ac61b4efb8d421a6c6144ef18d325932777c13d0b825482774c9010be13b8e149828300613b86235853509853b7e1ff839e9db70474b3d4ed58196037c2a04ed188ca2e1a759c395036d350e23c8d429d6350b48df85409d5f10b43334ea9848206c2462ce8b2f1a3cc476f8fbf118a4002752cc8307c63252750cf312002078c818440582f610141cf4e9d880205ec1cf4e99a41a15b234ac2b70d293a5672585ad1c793a46b0e8bac9d132e24112822d16413a1675e8f710336407273dc4650ce539ce30996809c27033406e8252962b2c5471c85b516152c562e085a7162938062fd87369bef52dc1cf4ddd8492517a6edc5550bfa67f408c85f69ac7156c31997809aab0324b8b4d518aaa1bda6a1c58b129134ee9ca88a09a63113c8cf4d03880610140704cf380460c22467c319119d) (ReplayFast.packedGroup 6 0x489c1cf821726ce25ea67bc68320b92e361c18030819f2e341ad823f31365ca406782ab12cd2b9e8a291ad2faa2b9c1cf4ce9abee5fcc2f94ce58d76025cbdf8030992f04141644047808e03821d2c3a515cf546c164423184622b9a593c55509be2c9c9e94b698a46558a59dc5291ea52c8611281e895cf089459d437d86fa63cc6a749a99ba626a41188bc8956f146435c4a2f8b8630d250fc59f160926a65728dd31715261e13990aa8d1752d426f95628a03584c205444d80b2014489e43d9849a198a1e8c10b051d0de61e2840f078a08441e541c9a2b607bc0e497c686bf042c9a796f706990aa68348a8084af013c043407784ae01da147c323069901de148975700ed09b6bd4952280ef01dc85340c788f23ff203bc0c707b20f4403b83810dea1bcc1af83610d1501dec708077018e0f641e887350e6608fc13686b90d7e558c144933d228a147429182c92312199a136c059018e0de422698e100ee0f641e887350e6608fc223847b09d209b48c4866a84db0a3c15486bb04da0b9c16491570cd50aa635b9943055209ca147da0b051e0b3a226d8e100ee031c1ec83d10e6608fca23847308f2119c46e83810aea113464286f70f3e1c6c7fd90e2889b1cd439981532312113219ec0db26a24482058c0b107da0f9c6a340b199ca0f8c67b40778522031c39a80b128a601dc817838082b3384cade4077935201dcac3812b018e1cd40589453047e0f4420483d902b205240a78987143e1d5ca8d807f231214042278383006259c4bab92d5058e55947bd833d222d287e06380b12b0e08fc1e883d900ee26a40ac8149130e0b2479d8323031645640dc415984a2061c6f7998f1fa20564745804b010e032c1674159881243ba03bc0c70e664bac4d49587018e04ac39a80b128a608fc1e8840907b219d433b8699089e11dc2328f7b02b206340a4803104b2261c50f82f9047e0dbc82280771d8e546c8c482c7222d01de01c8076943f031c39a80b128a626a41e883d92b0e19dc23b8465047e04ac33a8699089e3dec0ac81490062261c20482f9067b0964822833d0eae0b1c792877521350cf6873879f067a0b224c3d129130d0566204825119de663c0ac82cf3416045c1918fa3156d26a687c80b0930f1aec19990a48a031cd4a85850081635d5c05847c7825a05140f787c717d9227e9b39325042e17ca058c0b107020d841af86f30dea031c1e883d90d1719d4353867734164504167804f051f0c8c16440b1818e0de405886750d4e19dc38d8f908163031c1e883d92b0e02c433b805908f65ba4223828e8163561c345853b047e031c1e8840907b21cd40a98155029a19dca2392d508ce3214058911f215902c633b86750162094429d84091352021c16382bf01920a240b0889f143e261c57e85c321b6419c87686831641287e2e485c71b3e2fbc50f99671ab926a6128853b08121e7c8719a0d0c124cfc7ac8ae7130e2bf486d849f1d89261eb8a8af08f3f037c06690a5069a09b4164468b818e0f641e891488b2f24042f9444db1de19aa1fac7432a710f7e06f960a870b19fc33e9064870765ac4bb437d9b1e37541ef8d3c851f558c06f82ce8513032c06686ce84f70b1468041efb1d233ec1f68ce91a950356272844c818f40c44d4828f047e0df479682890f3e1bd4379916b025655c4ca4902d1e8a5354bab83830d323d3406a844f088e44a435c9563070a147406680dd0a46325ccbc859706164c9416380c7047e3dec204827b2a46086c3458987145e3f848588fa903de0fd2517ca2f1a29261e6f98d99312a3422345c23f08121a2c0f789870b7a387a13dc23f1ef6102413d823f0d16261c2b98841108e44dc44997472261261e4c38fe116d23ea42ec8e41090238d24c3c9871a4a186c6954385870a1ae27bdd7c722b605148b096c71ef61c7a765cecb21d6126c8704ec983de42c2345cec921be126c87442d38d160b4a7a6d8c7060527069b589c0870b558c06e85231e9a17e21bec9a9051e0a441c2837d02921bd4379835f22814586be385bd22b763acbc483e307ce339a147c28f284d22be29488aea29308fc5f551478d7e428435c511fa23e379a8a0c67711ce2c1a812c5fb2c493d667ac90ae9ba7089c1128dd29f47258cbc98fa3204944e6606812ca26365b46d84ae7913a2b9a897d4470b152b9e573986928162b02834cb23045a2b9244fd793208a3c94834909b289a227a893c603280d439e8738ec709364372890c63f0ccd26a6a2389a89e33037c78c511792c65e4c67a5115a152126485649a9852226a255bd79312c62ada888c02d0bfa1394cfe50efacb243ba79dc0db01920d32571ce8915c526a679d89a8a1df18d4bc690ee9e770df41c28f3b0ced3cc62728f30a21f080c7f5508986864222862c635218937de6fb842ea217130c16284c4a203511c4b350ff8572434a87dc6b52a0143de2e08b248107020c16850f5ad9217ca862c3d521a1395635490c488ff11fc594472989c64da20cacec1204206547d843d59caa65bccec860b1cc10b3e17690a4847f0b3c11f83d5288e486414893c70e521bcc1af860d21ea012c78884670ced43d60d5859c92ef137435f437ba88e2dfa167d47d31c20dec1a182cf06f60d141a19447047e0f541619181070a465c39486f306c20d7c73f9753029e42aa167c291232e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13440e48409215d13461e982e51fb10b2e0ad8e8484f309e42688876854f62dc99c428f8626105415341dd8e523a841658023051e19dc7bc867500ee1c74ac389db2dd204c48ce8d89341607742af830b058e10246e7903f0a7507767bc840921c60774066937906160b1c7b38f171fc23ad40f2819f262d1ca675095830cee119ca2382cb00463d34171803108de0a3c7bc86750e3a561c89487c70e52438a3e3c5fd1eb11ca60118409019a4de418582c70f8e14ec84581451b9d0b2e165899b051e19dc7508f7925aa276c476975b168a263232fc2e30f5e1afc36584e6859719dc233846f1d42560c147944700ee1c74ac3871b0596197c87142cb81be4294171858b22fa1bdcbbb81211efa3b7477f428f80ee3a844e5867705965ba45d4828f0ab63de48ce836d0dee1c5401184090cea157c18582c7207e14ec7bd455f80aa02ac1448ce485973a845d48023051e19dca23958308ce17f47a6872905c60744018855f059537568ce96e908f624047984ba98cee3a847bc871d00ee272c6ea96e9233a0db40988409089e4b54ac3871b0e4a4d3437b81c9111601542a388430ada42a47b38f171752079ca588da69f3f07bc0a2848117d93dee85790bf1d7a432424d81449bab0a3c33b8ea10e3a01dcac3871b0cbf354432f977727a5197e2fe85551ef20db4cfe82e30f5e138c144915334210a3e33b8ea11ef201dc4e5828f233a0774098958721c603349bc8409215e50f4096428f9d4219dc14780230f82560ca23846700621c747bc84090cea561c87180cd01ba4de40ed830b058e633c4fc87c70e921cdc2bb865f025a42ba3e3d1c5022e65f2147c6771d423de438e8077139619d414796e9233a0db43538dd4851f19dc23380c1133601dc33b8ea11ef24b5438e86751396560c23382e30f8e0b5438f888b0ff2511c018958721c61c6c066977726f20a3a3e3d4470062162c38e8edd2d865dda147c99b21c6037470981db0f8e0a3a7bcd8c900aa65a23e1d04320ba43243e18ebc998b33142d88ca498d7262c9e942cb94260b2a147c28f075e4c54635428f9aae35a414791a69d4319d43538ea09eb361147d087489ea71c544a24f3bab020342796c1bb036e08240c54ec7985e3fe46194271a1c6231406f827121493a8633b807725aa3b1c79d8ea108d65b1c3908889226e222c3f38f2d0b7a3d165988bef2c762f6279dd0f91d434b54b638ea10e413bce81a8c1e9d8f19dc22792d51de63cec76385ff1e5d3ceeba38889226e222c4218f3b1ff2305c5fa8c550966316279dd747111244dc7964f2f89be544cab182890a3a0712796cbf31826310c2598c469e233c4437b4775a0863c743ba90929e5315cc8cf8b3702822f7a792cc41187a308488e8c429e2b1c94787c88b10863c3a788c5471e1f15b46174eff9c2606d2779d0f91d8f4b54ba38ea1911244dc61b8c3b182212cc5f84e778dee354489790e305d6037c8524e359666304461a9601183d38062dc90f69b9f3ad482990ad207a422c3e14d89a2c2051269bc8951022222c3fc8d371b125ec46e74dd58e3637526e9d21d0d7503460688df50b822bd267dc7471c0133de7fc83ed07ce15b46a68547278533a62de8ff893bb17ec2f945af8b5e5a124c3c2032a09241e35d86b905da037c3d448ed83de16c40a247c185c63f620a7c0c92d5d05260a4814f00610e966c68d790b46360a1c0c0531ef10cf629d90c885231804bf4428197922ec42d18bba82ab137c4ee414d8d3219ca085c535330901dec70975700ed033e46d917280ef40c403b87c10216033c38c8380821733a40a687c100ee0d6cabc8387021608fc14894591ffe429ca2387330e6a119423b833d113a0e940a489870de22e341738155332e04ac4834155913a055406e956309d223b20aac8db277e0e7ca5b866a829b1f0403b9579029a05546e9828121f133a603b82912441241e6058b3f183630ac7d98c57120e316a642ce3b1c864a5c7244907838e14a44834b49a18642ec5a48f9e87030a4487c90a7288e119423b8f110702237457ec4770ced2b9e062808692a71bc42678ce88f8301dcabc87c0918b0b3c06f90e2913b0aac15682ce81ab0354018479f8a522e82180c2e31e99042e085957900ed0a3e81d8d6684fb6324028996884b32bf4574410bb1c20a4403b92210256516439a873306b6460477883870e3a08fc1b79447214e19d44ed844f00b21f0487c8465074a1be438c833d031a05245c68259055609cc173810b00fe06bc0d582c70eae0e7c1ee93bf2842086406e98f52f8a1b3c2a1871f1116210c2b9827d1d4222745d9410b85ce0aac38e879f05921b3c14791570216544cb9e86672aca0c0219ec059160a663c7e89147059e13a427784d90196036c9a8833d010e23121d2c0590dee3c44bbb8b8d0556480c1d282730aca0a3c9de810b32a51f061489221214e01644ed91810f82054c0a496e915ce42aa3e0c2912442429c4ed8059288e08fcc1c8cfb08ce321487180cd010e1e7a220c039268d09f6220827d209a411c67b8c4284fb1dd413e80e72029110677f8f2f1e2a3ca47878ef31322254a13ec03f04fa1f042204dd5a4e639da6e9d4471719353e85c83c6918b0094ca288c481ab240406a48c58c6a231267dd221029a4d1439a835b230208fc2aa9111190a0aac13982e719d2) (q (ReplayFast.packedGroup 6 0x2be609183630cee01dc22792d5135a29967798729910e1c7c44588430e51292e38c8d4e94672a447ba493388f2119c8244877872e0b2221cc4390b5a170c6ff44398872382a439d77710e506c60d882c907223e42314c44b05910bb6bba96cb073d09e616492db036109c6124817d0369077613c82ed0cee07742378271068a1402138d58704f2048c176867708ce11e4a2388d903ba11bca5096b129e209c487180cd26f2563c280444b885e06b41cf44398b62396a138d4a10aaa17f4210862921e90776ac3812305da19dc233944708f22364a5092d504f2077487180cd26f2563c44382710e3d0e6631a90d1217e432475e849b0d79077609182ed0cee119ca23847911b209e433a80770aaa10849fc8d510bfa1554a50839906460d1415e90a508723a740ee43998896563c9b594c705920e64217444b913a0b2421c80c929e24a9221cd0f526ce075c1cf802b07fe0b3a1cec21712f50bb613c81230e3a276c1768cef2aca05f497e97c50ab6658c225943f0d710bb633b89db2b0e5ba413c8675024601dc96a8131073a0bb416382bd068a0c8ca238413059e0d8c1e783f92c72527c6a7839f037a221c0dd914d0e3e086c27188890d7244dc3608439260e2e9c9bd8b9e88731c7c44587ad03d307a4617814117b50e76ac389db0cee0e7443b958e873b19dc8ce96e921c6231406e843885db19dc4ed919d2dd2561c176855f2b1d0bb633b89db233a5ba40918675073a0afc02790ab11ce339419782ed07f20e7c9b2842e873b276c09186772b0e24cc03b81312dd2113c96a82c9055a0e7416796392fa63a34547439d836e3acc1ce86f7110e151c787871e92674674b74949f0ab60d8ca4886312ac6157c473958f009e2274164443983b258e2210c3cf07f24fac17583c884f319dc0918747087218042378a450e6e662cac384210aaa58ac44e99d104f218ac3358933192e14fa4f8caf90b9227c2210d5870cee11e4a23846711b21804cc587470e6e291433a889d21c6231451980dd005610849138f69126664f2519c601113a438c16480cd254a3da428d993c88731d1c33b8a33068a0f5c18594c7087128ce33b94470246276cac3919d14665ba444e8ba9118928ce3a3998b2c7231941218f82933726e4785490d80ee2f6a44fc529196d21ee0a0945d2aae1c7a0e4c1412e4e58ea091c1c90246563cb0f9949068a270243bd379019a438a3e3c12b27a50be6525826d0e6a1992166d1f52c75048e38e867513b6048c16682f900ee19dc16686750d4e4b54ba3888b1086113c3cfcc2f166627545ed42cd93b6048c33a86a7059a140496a974711161f9c03b8bf117b659cc9e942cd93b6048c1668501945e307a1dec5230d710b3633a86a725aa048cba38271911244dc61b8c33186a243461d4123824619d435389db0cee07243a38271233a0b3467d85fb29e60f3c9ab988f32250b3603b81c913b6048c38e86770cea1a9c138919d02625ba487188c501ba18b41e783bd0306287c16643bdb3920b1c51942cd8392048c33b86750d4e09c422792d5059909c63a38a650f8d048e33b89db0cea1a9ca2381c900ee4b5438e871b10ee048c13896e902624674ab297471116210c3cf85011e5a0b1c027934d120242ac1de83c310f610dc87a4501a5aa01dc4ed8677089e19d435388770e3a1c6c09182712aca1404ba3479fa33a5ba4227836d1e2109c6a23846708f215542fe8d5104e21e7c06d8e7f21491e7ec7890f482471c7443b86750d4e19dc4ed844f25aa048cab282cd93365d1a091c71d0d4e1c6c166944708ce11e41388ef3024509c646b8e7682471c7487180df214a44a406e871b04e239fc7c8812301ba076c842853b12c64324a1e879f16b921de33a86a70e3a1c6c4ed8677288e072403b8877168a33ec1e7889f02622c146ea804f3391227e2fd847927a615546ed889f2eee055c6ee920928092d1635390e30f8e0374098919d160a062ca3a4877839219d435389db0cee511c43b96e934162d1467d83cf17530b3c6ea8343009e0b225a2c677089e21dc33a86a71a5e4b5438f899b9116210c76348eda86e616cbea842e90ef1c740e486770cea1a9c3e3871b0c02662c2aa8d5108f221dc35d9437228204944bd860925aa30ec90d86c3186d21de33a86a70e3a072433b87c70e361804cc58555160e138c6a886c10d9e036cc7892d512f61824ac08c3a8f8f180423390e30f8e1ae431c962727891f1e28e852327891f0666285c32d811ca67948c2e8a032244415888b10862a442b98f2484f310ac16491890af507769e9815700560bb48d690888393077475095870392140423180230cee11acac384652b0a11cca23871d09a23f643e0912900623624204867708d6561c01184730cea4b5413c84ef0d72558c36085230816167c0bc80d08a03561c0ee8ea108c64b5433b81dd08d611cc0e4975b2b0e34bc390889510221c7475084d11b1214044c641c9ab0e19dc0ee84731d42113c33a92d52d8e1c7c44587f91086118c26881c90812008c7ec82d522521f1c13c84ef0d721b0484a872884f30c2c163903d1e2e414c75a803f04b609e23e3c6771d42134444491371116210c0ee8473089e01dc8ad812d1ff2275469b8cf718dd118e26f95130bfe6534ab1852301ba118a394cd371ff25e0a0e4c677089e0774239871d1d42) (ReplayFast.packedGroup 6 0x544cca5985f1aaa084c3cd4d4f8aaa43d26a3cf2709be32ba69bc2b12c9d34be1b2998099ef0d8c2014537b146035a123c537014a0d1c1234ce592023c9a662c243279911b623684c49427236c0708a13014a091a65ec17b1d5132d60bd81b504160e7a17bc2f709fd135e301981509ae0382541c097150500ce90a803332ad32be5b486b889bb13740184c97aa4204f45454c8d9d820a9c7904c7b9c025b6a5a2c55b168907fe0ff910f1f1907fe0fd81ff1f5d3196a5586bb05d600c261bc63b24de62d24a7c1c7289d231e4a788c70d752ede870868320d5252e1e982e5282265a44bb8093014e235c49283df1295225e0e38896976b0b941bc4ba9ac7e2f625d3c3d7172b1d1c8a14b738d824e5a5b7d1b30c0e52321fec4df32990c1e17293930f9a0c1c1fe4b4b9ae658ec5ba4b45aa263c9c360979695f30b949cb86cd06f12b663098bb486d30da4cdf4ad7a26e1fbc7ee4ab7911622543f387f91022409a549c02307b504ce099949694f70b54aee4a65997a5d8252bc6c32ca109c6124827130a65e6403d815e85f309243a3808505f114fe04281050a7d28c62aa91108f9311cc851438987121f2202ec55700b9287e3a38eae851707fc1454a1b897e1a524fcc4131d1103662fa80d88bd307ec2f449df891a277a4f8c0df11650ec60a083b093d71c14a73459b8c12166a3e4c31d0f91252e07e894a926717f450d93d2910b16f443d427db1923de413e801f083a21deca687cd09cd1f5e414863c8f8f0a94cc6988a8a736344242410d8a72020408645f5812a02642fa47c18e8e590232fd58308ce1e7c32f8d428f3f234c2aa89488e53561c091462d91ce3ba2050c0eb0141181e36089ea869b511c4998676826350ec4f3412382620774091807725aa1c74a23867708f211bc23388d92942221c390888b111222543f387f9226e20443168607087222143e0834d0f3e3bca303c62d024604c4a23867708ce11e446c94a1110e4b543908891105611bc22786071c4238b4718911d1bd1181e31681230262511c33b846708f22364a50888725aa07743908889226e11bc03b87c70f3e049c2c580310c0e377c6f196ff1bc9181ea508721111244dc4f8889310d6222c3fc94470e52181c4c587d710ee06f49248d692dfe35aa4f8c6071b5a5bfc6d747c7910e1c84449886b1c6918b631681310cee11bc091944708ce11e446c94a10f8e049c63e89f08f8f18b40918131288e19dc233847911b252842378ef28c5b048c09894470cee119c23c88d92942221c03b862d174e1f1c3cf812718fa32d46b7982716051f1e61d862d824604c4a23867708ce11e446c94a1110e4b540ee8721111244dc23780770c5a1e7c0938c7d0e521f1c6ab976b1bc91f1e56b8c8b1a8a609c5be47298e521c8444a8811111244dc448886911161fe43f387c713f235ac6589027174527e6240976b141a31ec5b78ac70dd660923e3cd47191a685c56c47298e42222489b86068c5b048c09894470cee119c23c88d92942221c96a81dd0e42222489b846f00ee30c460f862d186e1ca4bb58c008e531c84444884b186e12047fb888b0fce351c6468dab0f8e479a316d2d5026219dc2378123288e119c23c88d92942221c60f8c310c02100c01887211112212c89b8c3709023fdc61995270c125892201c2ab337d0d361a685ad0b6235748138b94869b0d34be190272a1e19145db434d9afe170c6ad41318e52100c1a692d503ba04c403b85a70c5a1e7e7bc86768c5b221c3908889226e222c3f38607177a332cc178d848c0f36a470e976b1ac9100e1a6888725aa1c8444588430ff204c4394862d03ba01dc96a86771ef2113c2b6919f0dda100c303879f1cb62ef4b1a8cca8e5307741a6888725aa1c844449137026219dc7bc8e192eda369a316c34d110e4b540ee87211116210c09880770cee3de4227919f110e1c8444584031c42210c3fc862d0e5215b430385fb037a151c8089a0290ef32bc7398b4a8f3f5e441f182d51ba51ca62b6919f0dda5f84303462d9ff2467c661887b1769181e5b9887b18fd100e648887b17050d3638e812303ba04c4201812303ba04c433b8f79069a181c110d0e313f218b4331851d0441181e38c8a308ae715cc7fc92b90abf1f4c53d4403af3219dca2380230e921cdc303855b293e0d942af94910616358c3188a12869b19dc0be80230e32295c7ec82df2bce4bf4bf999628363571c1e3413180ee06c40988677089e4b544ed871d19de1c9444588430f3d06c64ed8403026219dc227867503ba048c03b92d5069a1c640be81b10dea0d8c9eb985b26421aea0d8c17d0e32480ca4f82bd057e438c70981b0869b1c741a64403826219dc091807725aa276c227871d168a0d8c4d6834daaca1ca2098c9db0cee113c03b92d50e3a2a4c5328131175207745498a650262048c20183630cee5ba4227944725aa1c7438c949f12ce1bdc871804f0a8e0334316834d1e2a21dc50f4a658cee5ba48d686bf31721aea098c67700ee04c4227867502464b545329765057e607a549c67700ee4b5457c8ab7233a5ba422782cf118a036c0eb94f315261ca255bc0770246077457c867725aa113c38e8ab717532c143944ab786c61c64a4f86f721c603744fc9133078e1ccc39a866b0a3a2ada57cc67700ee113c09192d515f22d1644e97a114c9))) (q (ReplayFast.packedGroup 6 0x1c8494186fd1c192d262ca980c9633424c857907d1e3a40740e58fe895c3601464542819d220a0223fcc7b08fd2afe135970494371bdc8bd812512bd27e608b9273131d26d60c68b8913f2089c6e84881943651e212cc5812aca09623f9c5ff08c63cba2c8c353038e16441d884cd0fe60ed2426c6bf13e2504a2c8c141038e66f4acd938089f711ac33b95cf2ac61afc066852f09f6014c977458f8a921c0c30985a326f634ec2c888a111462294421884d10d64f942c7864d008a220424189b494e30f4c9cb82e52b0a25dc49288d7066a2ed251bd94908c528ce445888910b644dc5b740138cea19cc81190192042004c74b82c10db2404a009c4a10db21b5c809901b056a44ec803908d0025223e282888e877f0efc9fe45138f1a20742c6851331ee3f3a3e3c03b00e6129c07690088eff2c9455f83e715c11b9ec358b12896312c424c8ec283df16cc0f745e9ac7a139a238c05f00ca3ae2210c3111d6d0cf610489e684b3412c7b6423daac2055c46c8bce832b1474367406b814e430403581951e0608f412c8e8a847b678c5b5419596be47bc3598f951de2272c210406b814e43048f781951de201ac3a38e73047a2c140ad8b1914fe0f84ae583dd271a2a4211ec06b0c0252740ca80a7218239cc7b3823d281e032c14494130d7508f605381951de243045ce806b0c0252747398f67067a41841c382d11d820bbc83f9225247a1d84c0587c71e423b9411e8b492f9108f6300823d085a408219ec67114a101ae8f780a7032a3bc4035833d07330a3451b433da1820966778815b15222c62035c06b21a61a9c02e81230a760b1412c8398832b029c5ce833d23de0654582815b2fce3dc219ed1ef00d647bc158c2ab1aae43120cac601293a39cc6d540a7814e0afc15b8674814f029c0ca815b0d6629c424682b10ace3c0c23784711de217a476090bb056a00ec84b80ef00ea1d8c3df845c832b029c0ad91ef05620cf477886e70c025274cc59145014e0ab451985e9056a3ca40ca45e9824611cc33c41959d82017c83f8413070e331484b802502c203bc1878fb11fda07ec2f4877f24ea0652519c2b10572017409146e780d601747a6433d867a1804a4e82b11b550cf68f7806b00ba0aae88f833c814f029c3598a7105561b9c7788a328dcf3a2c238d1ef08e10aae5af80a7a3de3d5c5828f711eb20ac477890d30572048c0538603293a2a42053c2b114fe1bf477890d30e3e222489b82b902460aac548956f014e0f8475786e69eb347bcbf34f5785620aac7ab86011eb23d9c1498a249ecf43e40914f5985623d5c300949d1b553d5e15891ef00d601749e990c51de23d3687f81229e7b0c441c382c51eae3adece38eb696333dc42da8b192bb6326a77bc6e3219d1b9e31a90d12f1a1b9c09e95af1c8a5b7c725477fa12e3bdc3bf8f20973b1bc45ce4f318e6251120c8d0b3212e3b0486190d71e423ec47ba83130a2608140c84f2da0ae144c82f4f298a061b3c861851521b13c96778840a9e2f0f843618a7e9e2b018c12f4f118d6251da18bd0051de6294212fc25f062e49b2787c57908ce262a5c3c46508ee2e1a56cc60f15b13bfebf78031052e19d2779d5830b1523ae30791d711d53ba6b4785ad2ccd298e2ff8a629d673acc9ec4ec79d8e2daa76fc27f1da355dcac28ed08b43652438c956f1d8e258476f817d1a5e50ecbcc957700aa11ec473855d195e168276fcec7068a0a34b0f92b10a76447c14683452c3e4ac475a8cef2fce056c7c34ec7aade029c76f8d2f1d8d3b7eab780a7051a678c51b82ab1d8f3b44abb4eb5851a0d32759d1d511d536b638c8dac9d5f24049e14ea984fe3c9cac2890096d70f5cab78b6b26f255da750c51f0ccd38d63008c7d0b16119c2bc4b418e4a222c3f38843185e2f6c54895c28d9b1b3434b4b3796722cdc30d8b409bab38d433b484f8e2648ea03dc07b006239ec2328383858a19da138c84f2a4d04c6aa08c391ce604c413882738c06662c3a397990a6222741c18e772ac6375477183652d8a09cc49d82c9244e13a4c94866a9d171acc87d8c39098f14d423584c722c536ae3a393f1187211ccb628f3d059e231406d80252f912586b5489db2f32118477148c5913a3b7c167447196be1086b5489db08e21184235828311f21084462871705625d52210c961084218d46d548c5913a2314167890101b60ffc1a1843713ce0e7a744c5ff09be67f212cc5fd04b139fe02994bc9b575f9c0ad8daa873b43e4394425980d601744fb87290a7619c4889839d04b139de1c180311dc62bf2739c2b10d4e54c202ec05d21f23beca7a4e4d8c263546325910d2a4d28c638986a32c510c662aa85fd1aa228c418c88d89c6b5ba41674e3188ca11dc46c4e139c9a05045e64e01988a050459f4de386b64fc40a9873306fd377ea85853a9bab10040c0839e9ba7071c6684dcf838e26926d6c367302536ae1ea8f889b135d540184d8586c60fe41e796529adf5d3c39f427f86ca09fa4f3d7d321e924ce03b89e6873b15541ce893306323554cb280871d1514c606684d90a620712226d957089a00ca6b5c365055645eca1b8272973b1bd45ce439dafa60e746a7427180ee09c26b4c3e9247134ee69d937a9acb0d8c9c94d6385124cf26a7c5fd1a9d049e0a581511316070c46c812684ff09fc0934d579e4e) (q (ReplayFast.packedGroup 6 0x511c06880a703ba39cc44e817b1d3a0074015828306ca6004b6282e7008e075c12c84e30fe6353c0ae4259819a02a403b94470c6a09cc0ca825919c255940af943d166e434212cc63504b109ce31a86b9316a18e412cc1230679011e49d804682f7077406891ef1ce6029c462889d059e05dc0bd83ff13e20c8c21b86291bb237dc22581d712be43d412c41dd814e65fc6978e73059d060605394471cee23e48f780d100ee01ac73981e91dc6575c15c8077288e01ac7398181073e01dca23806b263e07720f4c34d024633bc15541dda3de5e6438c80d100ee029c017801f0aba52ec0ee839503d20e648a082c30ce21f3c21b857f04cb2a44ca041e9abae55c458341dd803e00bca23899683030ffc053802f29760b3c1c883988263044c2ec8fca81a301dc098944700d603441ff80a7126625847398ec7214a09cca098dd48263511c1248f5f01a210041ff8747014e04c40c08f310d720774333852310fa01fc35f86cf28260b4a0eec6b90a3a038403f82891caa0b4a0c0c13101a210040c089550d7106060688401127604c412486b90a46198a0bfc1e31e4105764268dd4826309243a381311e6219ac0ae80d10736100409883932c7a05dc1cb83ff0a32236c29f8ee305910576068840102620924798874707fe19ac904896882630924068840107fe0d2c49d89690a3e198a068c74718ce4e340688131053a092452e87350686511c15a817b1276057435c89691d4105764aa85230ccd04c603b944700d5034638c80d132c61672068c18104861d1c9c681e9288e057403b893302b61c64aa08c67014e03442188343127625fc26c85210d2e04c439497e70e72318a098c2ef21490346053936729e60604121874702ba319c39a82e9055a3764068914f292103460bf81e90302090c053874718ce4e34499944702ba1cd421582e9055a489c1b2834f26ce53cc03b87192a82198430486cd03ba5d24068869907421b0479d813083bb099473c81dd098509965c6807d08d9077603b815b1cf202bc88584c50e525f9c7738f5b1e7a3d8a068c0a70e8e4e3438c86cd055a06040f49447126601dc63397490d320e84139813103ba241c0688a6504ea2a7468097710df609948fb43a18d3207a449980770e8e4e34a2382730262077413a8b4085d325fc4b4866083031d1c9c6944702ba319c219842f0e6a0d0c15a818112d2038428f8a1e856b029c1cf99df113907a60be8249323206e20aec7190e8e4e3405390b50e8e4e3438c80a70742451435f40a786c60f3c1fc98d900ee029c0ae829d00d61c649ae8c8882bb0d8cc6c80a7183a4fac17482eb315658e41fc815d086e0ad41ea86b90e523bc4217998d040e086c21b80770d82065414486cf0f36093c281818d135a221c3908889226e10140f490ad21223c6c866820506260b14a8f8eba83d31c8444587ad037a30ec2f281e91742184c5cf45e5969a4ec474a8e1b0d79101639d8c3a87ab0fe40ae98ab086e0ad46c28c38867b0f5488f90ca856b029c60e93eb05d262ac35c8195051207120aecd85315658e41fc815d18721014ae3839f057a0ad433a41919c5e549c719415d83220d2c05383cf06c6636460e93eb05d262acb1c83f91de20cf441493e90e5617bc2f281c5137a1ca415a82c1058641843298ec121b2430c0ae8f208bdf571c9ea8634867b3bc4b1c83f921ae0b0c15e8729073e1014ae34191814e0f3c1b18c1d27d60ba4b1c83f91b0a18240c882b50586292c1cf8dd9135a571c2f893b10e621ae42198195067a3bc48e589f2832362acb1c83f90322081cbf1818d067a3bc439484052b8e07641cf801b057a0aeca5e8c8c880b30743f9433d86c60fe4b1c97e3135a3074c558d8507aa1fcc61c41b79c022f9a0c8c34b014e0f3c60e93eb05d262ac1fc8d8508661cc435c8195038a06da053c191014e0cf4053836331b258e41fc8404867b0af433a40a7832258e41b198d900ee4fac17498ab07f23614217833d073e4f540538245133e13640dbc72918710646b1c836331b206dc3a394c500ee4fac17498ab07f23614464842f1cfe0cf41cf93d505720adc0538245133e13642718ecf03223bc461c433d836e1d1c39893eb06c60ba4b1c95c7293e17bc271833d048a267a464c36331b258e41fc82b5080b292c1cf84052b8e138c49d41b787f20f3c219963908620d8cc6c82071276138c76795c7073e232415d81b695f332bc2f84a4b87f20f3c1b18a4b2a6d2706ca4961f2ade0d1414689c088eb11d49884949abbe479a492d8c51de653d2183d58507a60ff41729397329a25dc49288d73172420c183918f15f244cc4a44bcf8e8a1ac43974bb585ca19dc268994b1ef12e4e383838b2ef2477a2ddc5bb1d652bb63f3884318c9273e4e799a495cf2ed45e78d9b15ce2bb46f58c232c3e0d1414692b11ece37f2576cb93179e366c611961f068a0a349588dfd2c6a597c6fc8f5f15d931961b986ed2cc52f3e6ff8ae71bf61b0c5e78d5b18f647446858c651bfa3a7c6114c659e4a0f746324c7b979e356c57396f904ea31eca7083372822308a63dc3e71a160f745e78d5b18cb35946114bcf95ce5be41f18bcf0e7a229c5b78b92979f2b9c3618dfa976b01dc6504b898e2e350c1b1934c95cf652461144758ab23b6423a8c64803300645734b6f90221fb43ff902696d7) (ReplayFast.packedGroup 6 0x4974417876f23323d6c19f8009090a160c2c48f9d0356009219fc0f91e12040480391991eb6038c064809f067e10060f185d3078365147e943a78dc641821d0d051206e100494e954c867f038c0649199013e552419f439b81f6401c07e905101f23a9c07f905b20ae141c032839901c600ec9b780730cf61d843b288130db6418c990905303ee5b94c8e904f0d6e4162001c0ff20b6417c001800d8c864172001d05f20ae000c784800d200e077e080839a801b022c03280ff20b614241cc80e3001a364c961400d801a03fc82d850907320e9c753810320a20c4c1879053209e0e8441d883924ba20bc35b905908863a6ca0484d50b1a3f4c2e98f9d0782077a1d3c0ff20b614241cc80e3327e0ad601a83990eca0e9a006d063001a4144081810700ca10ac0069051020e401c0818ea701fe416c284839901c61b14c9f8399019249743b289c73246625c2c18f9d031a066c15a442b9d4e00d4803808b01fe416c1cc8d930ec20e9a006c0ff0db6416a001d05720be03fc82d80fd20a2000c1a680f91d4e03fc82d905f073210ac00690548857142401d94c2880b161482e400da0b203f407c8ea701fe416c00692fb08033a9c2209036801b03fc82d8761103a0034959400381fe416c284839901c6000c296400d8cf60a22001c0fb200e03e4753806501fe416c284839901c620ec41b925d0802364c0018793001a0634cdd8fd3090a160cbe9440181fa414418a830f20c61adc82743d583c63f4a1d3d92d20b90e861cc80ff20b6038c296400380be20ec41b87651b26000c039439b9d4e00d407f905b0a12530c1ccc0ff072f416c1cad05d0723125c82b4367a0a20d3636d9062867f3d6c19ec2dd20b103fe0828ea701fe0bc6084905c85d350847e94109893e415a07fc109020a3a9c07f99011e110b760f18fd302323c32169d5471fa504260828ea70212401c165c1a120b90af61e0904e856b00947ad42ada3323d6a153d0071d4e66ec0cd92f31eb50a8e584822d14ed0a7614e8674825b1a8c096429d89be2132133c28d0e51096e10b97dc848f58948d4994b05d611dc06c42419cf63b8c33a413fa352652c17193c308ee2402096c7132b6611dc71886f71206099cbec40e98a8a2bac5c88137193d01d603a957081a726d45714075b3c60a3487c867701a60a7409f9949051a034c182807522520a9c33b829d0e6a0b2407492a50f4e3d42074c28d01a60c1403a82a7055a19dc14e8735150603a409682df31ea284a096d949051a0c1489482c9150619dc2328a37004618fc1e983eb0046036c1068219042e04b444181b4825b1b3c1e983d7286e1834ab184e9181a04b415140e9b2920a3406980750cee0a7401186b10e3501d6153828d01a60c141568677053a0f4c1eb80230e6a2a0c23290f92b0a1ac4cf1807700ea2c1412380e931f6045c015825b05920cac120425b857e06bc1cf8665065a5fca074ca8301d20afc65a88b901c20e7c16e8bc681d30b2465e8ebe80eb0a3433b99490eea3c748219093000e096caa680e920ba1dc415f87651d7a01d437784e92ac50a9e156828d0cee678c069829d004643e435880772aca1dd478e90432126001c12d954d01d241743b882bf0eca3af403a82a70dde0634ade82ca855b0a3433b80d3053a1cd415682b189b24b7c35c42ad851a19dc069829d21f2678c09f429d8e6e13dc185427991b20e9a069c2790d72678c146867708ca0d1c15e82c7067e0d1487c95850d6265248a99943032a034c06e82f105c6450c01882531eba33bc37787c284f30a3433b833f329213b439b82f1214909ce0fb882c84b360bc3f291b924ca4e04436938e83ff317c0ff8d9114be0c1c71741ff9cea09640ff42658c1e071c7e4425986de096493d87e7101609cc7378e2f0c06099212cc2591bae0f8c13c93150ff2202c1398e6f0ff646bc8f3836f04ca1804709427984ea0b5462f836f04ca1cd4b1782591bae0f8c20b880b0fce479c717836f04ca1814709427384b2375c16b8bcc84cb09646eb83e319b62f345b788a704ca479c9f687e50fce08b4932880b1cde269494981bd038e39a4a79974f0daa1cf2132c12b1c264e8472e8d6f0c364f4c73442599c5e099412c8d9118be297cac2939305ca25dc46b426584b2364462f83fb05ca4292113c2270b75096673a8bcd18be0f5c00e8d3f1c5e118c7348af7172a39ba0ffc07719b507a6076930483bb511c51441819d92250a0aec58502b905ee807866e82ef184c3688ee882d7184c929937a82bb12447e18823102e173a093c5ed2c4d048e2d485a31559011e2e98634803b01dca23801d008e01aa00ec01d32920a34a2380d100ee168476f8122808f0074abb89cb329255bc02a828d04fe47bca2380d1008e00c4224846508ce048cab282b0808f00741a294f1031a55dc4e5961f05be0f5cab7828d23de511c06880a7070e043c0bb8047146e33847cd8c3709de076cab280e1218e07fc85f8fe91f5a434428185d9088613540b591831065011e016801d2aee55bc02a89cb068a0a34a23919d024e51a49b58278803b511c03b80a7003a25844ed88f900d60a0c1b381771a6e231200ed1ef288e034403b80a7008e01ac38c97991ce6007473b81e91dc615740c08b06803b511c03b804700d61c648f780d1003a00bcb628d6b20923b6c1324047a3de)))) (q (q (ReplayFast.packedGroup 6 0x3f407d8ea720a2401ca158647082a1eec84e818d054d0036001874120a6049406481d70786413c000905f040a03fc82d850901c6003482881070206401c753805f056a5b92006c003000e049406481d70786413c047874120a63aac000905f040a03fc82d80e3001a3a9c08090070c8e009420a81e704763d6c0c6804b2601003607f905b0002417c2848399006a6482003c0ff20b6000482f800d002e401c0038f090002077c82f401781fe416c000905f0a12000c07180c90c8e07e40409053002e3e740508623100e1ef411b819720b9028600098488103000482f80ff20b6009411c841520a2040c7538a5320b90096000905f01fe416c32385090732038cc9287bc800f03fc82d800120be142400180e3019203e407e80fb1d4e4144803805f0c8e001c00b9053085e105418982390f6a651c33189d6802f04840fc8fe30726160c0c18623031a201c3de8236800f03fc82d800120be03ec803864701f2038c7ce99bb333e1ee43b280248003000c1cc80ff20b6038c00b833f200e10cc0009055000e3a9c1a687c700761d843b187670f421dbc3dd80a11fa60204aa59859046e3c2432080fd029e41442e98415039a414c08a842a81030204784800120aa001c1a6839a8143000482a839901fe0cfc003834d1d4e1f1c3b088130006416c064812503b2551c0864081800241541cc80ff067e001c1a68ea70f8e1d8440990070006416c06481e307423f4c82c812503b2174ca77400780020cfc8038003019203e4784800703c6079c7e98f5b024a4d8c0ec804b13ee057a003c00120aa03fc82d80f91e12000c00b833f200e10ccaa5876d0f42001c7f187412e7a3e742038fd2800f03fc82d80f91e12000482a954b0ee61eec08190510006005c19f900708661bcc1cc80e30192414c2178007082a02045c1823500420bb47ce816916b50006000905c800f41448039053085e4af2000c18b1d4e03e4784810320a2000c00b833f200e10cc1cc80ff20b6038c064864907ca078c1d08fd320b263c428280a107560f0c00080070fb2413a1f2c3e50006005c19f9007086603fc82d930d0f7a20fc7f89056886707dc0fa905308573f8c7ce43e5867e401c00b80030de603240c6819700423e720c5c33f200e03fc82d818b1f3a41741b290568743079c21543658b123f920c5c06d067e005c00181212d9606ec0018017019204840c5835b06ca0d8ca5c98fb1bb65cf21a6c33f002e000c37980c9031a0084cdd433f819a032c06488b11e1204047538399320203240808ea7002e000c379818d004235c2086c5d302190cf676785d30bda0436a779058802f043400b9056848b41740cb8f9c802f005c82a80f91e12010407f905b0b06645c40f882f0ede0cfa086c583002e415407f905b1d4e415c01d8fbe802f03fc82d8009002d00e63719050804b3a9c1cc92a8802f4174012800300723a9c00b81a11ae2067c80383930f963d6a01cc0030de61bd42ce8101200e03e4784804f0b06000c37986f5073203fc82d80c507260484ba9905703563d6c0f3803d1d9a416422388d7243d005e012858300060e6407f905b1d4e00e48038649002e3e741c9812126b6415c02c8899102e172c2b3807980ee057a00bc039200e0e6400b91830ece4aa200bc039200e07d42c18003073203fc82d80e32caa21fc7478387000a3f4c9ff8413002d00e62c180030732033406480cb11623c24c4b87610f1a00e47ce8e8f0e823f4a01cc0030726048499f82452e9900962c180030de61bd41cc80ff20b6033406580c520a600947848039200e040445e8ea720a20c4c82e807903fa08047e98f9d20ae0434c4b8761103a3a6c82c8a1b074104360c6819f2f9a3d6c1b1935880f33a9c01a808b0732038c8394039a0a6086c01c8ea70206013c217905d00723a9c0819051082a0c4c0fb80251e12022c2c18003073203fc82d80c9018a192403c818d033a065c7ad8f9d25e6415c46c8065087614e203cc08b1ee6274c4dd810d118500e60fb80251e12022c2c18003073203fc82d80e300be00d482e86490342005cc9687610ece1e3441687bb1d560f949af94251fa63e741e19366804b03fc82d80f901fa03ec7539051200e10540fb807920b9005e32481a1257e64b2001c0ff20b6000c004c50720ad000e0128f0920ba002475380fb200e03fc82d86490732038c00193193259000e00b8583067a41540128f0901f6401c0048ea7000603fc82d80c5006e00e47ad903720ae3f947ce85950b2627e200bc0251e1203fc82d80fd20a20d340128f0920ba002475380fb200e06841cc92a901fe416c0128f09067a415402a905d00123a9c07d90070342192407e90510006038c3b387bb0dc6418400b993720a5005e06680c9018a5cf4ca792f90bf619ac76987330e8e4bc42f58016867b41740048ea7004a3c2407d900703420e6c0014025a0ba03fc82d802520aa0cf4218d2dd20ad0cf60048ea707326402012c0091d4e0e64c8080c5019a000c065833d200e22f40048ea720ba03fc82d80c9031a35c40cf8f5b004a045c2ca859324e6263c1d09056867b0024753803520ba000c1cc80ff20b61924c9687630ed61dbc41f839901fe416c07180c92332027c2968f5b0a0a0cf2215c2dd1eb5002682b80ff20b6141c080900701f23c2482e8003073203247f8883b1072) (q (ReplayFast.packedGroup 6 0x3fc82c843f0066159c0018001091a4174006815332f23c240208455102a206c40e876b312e3a9c8c9905707663e72006c06b01fe416408189f70019040e2469055087e159c2c1934b09ea3c240208455102a207474d905681ff00cc07ec00101f900360018635001901ae019800100d603f628c854080d701ac25e8ea7091a00cc000905720ba159c82c80fd20be146c2a040fd8886000c2c2998701f2401ccbd8f0881af62b42e6406b8a7600ce82b905d0ace000c035900701ae41543fa89f7092210f42a999870066417c297863703e2084c10b8fd31f3a04542c4816d0f1e1efc22940d780d6401c82e8567000613cc2748f0920b2110c06b80fb1d4e127c07c99870b06096c82f40fb83561e9a07cc49f0191035e27490590a1a13cc76b8f0900d6401c032905d0ace00047ce858901ae127483080e3093e4a9475340e3a00e3e740fa80e70006052c0dc82c5058e40dc828803f2a9a1dc43b6889b0f223ed41878e8f20a60ba482740d78b12110c00199871d360bd482f88230ba6146c31d9183042602867478fd280d74174001806b09e611a42ba84e91e124164050918903523a9c7ce849f0b12032696598968143417400180010f4e3a9c24f824f040e08341048af512f6417c2cc970280d7417400190550fea27dc2a986191d9e52dc82f8fd31f3a161c1d68fc28067415c2488ae70b1216147ce905f042e5c9200bc7630f7e035a006d78d20bd000e000818d001a401c001905b00663a9c82e8d71033e08247ad94b70f961c6400b806b04aa47bc6778553121e56f2035c00d200e00cc7538d7120ba067c7ad94b7000206341048117049a08fc16d4017801a401c0198ea71ae241740cf8f5b0f96045c104800320b6000403585330142005c04a8d0303ad005e0649051001a401c0198ea71ae20824001905b00d614cc00080a11172413c187865920be190482e819f1eb652dc2c187cb002e3c24072805f031a3f4ca79828b20b23f5c08540a18006416c0069007014201aa06ec209049d0326006900700663a9c6b88209031a000403593530006416c0069007014319640198ea71ae241740cf8f5b296e5e743e5406b801a401c0198ea71ae208240c68001049d016e03b806b031100ce001905b031a1e9c00690070066197402d8581009601dc030405b8006416c00690070066196482f905d031a1e9c82a805b091a415c21e8fc3103e1efc03b818d02b6020622c8f5a80b700cc82e800320b60034803818d000263bc0438f5b003601dc0c980e91f3a172410481852a825f9a019c00320b606343d3800d200e016c7ad98ef009601dc019806182b6055c08e8578806701dc398873504a2462c0ad80331d61016e82e800d200e064c8b48f9c802f003480380170006416c0069007031a5304024936b00ee14d482e803302b645a47ad81931f39009694a87568007000c0c68001004a0124a60936b33c602a2012c003001a401c00bc0171eb649d4cbd818d0002016c104933b174e093a001c003004a016e6b88ea6804b00348038025041a417c1038fd301ba000c7ce80a120aa0634000804f010e417403b848d0326161c82b8f5b02b611a44bd87a913ea4162012c0031f3a016c05090551e120034803818d0002032482e8d7103263a9c7ad92a523124184246802520a60c9c212840e804b415c2c49447004a0184075808b0402020482f88fd20c61384c98925d138d020682b80eb0c860204c69915520b103260c68001001a401c9a9839e8007000c0c6800d200e08240c280270312000403b806b0499000e784800d200e08240c680c925e63d6c01e97cd1fa6079402d8183004e009400d858301d61494000905700ca000c82c8ecd091a021c7114003801a401c104818d25e63d6c01e97cd1fa607940c1810f01c6414c0fe92a10006413a071c2090306009c21283df1169032602d80c901c5005e00b8ea681c73d6c006900704120634000924d049a55048e291f12fce3bc483082c321e61ca2064cdad001a401c104805b014241540c6800100b209340ab842506b66712062c05908925f048ca405ba0a2028482a818d0002016c95283a680b7028482a8077001a401c75382c900b641746b8819f232a3d6a051c48f20ad0286784843120b9020636b9062804b142c284906311fa417a006c245001a3d6c0ce905c801b0b2c753818d0096045c03b8156800f01dc0ad400381161adc831809f06421f12000c0c50192000c379800d200e009478480f91d4e00040c6819b054e3d6c1ad8051047900060128f0901f23a9c02f80fd20a2000482f800d200e07e407f905b0c8e001c28480030732038c06492a9051e1d843b390530f760efc11d8fd306721e4a012c00120be003480380ff20b6191c284839901c614b441c876f014600947ad800d200e001c06481e30781009607f905b0002417c00690070c8e14241cc80e3007a079cb96809e802f067c82e400d8192032c06688b11e12040475380350732038c3428ee4800f174c003800d1fa6005c78481e303ca401c7ad8101020e009402b82c8804b000c2e98007001a3f4c00b8f0903ca3d6c08d800112f601e200bc00100061bd42e9800d12f617e47e98007018a03ec80381e11eb6046c02898ff09ca2372006c0ff20b6000482f850900060324092874103ae414c1e18363040a413c0068f0901f2) (ReplayFast.packedGroup 6 0x667c2c480dd0f690026020800309560272002c0050012000400684eb32f10036013800d00963a9c042800680973c240258026801701dc7bf4005800a002c784406d822e01dcc7f4005801a0014a8d80271d4e012e2468003320100e618680e0801701440068005022e01e2002d059001641540048027091a000c7ce80050982417482b8ea70b1200ec74d8823104e460c3b58e8f325a0bd47e9815d200d001682c800b20aa009c246905d000a01440258f091dd63a9a002cf9d02e23e7482c80390006009c24690571d36208c8c18e8f1fa600345b381af200e07d40b68005004e123474d881f0f7e002c82a843f08ad00e600584c9004d002e0048027091a000c25e905d1d4e415c01c8f9d0b12002c82c80c9006b627c784400b9d4e415c82e8f9d0b12028407e4009801a416c82e800b20aa01640048649200e459c7ce905b20ba01b482f800b20aa009c246800320ae162401a84bf1d4e043444c85d323063a3c7e985ed05ea416201ad05d004e416c0048649200e01b482f820d0002132c0d7824e8013002c82a905b001a00d40c58f9d001205220c5c05922cd052682e814902e3162482b4149806a01b482f800120ae052410081fb20a63f4caaf84930845052682e905b004e1234001918701ba1d8442885cf02922ebc7534149806a002c82a905d004e003400184bf035e418458980771de23b6c8728f06806b009c0a4803481bb20743c68485002205b201ad05b200e03d4036905f0016415402c8027091a000c753814f1e120374c4b803503721dac10b883f05ba05a6c979058829f03d4001800132f213bc82c8505263500d607a8003006a448a036d05b0a12417432186090016415402c8027001a000c036900722ce3e742c38169029e3a9c0d7859f1625053e2468003029d05a62c3820300061e3443187550c463f4c0aec5d31d9d053e0788761254d01b6013800d00da001c10d946e81bb00340018b6707aa29f2036c00b20aa00e600681170071002e82e905b004e1234006800300da417c321850901ba401c0058f9d2a363a9c081d933094d002e0fc80f50a12190c00185870206189431185d300163f4cc9387548017000c08c81d90a5a084441d800b20a61e441f88170820703d442a883d0a59037682d806d20be142482e86430006000406e8f9d0b0e040c1018fd31d9e081c2e9824f0c4606bc4338ea70eca129a081c06d20be417482d80dd1f3a161c00180c520ad037600081a901b901b60369007041a040c0d79510820700040068027089e01b4803814f1f3a083482d80031d4e129c12787610f1a204c19e8fd31d1e160c081406d889e009c006806d1f3a053ea8d84c480db009c0368ea702930214006800680db058c10d800d00da06e4003410b9d4e000c97640c5875a645a013c00d004e031482e95771f65031682e802720aa003400080c533d637bc8ae905b09462b9c08180ff20ad040e31a85d300063a9c2538761102653bc82c851f2ee65ea431e40c58e3a000482f80c525d61c4439887330e8a040c753804b010e06ac2cf41038b06417c82e802720aa000c000803b0956040c803810b0c86416c6ef821f25ed042e001905d20be160c0139055007612ac081900715e2173c0d488511f3a13f43c6810a8207191442b992c818b1c7482e802720aa040c062900682074624a5b8ea71f3a12ac2c38ae6818b009c82a80030c8a057482b40a1800613cc2748f0901f24162013c02700b2003403c4027a0ae0034001802b004e00b408e8117023246747ce8fd303f602842c18dad1d1e1e3c3cb879123061dbc41f87b920ba167c2ce86090e225b4467796dd029255540628ea72312401c7f8905b09e63c2492081e301ce5c7c11a40c58ece000c24f8899312e416c2798f088143003408b8f9d20ae4174ab2858915ce12743589060807301dcc7d400d801a415a019c2c10071003682e800d20b6000401981030c92190c803905f041a06a41274033818a02842a9858320ba003482d8497006600047ce859f0b3a182438c810d1d4e46240258087200e054c3249907194a382c68783f106a22e4a086c00311320d948c1900702173a3c7678fd2818b02842c1905d001a416c24b85070066000c00088d3018a3e742cf86330c6203841869907200e462475380f10ef254341008fd320a653dc1fd955e818b27dc02c88d301424174006905b0002040c3248643200e417c10681a90f9618c412a80c501c20ffc13c41038142160c82e800d20b6125c019856700062bc42e581ab102e226475340a1a0ba003482d849700662b9c2c2858920be3e7410b94ad0c7900ce82e800d0206028482b84c5006603fe2c4806b03563e72019d05701424154246905d001a416c2b38003322e131441188170b961924321900720be06bc01940a1820603fc246905d001a416c2b3800108d2117c25f8ea720ae0284cbc8f088143000cc4b876b107e02842c48f9d296e041e7f890068143000cc4b8767102e1d843c680f90b9641643248643200e417ca5b812701423e72081c00d01fe415c9958583091a417482d856700060004cbc8f090206415422f84bf1d4e226407c9183102e41642e586490c86401c82f820d024e093c7e981a91d1e3e72081d917008214da07fd061001a1b7482d406b8b0a162482f8f231f3900ce1069510801b00cc29d806b20aa))) (q (ReplayFast.packedGroup 6 0x417c32180fc820717b428f917e81ff162428380030002190407e905f0bda25fc32d865507d60c344ec82010e6e0ee482940fd8a0e144c96140fb840e1e1c8bc9169023e3e0c9e240e3800a3d6c01e905d0006039c0fc81e70c8a4c8a064cea701ca027682e9059000a3d6c75380370006027482d84af0c86142404fd31900e5027682e8ea70002146404e8541000613ac2748f0920aa12acc80409da0ba00147ad8ea7006e000c0388761103a1e34431900d1f3a027482a8fc320ad0276320905d1d4e18e42e98609013200147ad803700060004a02906120ae3cb42c28fcd0c46418c10292e920a500ce0028f5b006e000c28c905920ae127c2c28011a59601ca007c09d001e416c1628032801f40dc0028f5b0022003c82d80eb007a4c4a04ecea700064c5a008d05b000a3d6c01e800320ba0e44008809d1d4d00ce01990608023416c82b850700224174071839101d600147ad803d0006000404f87710eee49743c4883f028e14b47f885670c86168c803905f091225fc06484bf20c21b8c270832920a103260648ae681c7417482d80eb000a3d6c01e8003013e1dc43c48147072200147ad803d20b6417482c80eb013e1ddc41f85050a5a168c76690568023416c82a80a320b6415400180051eb64174aa587710f1203ac2b59303002261ea06ec00126f103269d38f0901d60e5482b8507000a3d6c000804f010e417406481ad200e46649478ff08193160c82b8099000a000c0008f9d0b3e06d428f897f061a276410088c720a5031624b905c81431d8c3b780051eb607947f94079800a3d6cacf98a90f1d01660028f5b03c2044c001905d00b24c0c753806b20a901b600089690a3200147ad87a525ca01b482888bf064e66e2036c0051eb6044c0f987a5039a174c000896900da418c00180f3046e4174320863920aa00147ad81130a32000c98186450f0a417c40e86370b06415c28a94c880db000c194833520a200fc829406b888e013c25e8f2a80b300147ad81f3333a416c076842920aa18e482b85d3093e40aa020c1f3000a3d6c0898f9d00823a9c0768fc708521e9482a81cd0097174c31c4041843600140da8f9d1eb6044c00187a720aa4c0c3c2878d1dda415a01fc0f3259900ee7e197092605005e001828e801700147ad8003042e08341098f9d200e3f4c0f0999e8013129c956888e800b001482b4007807664b2002c03f20aa417400286410006124400385670c0215e408e80091f3a162455c8851103a1e342898e9b1d1e417c1699058801300140038601007e15e408e8e290ace415421e905d0922000ca5b9007330e417cb6581ab1d4e00ec076801700e5001e0048f09000e01b47ce400780160014301905d007e415424880030b120104573853520b613e426280c5000e3f4c0d781192a8e198a020d05d0b12058c00080091e12491c01f9055000a000c2cf86270c5e008cca2914b1fa6031482d40098016417401f90550922001432080030096416c29a80091f3a1624573859f0c4e18bc32c9945200e01647e940098016001401f809b0c06002427f400ba0ba00fc82a849100060004cbc8f09001641640208f9d2a363a9c1b5989701f21d842c18585102652dc82f9549200e085c200404180164164286800132f23c2401f9055008210f482e84910b124c9c4d7881e80170004cbc8f090096416c82e80050c82000c0048f9d0b12002c7968659200e0164be78fd280b308749af40098096416c82e803f20aa124400280032a363a9cc4b8761103a3f0c82f8659042e401c1d080088017417401f90550922001432080030b124c9c4119183102e3a3c2e78fd30e520464005404ba0ba00fc82a8491000a190428380eb009614b4753883b2a3649747cb8f9c807f417400286410006000482b806500f2416cc4f8f090116028482c850d007e0164753989701ca03e43b087670b0616142c4806b0f76417c7ce851b0cb2085c803826d26be3f4c04a816101c2340c186827320a5016601f905701424164286807920b6627c784905d000a190400184bd01f646247ce90070b12039c0068ae703c64d742cf862f078100fe82b80a120b2143403c905b313e3c24045806500b2417400286410006123424f849d1d4e418407d87a723120b147ce8077200e40dc2c481f5007e553c0f18fd301c6559a050c07920b6415c82e800101423a9c24f800100f2416c0508ea7088e13a404c989f1e12415c02c905d0006625c3b087670f1a1eec40b80c90ace60b425d867501ba045c08c8f9d1fa6162474740dd8532057a064d05d000a19040018ab90b963e742c18585022e52dc82f954701fd028625e8fee80f3415c82e80030002141c24b8079019220ec41b87650142416407e8f09312e3a9ca8d8007035e3e74803858903ea037207ec4ef32f1032682b905d092e141c002864101fa032475340ff9fa64d7c80340fda0ae01e482e8007035e041a064c0f10a59028682e8497000a1904001925d0eca3a6c2c1858901fe3e7475394b7312e401c0a78f0880f3415c82e84970142032475380f100f203c482e84970a0e208400240c9a0ae417424b80ff08de2b9a050c5750ace415c82e84970a0e149400286410006160c2e5885110a6207441d8e9b20b254cc313851f251a3c24075852c80f3042c41d404b800a19040018102804f13bc0b4400d83ea) (q (ReplayFast.packedGroup 6 0x3d6c8cc8f08807f00dcc96926b25cd009e0028f5b03ce00d2005c01f20b2002c2869056801b00147ad905d0ad6086c0018f9d036a0444a608f051e11002e0058397004e418c82e800b02123a9c040804920a607dc82f821b003e416404880050002003482a87a7036a085c3cd90571d56019424e878120c21f8c1638058801b4174035800b804e418c024905303ee417482f801f20b202440028f5b00020034753803701da64b402987630ece0c4c755876f0f7641443cd805b0016084c78486491fa60bcc82d81e108524b4c82a400d804e418c024905320ba417c10d801f20b200147ad8001010201b401f8eab0f36084c10b8fd3036a044c0f0800d0f4e415421f999b08b2206c3c5400d800a3d6c82f802720c600040249053010201b401f8eab0f36084c7e981e1042e3e7482e800320b619240069056810303d407380f320b63c2482882c70582627c33c403fa0be009c83185230092414c0fb905d003e416404880051eb600043bd87810ede1f8c02d8f09012600fc0f08fd30426038419480598fbe414201fc1f7003e4164048882d0f6a497c40c8003260a00fc986864120a2416ccc484bd00b2415202dc0050559014e02f809c804f009c78480051eb6039c0249053064207dc00f90590122415c032805a804f014c82a8027072a020204ed2233259009e02990550092414c190905d20ae01940138081b13e416a013c01f20b2024400080f50c921e0c41f802726f1014e029806d80ca415a029d05d00a601ae248905680b762a43bd4053803e4164048905d0092414c0fb8321000e3a9c02980f320a20b1c8308059102a2074243905680b3007c82c843f000a0202029c01f20b202440fb8321087e00147ad856b008a497c40c8454800f017c25580ed2446001a024d05d003e41640028f5b00a64154022856b087e012475384ab2a0e001a024c0051eb6417402990550ad6417c00180010092418c8bb887d1e12025478281131fa501260028f5b00a64154022905f04320004024851b1172413c10d831b00b2200404a80931fa6303478488ab1049016600f9059209e41548288059058a40dc9fb87db106a646a02cd0510db24182029d05f000201240298ea700b24184a23887d1002418c36c905080b312f410c80010a3622e482782c5058e40dc828825d000a3d6c00092c125363c22029d05d021203b40028f5b006e012482e992d0ec61dbcc4f93731e11012682e905f003e41640028f5b0006000482d800f01ea1924784809310fa418c0248ea7006e0024257992d20aa1d843b586db00aa1f4441f9051004e508c1c0904f206e0974c954049a0be416c0078f090002024c43e906300920b1c36b90608093003c784905f20b60004049887d06cd003e0028f5b03ce003a01ecccd0c69007e01e8f0900a6012400f905f20ba00147ad800120ae161405584eb09de416c82a9917314628b2029c01f20be00f4784905d099a3a9c04e805901de416c82884eb0702415c24f80418b0a00147ad8003313e1ca482a856b01ae3f0a00fc0051eb600f4784905d0006007c27584ef20b641540208ea7094e1d8c3df8a2d20ad010600f803d1e1213bc82a84eb20b6417404c80051eb6415c51688151032207441d8f97322e3fc47ce8583200e085c0d6805b22f1007e01e8f09000202bc0028f5b00d64154022851f00823f4c089808d007a3c2482e800100da007c024805309ce3a9c81b85d300be12ac815900712fe0c3416f904f04ba0b643ea8751087a415a036c03d1e120004055406b807a03747844041807a3c2404c80010082416c035905f0a3e17b410980e12a8e076c00d812501524e4c43e832706cd01ae035803d1e121334020905b00b241740028f5b00064dac27790551db215ac2518b91010a29da035c03d1e121334020905b00b241743218509000a3d6c9b584ef20aa01142b584a300d614b441d881908b901ae020905b20ba00f478484cd00b24dac2779055094600147ad80450eae190c28481bd000602d405980f501ee401c82880fb05e648cc7ce904f206e161c12e89870aa2216202ccea701e20272020c03d1e12133400084eb0082417c02c85e726d60a94753809d01de03b48289007085a0bfc8a8955e80b300f450c8f08808317b450c403da0ba00147ad803d00d6401c07381e701c6003c82f80411fa617b431c90550ad61e1c7ce818f0c825312020c06b200e038c82f80051eb6079c007905d022607cc020821700da1e24ccd805920aa1edc31c87a305f501b63dc806c80d74174001806b1d4e415c24f9897017e02847e940bf80d63a9c001905d20ae127cc4b87630f7e1334064905f000a3d6c2f680bf0c72415421e8458817f133403580c920be17b4753905d20ae127c28f80e520b61e1c8bf80ff1f3901ae82e800520ae02fc82a806b20b6125c07e40bfa0ae417405f804f1f3a00147ad8491020603f48af905e809f41740028f5b0006000410481ad010e006c027818520aa4f44c7640bfa0ae41740028f5b0006123407e806b09824154830856b017e3e740d6810720be16147e1881f104648ac40b90b70b9a3f4c77897cc820f19648b440bfa0ae10f40028f5b0006162408394c9017e5f2c3c787bf08b1041e2b5803d29f6207a081d00d230a3f0a07ed05720ba00147ad800320b6003c07581e51fa603ec7ce80ff0206) (ReplayFast.packedGroup 6 0x1064848126807f0a345da403bab121ca201cd94d050a0a5cc6584e5006100de2a58a32806b119c771403380a25812013cab30ab6617c0de8f270c12009c3fe88a526ea2a7c1fe8a84804f4eb42ad8f270c12617c0de84df10d61ec45568b5114d6193c4f781ea804b2d4c4e240119de2004200bc4830cda1a1a007c00f1d3e3102007ce491882099c724800f1a4e310403b8cbb1c961c045108017175a1c844458889315e1fe489b8275176a04fc6ba8e3f003f071c93b401791de310200ac3e31e49003e724801d1b72392c778800f1aea0f8c008cf25250622544089612801f31046b28e4b001b0f745b98f2480175f34c42970d0be500262cd89e52065001e00091c320d9001677c90b2800723cc1bb4001801e002482b8007200e007c82c80051eb6000c005905b000245a47538e23006e03c400840018016416c0078007200e00241049057003e41640008641001a06b400a8f0901d66284246804e802b4dac01284f710050036005905b003e416482b850d1d4e388c006400b801e002482b8007200e007c82c80051eb6000c00a86410cb2197482e905f0016005c0d68ea701f2127c7848e9b313e208c82a88172801005e00390070412007c82c80051eb6000c000824d0312060cbe693a126ba04847e9920f0bb2157a005c0150012005c0058007200e005432c80010012082400b824d000a47c4ba8865d1eb64e84bce871907c25f9c1ee8f25227e3c5a00bc007200e005432c905f20ba003c0049057003e41640018001035a05f475380f9093e3c2457385352c62010200ac00f000e401c004801f20b2415c22180051eb6000c8b48ea7006e417407c849f1e1202ecc4f87bf145a4152007c007200e002410490570b0641742c2905f001e0054bee905a802b415c82e8009000e401c00791691d4e127c00f9059000600147ad803701e201cc3b088133101003e82b905d0b0a417c2c18007200e0024104801f20b21434320865920b6125c0068ea7035a0624005cb9d001500360028f5b000600dc078809e8017001476e905d000e401c104801f1eb6000c000824d03125f4cb1c91ef23e23f4cc6a97e714f22c440e385b48013415c7ce8b7b20ae007c82c84430a1a0024c7e878e8013007c82c90571f3a002c221850d091600240028f5b022201940488003000262c47e78e8f313a0e1c82f8fd320a6025443e84e120c20b1481b804309a620c43a8825d24f2413a005c01f20b2110c28698fd103d00267ce9057003e41640028f5b00063a9c01b800b001a002474d400d85e23a9a005cf9d16f6415a004c823104e460c3b580b72f95001e036800b000e416c07a801f20b2143c0fc80910012003c92f4009801a3e74004800f800e416c82b80c5003e4164221925d000e416c013835c8013001c0078f090012415402a80930016416c32380f503f2182400f80051eb6000c00087b9046e08ec0f0833901521f747e9905105e60bf408f95c70c5a53342f8400d800e003c784800920aa00147ad800d20a200543c78753277a48cc82785d7206d00560028f5b0222002c0018fcf20ad00360028f5b0222002c003905b0c8e03d40fc8003067208ec3dc90570f223f3a004c00d000e003c784800b20b6191c00f90590a1e07e40028f5b000610fc0048ea7014601dc022844f01ea14b441d883d10321eec22a82370282200c652400da0ae123400f90590886002c003905b0c8e03d4287852d1076009c92e835c800f005400f9059002e4154005850f03f202440028f5b20ba001c75380331fa600d42e980392b8e003201cc01f20b2005c82a800b000a3d6c2b5843f00061234cc39056806b417400f90590016005c82a850f087e01247dc993510c900ce08981e10bb2666c83d8a60804f10140054015802a002c2029056802b02e400b80151d4e009c75390550016086c0028f5b000641740dd86450ad612ac57897c915d5009e0028f5b002e4154022800b000612340398767102e41743229400802b007c82c801720aa10fc00580051eb6000c00a848d20ae24fc82e4015804e3e740028f5b002a044c7e9820f00724d9a00ac0271f3a00cc82882c1206e02f405c801720aa002c0fc801f20b200147ad8003000200d48278eab063609748299063002a4ba4cc487bb012a024c3208ef5046d00d60138f9d0066414400b9055001600147ad800320ae00d401d905c806b00147ad81e7317a3c22019c00106260c3c18a9053209e418c04b92e8804f007c82c801720aa10fc0028f5b0016143cacf878f105e007c2699058802f005c7ce80051eb6002cc21959f0f221ee40138003006602e4ccf8641007e123403c8f0909e614ea019c00b002e3e74c2180051eb6044400f90590a1e07e40488003006a1df200bc027002e3a9c0298fd3012a083c019905c80730254000830d01c21474831832106360af4829403381da017c00f90590016143c0fc8091000600043228033007207a2029cea7000a3d6c00f90590752002a00bc027003e4164005850f000a3d6c82e86450092005c0988fd2802f025482b800b20ba191401f8027003e416428781f90122000c0008065093a4184163905101e6005c9829053062a4ba483140498b0a415a01fd05d004e002c0fc80030c8a00fc11b803581ce00d201fc7b70ede01240028f5b001607e40138645007e3f547534049800a))))) (q (q (q (ReplayFast.packedGroup 6 0xc01a8037168a2b32001cad515a601dc941888b1086656c56493ad159a000c13a86770076113c674806080072b5456980272506222c3f38002812b4a0c44587e701290446374810d9de21c82085c701235e2234b1f85110e41025601397710005018604a810b15e6232c5748a8d060e2b14539806115d658d4ac5805515e22b9c9d68aee80c356141b7809f0c0a11cc030410b9d3e2a32084c3ed2dc1041e19b9292820714a472640ff8e025bca054d447015102763a1809c81fb04e411340fb9102187a07cd44712c103d6237831681e3180c298409fb02e027a02ed81700b9039e36598b481c711cc32f40d58bea18b2034c1372cfd016606280179e22038ca238069002e01641838c2a80b301646159447051a02a42684059aaee30aa00bd447014e0d8c77880e70e520a34149828312ce2b9c61680170ce61a9c02c4017814e1ca413a8ef1288e0d8c4b38ae70dfe1c8444587e706e20d5c1aa8377112a20444449137112221a45c480d51c6a246448d8c0f18522a34a9386c3283e04ec8d582050c42005c6b440e7a88e0d8c0738ae70e325e64a5d8ee3080619dc23b894481cf029ca2383071de239cc02c84730b060356bae8c212c662cc202cc6ff0e42222489b94472d8a19dc1498c2d00b21b0c6144069a88e038c788836300d2528457380e71de21bfc390839d111609d414982830fce162c1bb812b26220e741468c3b02ee30d2034ce7301e2511c1b180690e3252ec7718403176a19dc4a284770e5230aa034d5651eda01a43f98729055501a6078944706de0a4c1418ee301aa119411480691ee103c6a23802b00365e64ab28f6d1202355c8ce86730cee14ec16190c90dc2424a071cf1101c503b635896710e26511c74f86750ce6017c518889d109a111c6c440e381c603b407c8a01173635840788df509522b9c6168edf1bd103c61ce828d01e203d207cc0ed01f20a3439490f901ba1d1c14698db0e5202fc33b8edf089e2b9c9178b911ab22adc6cc40f9817e007444587e701f22ffc0d9958681f32ffc6168ef101f2005460740f98d821b0c35d8a7b1b4103d67788e7316d503c644587e717fe49ec077c275073903b66af8b9901d7039c6f98c2b1bce015451b8e0481cf30acc618de681c700743a480e71de203745ff80e304ea561c5b58889226e30b4607976b1851039e00e8749185601d46f340e5b29207fa071d7711859037614680750e51035e7048e0f1abe2e646d180c9845a273a063ce0f1c162e6cb1a8df4818b0314ab88bee818b34544c086990d62344c941888b11121f9c89b8d0716ba031413a8bef176a04fc87c8ce31a1a015468440c596ba26041bb812b0282342404f8bee817f3bc494140bb910a003a05bc0c5006a02dc05d8cd519ae02fc6388be3051a272c1ce955533e23362062c0b517c60b94b0f40bf803a02d205ec1c7237a4f7a05ac0b519aa02eeca48be2816b02d434d80b719ad02d633d8c9512ba336438180b719ae33744458889112a1fe489b87ef102202d463895e52a8a1b0436480bb006a5f0c949912b308207e4079825e81774e5c5f140b58cf602dc66b8cdd111244dc05a40b79d3e2f8a05accd9283e2f8c1ee8d651d4902be13a803a815719a4c6040a980722ed2051ce7b1dfd00d601a80a31b1900d601a803b2d520a342358c00806b00d40078d5d01463634a8c86a100ee320c43d8b7681473a7c604409f8c0a25d201ac0351b1a0e741468c08806b35743588035146261346c580a914b635fa01ac0353292302201ac6b1006a02a48b680a2806b00d46c680ab0d625a1c04f40ab806a67ac6c640359aba26ac2e485b1159e35fccad85530e5202ac9d08579029600d2055d43b19da656c39482750aa635744d580af2cda09ac0558361190602ce35098ae815f50eccad87291aba362c34f80b3050602ba059c553029605e405986f326ed02ce09497f50b3d02be67689ab1e86656c394827527a2054c64196191b1d02ae1b68153018e15f2054cd8b2cde1a746c684a51ab9028e1be8f9281431b04ad8409f894a35746bf8d8b09021a74861409d8e8a0df204bc5fb280d025603b8026812742844834081946e0202013c027154a11ccabb8a84804f009c5524081889e15ca013caa71566009c554870501262ac40408c9b0e3e222c4218b59053e2a12049c027154e2acc04e99e915465d6404b8aaf0fe62aa45598aab2f2a09c48f94027812623c404980272a82106a013c093004e23c455140279176009c1838a84804f024c5538ab3153e2a140118a6b224e2ab429480951556298c0138aa0812b253c30795f481272ac404f8093012a2acc37d8aa32ba2222c4218081154e4eb455581331ff2113c33b828d1521027e0498aa315661bec55691a70c12183ccd88aaa813b2a9c55481230e0a61dc5568093154614a48d38d5115622abc04bcaa50d462a8c554980b0ce62a9c22783f5155a22bc559405788de18049e7805700c1025655185b114ca656c5544093954a678c54240818d421a6c55195cf155d01e62aa93a280e71d7c1bb406d963a390c2df8e0480d701dc654405fafa219d202dcfed02fe408202ccc0f185a102cac0969507c618246128bff204a035202ac1c704b1014e8598fed204241fc84b81cb1e41014629e97dc809f12f4a184049827204dc63640459d9612c486d84a11d89) (q (ReplayFast.packedGroup 6 0x1eb4045891302da01dc1ce8911124e05c69d288e482db222c42d87e7011a024413a816d125a4e04493891f02e21d1c49c93cb125d05c630293852c7e24420b6c889226e247c01995130bfe652c360832f2826091cb78893882bb25449c0895880d30074006c91702ba00cc4f48069001a3592034c16d11161fe4034416d8066057405f89e882bb057448b836f12fa00cc044810b0ff605b453889c280d301dc0b6403380d200cc0b88916806705c401980bd80ee2442019c17902e201a41b7817f125e08b405e88b704a204dc046808b1e023f140198f4e817b05e40b8817f125e4e243d8880f045a02f44899487127102f605e817102f205fc49793890f564994a9f89150f62203c3d98879045a61e41b1841912360f7429489ad0ca216ac495417f817a05f6358919082f323940b8ce9f017905b64a3953f133905a603b895082c301dc4b8415f815226820a7c29530e502f649a80bd146e285205ec935121601a44f1808d0116291c0af938914aa07b409580890122023c0a78a27238a3b7451c85470aae299c05e928113621b0423a8876829f242c034808d0116057c0f6812b011202449c093a510c225ac3ff951d029e285453889b082bf01a404680910f5646e49c085e1126a289c2a6815f1472046c52a415f811a02449e58a6682bb01dc4a341539f1e24f2034cbcf126a01a45d38a1480d32f3c0ae8153179e291c0348a2701160234048938110c21ecc9d2890a829f54fc0ae4069979e299c0a9814f179e01a446f8aff12d6291c04680912796183c430885f0ffe2294a9f89b1014e2654383873b0d824e5c49a406980ee053c0a98bcf148e25ac533808d01224f2c43087b300d2242a0a9cbcf1216054c0aec07712d5054e49a815d02a6289a0aec08d01164e943d592652a7e26c41fe8a1482a728541fe8b26829f2f3c52a414980ee32420a3d38911d1046e0118e29238a3d1ccad84670266632c08d814b10ea40fc1104133a88e070c18080308263374c643412d88de55d204cc09909b904a64d482a8824f423c85484152031035e2c18a750c26035a091c55525750126536804916c204f45a14121824221d208ec077198d044eb2c81ef0289040e2ac855703860e7206bc60b178903260648a69151608b454b40c98462306459740a185462b6a030c0a12dc6028406483e307da05dc30985830c82018429481030b5605ac32586c110e21f9c3fc885b252e035c11f81132a261aec35c95b10c6a0b54667938f23ce07948658a191e3d044e42d87e703fe0eaca898cd11a6a60bc8f387170d2e3214095809e81af1b0406b95131b99035e36095132b62372a030c0a101920f8c1f681770756184c382864100c22284b7f873b0d82044c06b95b11b41044e360823f2a261aec16a8113038e4a5c43087ff271e32a4ad88ca68227343470299d31c05018605080c907c605dc3f3885b252e0184c17927b04ea43e40918d9880c3216c94b80a101920f8c0bb86130e0a044c03085af10de44dc39d86c1023a08fca898ca2823b544c6ce411387c60fb41d586410226035c6ce89bf028a2b840968de31b423664361858e819305dc309870524fa228445287e70ff2099443580c92d0227ac8cd8529023a044c03b8c8a82270eac11f8ca91946298c089411d934a07848f340c9a4fa229c40888a104ca1f9c0bb85a30b560b5c064823f023a048e6f68df314c6308208ed0f908e609d44fb927b194503266ce90031b3102860648123024e04740948d970a5216ac050816a8253520c08e41278246049c25281291c2a54d49c88dae8253048c09884a5025249f445388112a6a0b5c6d34129894a0fb41f18d1721f6369a091c1770252049c0ff81310246385a098c6130e0a168c09888711142583a098c84333ba467a094c177142e0eac3098641023a379c88f85ab13d6192c1f683e310e2347c6d887e710b61c5c11f92971966389cc1783191c2d048e09383ab3076048c94b885d111a04ccb4681fe8247184c0918e271de23ba2093c48d0d865bfc45088a3114a1fe4421885b111a21ac94b8133024e04a4713983b1c2d04a624686c32dfe22843fc8843114a21ac09388a71022184ca9a84a51b4e0f8c83c41278c26168c2a4858f0ade28ec326411d8c261c14094811d1bca1b0caea97eb1bce2f3c6cb411d825204741d586130e0a469c29481030b5627ac50881ff0c960fb41f188711a3a36bc3f38713047e32c418c982f1c2904760948127023904a65d18103171d049e30981c7252e4a0442d86c310e2379429481288247184c68c8d6707da67dc45188a5111a21ac09881331c4e048c09341338e0a16b4368871e82633784bb181298b56192a093c6410b0618d4252916d1c221024aa841238d461abc08ece251bc2040e2d5810282270a7435187f281eb000c74f8a8880072b4c00180951de21a8455a806125aa01dc5af8275004e16d493f409595a62a2403b811d0226222489b888b1086000c5658ad5118200ec091827515a25bfc01a80f50129048e0018acb15a65a34a3c8ac90b6a34c208ecac700c22b4c0898889226e2b54460811d159a04fc544411d95a6000c56585b10226222442591371116216c56a861b2d2a47cc3608ad10d7213349a48fa71591000e0018ac682272b549418ad280072b4c0018699141e1a840304003b2b62b2456a8ad32506) (ReplayFast.packedGroup 6 0x6ac08686fd1de21c9494181ad1c9e16f405f8e0c835f5e640e141adb29206ae08686fd1de24a0c6308ef10e4a4a0c62385bd0d5a30b20d4c1891fb50036006924a832700343c1418f801a1d320c5c00d0ef90626006874e830b00343a540c3801a030a0c1c00d0ea105fe006926882f30a240ca851d1fde22ca0b8d26523720c920b6cef31e1e15ea0b4c2b3225209bca6741618de60b1434a415d87be653a004c0090e15054e307861b1a59051e61f8b39022305041ba410b8e42222c3f3927b16ea02d46b940e597ea2ce4c578e83028209d40958c3f32ae1ca205fc28d007502f6b54846b1959029e62c80a71396381a05ac14106ee569493040a7891a029c73680b50d6267ac8c88e571cce14a405e8e6b09023a7c33991030a764b4c27484f10562558a05ed94918b102d60538e6d0d3a5a1c73540a798b2029c03b8cd3178a58cc722828d073902a609e8aec814f029c58f85c90b8a16cc7368e672a82395a053c0a71cda1ac4cf591911cae16ac73340a7949a16f42e185b11c8a399c72b839d1e8e02461418e34811f0d541b8408d811a3bdc84c408d8dae1b64848408ba4fe2fc2024c0491ee1022647b837680731c1caad4003811a01dc013803901ea022c13a80032fce66f43f5884715022c342c893e5163a2c5c54c855b16020a5c142985f1d121a2c092837a80072c04540803901ea000c5728077004e11cc8d48b1d038e02243f291b924ca4e3c16a8a990d7e29142668b2327962ca2044c077011609d401380390111022e045808d9646000c5728b01174e2a62045c677089e2a0403b8027007203d41a986411602562487c8cef1e962c32044d27b01e9000e59480890072000a044ca9900ee009c540806996de229cbb580e48073238454c8307160100cebb38caa801b00cc01c888b001a02fc49c80330072222c006810d0dfa0b8437f8ef10e4a02fc51e8eb5145616f435689fe801b003401980890072222c38087210d4224e44e589fe801b00cc00680890072222c380872125aa09d403488a107ce579436086d9272e4c3c05e408980d200fc489406980d226dc0b0808f006600344cc912b02161fea034c039111600cc0349283011a023c00680330df6556401c880b0db24a4a034c039111600cc006897925062284af2880b0db25d0201cc077007200cc0348275016a022404580bf021a0d8c51586ff294228f2045c06904ea029c04480330e520034209894a81131fe4006808d0112022c0a9894081170224034827500721fe4019953f12f21c0496a8720811301a413a80b5014e00e43fc8033017e043437f80892a7e26da044c9511d6a255a034c039006601a40448111130a1f9c045811101220224053803900661c0439086990152601c43b409192a258fc4c4408981220444053800d08260224538411180721f9c01980bf021a44b44b84091807200cc034c0690ff21f9c006808d012101a6034810c811702d43d68111011a022c0ae41118ace05b405340b5807202d2053c0a702e102d601992d5007602d413b89fe816b4a0c01940a780660e7413a807700721f9c01989112c7e0dc40888912812302447c7953f02f102464a0963f12f101a63fc87e7011a023c37483b506e2250201cc077007202444884039807202440348889226e1eb4006841300ee029c0a380b4814f0b9400684130066046c4ab89710dfe51ac1ee83e71aca24f201cc07701221fe4006808d011e00e2048c7f92a7e024448a80a7012201a40b4827521f105a63fc953f0ace1f9c1bb812b0309029e04887f92a7e2682048c06910b61f9c0b48189014e09d41bb837102561bb420e808d0122060a053c17f014d06260bf8169006601a439480330fce09d4b1f846f122659dc48d892b0b62590c0198ef10ce2022c799417f80d211cc03487e702fe09d41bb812b1fbe02243028efb0afd060e2f0892c82ff43e403441698fce01a45da827506ee0dc4095834f013e057e054961a80d31fe4044817100d2280c0af83071345057ea9f816880d3222489b806882bb25349d288fa80d30244046885b270205c43fc8033011201dc0af816d176a01a40ae813f12e1057e03b894d141254fc0af416d850a0a5c03b8089060e01a40b68901235238c49fc8d4682e3249c05e808d0f5a022c0b840a78e5200ca01cc94127be25c2006c0330072029c39086a10d360b84ca4891b007200cc05387210d360b8404488f9001a1c54bb7400d8066029c01c87212cf21a6c17095cf140e029c01c80330e46043400691350b5a169c46882f9001d029e01986fb014e05820bcc0771279029e01986fb0e0226640bc800d00661bec05389b682f30234047959704ea00cc37e817e82bb1fe43d6808d011654fc0bc406990b61fe4046809100d2060ca9f815c8307216c3fc89a32a7e01a20bfd58705c105769c089a680d30234048815c80730034034803882db1fe4046808f030624f47b08940807305b44449137011201dc0bf86c1007224f44b8810912820c1c4a6403982da222c0c187e701120c1c5da803904ea5a5cb0d41838ff254fc3f387ad00660234045897911ea58fc9d28275073a268a0bfc16d11161fe40c1888b0ff254fc3d6808d011605fc9d281ed02564e5c0c2c9a1013e268a0c1c077011a023c49e8971272e0edc4a0417fa72e23d20bcd3a511e905b604680331116))) (q (ReplayFast.packedGroup 6 0x7f40fb81b1018e06ec05380e500ee324c1f3822d2dea59ac1508cc31012333c89b86ab2bca1b04b1141bb814e06c40fb80c701ca1ac40dd803f182d06ee1a8822d07ce1b943f441b1836207e2063c1f70362039403b82011926373467e8dc92c6a06ec0b680c68403029c0fc8201007e315a100c02503fb00fc629402587ce08b401241f9807e2fd20fbc03f167106c60d88b39120a07da0d8c0e506c606c44e881e9182d06c60d88c53148207de1b181e8836307dc053836303f208b462b81b107ba0a845188c5483631c4c1b193f10e6606c41d141f786c607dc0fccefd03d107de03b8be1014e314c59c963502ee30fcb3b8c4883eb04dc09e8baa81cb0074072410b8f5e0262072c0e5179e315c5e780e51c4e2f3c0728d35178601dc66881eb014e1c1c08541eb8256050404f8e4282172f3c03b80e519a234d41a88a49060e361c1f6810b05aa1aec36095d306e5042e1f6894919a103960f580e5014e01dc085895b18de32e41338ba7016e16e418391eb1902222c1ac83ed0ff242544dc83ae8217039413381eb01ca0f5c0538ba702161a840a6846b002d042e37d9447060e07d413a810a83eb4a0c44587f90fce19dc01d83071fb2005c16a81ad03ea3c2c5a541f596c621ec69241eb81ca05b4c61811082db1a840b641118e5209d403b8cad315e3462072c07703ea03945f08bf5167230fc1a8965f02222a5461986a11eca005a072c0e5002e1a840f581ad17ea2ce41668c3e81cb03940a6846b1865039607281ea83eb01dc0fb80172cf207d45fa41f78d4207ac0638bf483eb031c5f0416dacf2005a0b1c603331505161f6838a82431f943f391371016309c39e40eb8816576cbb886c71009031634d99e480d703ac86c90cd00d61b6c0ff80c5212d03ae783808d03fe031615d800680d7391c361847e80b3385c6598ba532b235b200bc07700d62f3c0628059002e01ac07597511a2103ae02c8da1028a37c409080eb002e01ac5cb8141029e5504573414f87ce0d442a483730fca1fac56b88470add051609080eb00d6005c3a18059028a1bc437c87131dba344409583e7239a1f943f3913710161cfc20c860904363a020a2c06b27c6005a090c06b002e1d0ca9c80591c1903ae02c8ca7018b01ac1fa801780b203ac0628077002e329a075c0c5146201aa062c06b0242520c0628d9f16fa33d46d2812100d61c3cc3980eb1a8a018457b8ae71b3a156cb36917b00ee0db4092985f1b2d03ae06289bf181e29c46cb40c580ee03146558e0b02422e6c68a83511402104c035822d185a37a4c39830704ea05143f440c5824203ac03580c5029e2fba075c12100d603acc398275027e01dc5ec413fa3a21b54b32412180b201ac74f8c2881ff18040b6405980b203ae74f806a80b303ac61686c3185a01ac03b86b117b2016437291d081d701ac5e78c0e81d35dac5b788a6818f03bcc57406b818e0e1c02c80c700ee2f640758cab00d60074645406b98f201ac0718889226e0054bb586c10d22329a063c06b00ee031c0628701027e4b54390888b111222543fc913703ea03a461680f3896603ca074c06b00ee031c0628121027e4b54380872111161fe4444913703ea3a0c09587ef08262ed40a280e9305203fc10d8163036904fe13a828d17b230b4c5791d10db25992090c06b073a09d403b80c5051a2f64c5786993016307a063c06b00ee031438080c70e421c8c34c869b2ae2303c6148c1f2ae2511c7d382412ebe1844bae8715024221cca3a40c780ee031444587e7018e09d41468ba8818f222489b888b0ff21f9c0358077018a0e740fa80c71e8a3082063c06b073a1ca433b888b0fce031c5be963b0355031e227806b073a222489b888b10861fe4a2383d7176a2e9c063813f1fb20b54785951916da27546ac41f597b232ac0758c7913360422075d447060e3272035c06b173203ac6af8c2b13f60c1c6f341f3862206a20bfc2030b1a05fa0f7c293036507b613a80770117022c5ed41e38c96078c9a441ad8b7a06b20f5c07717c10436071888b0fce1ca413a810c83d30c1c0af41e7b15e2fc20f2c699141e1a847a441e38a4e2cea0f0c1412e6d077e1c1867283b75a7433941d98582194a086c10d17b5075e77180851eb9072ea908bda8303060408e81cb0465035e06b8a7515b22ef20e6c5f50b2d0356b1280d4831f511c53840c5818a31a208ece1d023a063c71c8c4d177228d41838463039a36020c7cc4d146a2492079d5e52a8a145c1f3835110221fb43ae8417083258fc8d180f303f2063a0e6c0551ca5072e1c28bb68357304c2ed81ab0d8636fa0d5c1ab0376010c0768dbc8357304c0dd8363008636f438989c90355010e6df81bb1e4a0f7402183632726304a021c1bb1b7e3c946a483ef182635240dd80e3111244dc44587f91b7e06ec7788077191e5dc413a87292bb62e040218353139204fc6db92af1e8106ee60981b91d3e36f20dccc13037236ec67c89c91b7e3cdc6a483071b4d06e6ca48c1283672bf439441ab87a60b943e6994d060e3a4c2f4410da4f63002081c61b2d2a181c89240e39de21c9494181ab01c6263408686fd0dfe397cae78e2081c7043477892830dfe06ac628810d0dfa3bc494186ff0356397c51f872501c6040cb468a51087106ae0d5995b03563ad47789283187506b62e1800e8357) (q (ReplayFast.packedGroup 6 0x44c88a409b8e62254c3a39080812f1ccc398944711ae3d4cb1281d5295a025a03fc05f0cea511c73d84df1caa59c41e489010535012600b80450e661cc402f86730cea511c03c939b08f627c435c86bf0be217dc72a962104262d1c93c8a290e2a1a3404f93f50ca601dc03f95f3160a258c024400b80221ccc398805f0ce619d4a2384610d5a59c4ab888f900161a94349868f0d761ae4157941309c6026a005d4470cea017cb468a0f0d5a59c4ab888f912021ccc39886cb014e1bdc5bf97f90152002ca1698de801701dc04182d103ba02140e9800b02b66032054ccfb0152020c0ee862b03a62772054c3d131bd029ea2386750ce6017c23086ad2ce223e448080770e621bcc46b8125157e05840e6859d141e1ccc265809fa29650ba04dd62503aa025e1e487d7105233ec2224045b09a027c04d96870e66025ca23805f2ce224046ab853b002e3a7c3a287310ce62be427288e7273602d405380ed059e596420480cb010e011204fc09b288e017cb3889011d3e01dc3a28733012e1cc433a82750ce623e4a7c8461016a03b4b4382cf3416036c19190f505a206f404280f5004e5964933409ba88e017cb3889010e8a1ccc04b87310ce6063405788f929f2118405a80ed0016026c38780fb2eee02a204dc74500be1ccc04b9671288e240439880af11f253e43398461016a03b4204818d0016027c74f8af9013604741678bed064656648548fa50b125e4a05ac7450e661cc41e496252cd20572057c18d288e017cb3889011d3e19cc00b96871a8e2be429d88e70ca6613404380cb1aaa5894167409fa88e017cb3889010e8a027cb438d471b5d02a612894ea814f1394a238c6a813f1ccc3a28731288e017cb3889010cf62be404dc4e309ca511c02f9671120219ec74f809b31721b3c1e4833301da2fac002409b8cf6001c35d9a0b2cd24512049c69d002d01b62e2801680d30f8c07595dc804b030404982e728250046012806902fa004462b406980220094072807700da1d0c0538bc31b9a33445248e27060e01a46c3406d821a004403a8e268023026c00880a901c6029c59c806f07ba0f8c6b28b74802302a4071801100da029c55b809f143a35cc1b181e9187d027e778809f002102a6778801100da03945c281ab013f21ec05a85bd04ea00ec00b409b802201b4072809b170a06e467e81411d061a64ab88c168137026c5fa801100da029c1a88b53028d026e05395a501360f9c1f1803f19d5026e03788ef0e4101be4448895226e2044b098f388023029c03b80e51926004463783e7018a035a008c07701ca324c4ad80a700222f841f18cad060e3202036c06f318601bc394828500da009457d8a0b01fd01be619806d20522a52036c02500ee0634036801700de026c22680570e51026e03780a90136597c708409b815207d4036806f2b4a005c04d8bab0b8202bca90409b815207d404f802500de01b40538017044a597cb3e8d2508d6038c89e888b01365842054c06d002e01dc05e409f81ca2e1403b8c93026e01b403780252b4a005c0c6803b04ea015ca9085c1035501be0368017004a0394037809f01521abc7708c10815302a4036809f00de005c01286af24761c4c5fa40a9815208940368017004a01bc90880a700ee59f41f380c681532ce404fc06d002e01bc357957080df315c0e0806d821a01bc036828d18ad01b6086806f00da43e4713406f822201bc09b806d0b925694077952080df01dc0868cd100da01bc095807717c2027c133406f80ee04440728c93044a043466895a50b921c8c44a881111161eb4590806f33c2029a037c1bd00ee320405380e500ee324cad28723112a204420c83dd2bf631bca658be080db04440868077031a03943e9806d1926334465c82252b4a1724a9d8723014e222c4498f992bf61eb43ce8b21034607ec08a9809039d01b60c6811100ee1f4c0728165089e01b4ad285c9014e47acc13888b108627540d58d73044a029c8f58895102210641ee8fbb1a4a222c3d68b21037a532c61f406d82ca113c0c6811100ee1f4c0ad810d091a03946e6806d1c860894b2b80a932b227541a883570f3221240d187b3164207ec0e787a50f2201bc0b94165821a0594abb8c5682cb17240c6811100ee1f4cad2838f2a410446086811117860e741468b38822304345e180770b922d3c0fa95c5175501be2df80a90f3204dc0d3806f03460694a3d945b2c8e05940b3884906aa1eccce681cf0f4a060c23e8f80821b1ac48c88024818f0a846674025814e06c401280e5018e353403b8c93170a01846e081770e923734b1a81ab00ee656c0b680dd021a04420bbc0e5004a3a7c60b4025814e009403b8b4f018e32040d8822d07c60a8406bcccf32922f82012c1b1018e03940128b75014e05dc5e181bb081267ac1f180d70c6a42c20ddc0c7036200940bb80ed178505de06381b1004a2dd405383e3018a2f040bb85c30b72005cb468baa82ef0f8c84a8c4b0daa3ef2012c0a7045a06ec0f58d87180e0094b1a817719d635cc75a8d7c83d70d4c1f193ed0fd209d496a89c518ae07ac71341bb845a06ec1a983e301d24fb43f4814104ea61cc72090f91c4906ee74f8c06836301dc05b80e5018e00d46e48bbf014e06c469980e9156e398c07187172d3639920d8c0a716de229caf286c10d760b5436a87f6818f) (ReplayFast.packedGroup 6 0x9d4a23804d0df6014401b8b95331605540088a91250d00de37d80b7006e469c008860919c9014630185ff00d600dc008404d80660a3403b8be8804b00cc1468024805304f40df9520804b005c3508019004a00cc13a8077005206ac0288c9717ad00a600c80250e4a222c3f380770052311c54d8be90e4e2fea024c44f008900a600c80250e4a00cc13a8889226e01dc00b802900922fcc5e9808d027a2a1a024d8af09661a9c5f240298df60064012803304ea01dc0248f8507ce6254ba6934f005101265f98bd31dde2a1a014d0970e4a105403740258e3a006486a8016803300cc0488019051a0b14c058501014d00660198283006602440268019004a511c63e4025805e00a471a4019812200cc300940f153a0414335803301220b04300940f153a02a400c804d0506162c08294c100ee02d414682c501965fb40ef80252e9a033477182750e660f2446a90e30232264c7be808a804b0f6c167802500921cda054c747085e529490f409180ee024405480b50066180405684791ea902d6ab08290815b00cc02e80a9015a02d49e980c0816b511c3008269144902b602e8033015e024403b80ad04ea04ac49886f9039502be1468032815b0174048803300ee005c2e48027015a09d414681e6815b1a8400b40a980660a3402e850100ba029e0f68032812340a4048853b0066029c338809f8ca6005a048c033013e511c04840a7813e00cc05386010af227dc2ab9447018209a471a40a78066005c29d828d145e505204fc293006502361bb96830fda172444a9283158101162de88ad19d100ce00b807725aa0e74394944700660c1c022808d0b7a06b494186033316222444a81b9226e2fcc0798bdc808b1ca4a23867503660e7433b846511ae026c008830725aa113c392888b1112224c44a884310b644dc43588111ff22fcc623804502f6003c0b181aa81371fccca5951305d624047694033a5aa0e7433b844f0066027c392888b0ff2210c04280111ff22fcc04d8c46810b19d40428728813f19d43948085002e0e742de803325aa0044046928311161fe45f9809b966a007c601408d802e16f46234033802e01dc96a839d0e5219dc23281b30cea511c0468011013616f40d68ba70372456c04f80330fc234ac44b8d7a813f4b54037928281371ca4a238675036619dc232839d011a004400b807725aa113c392888b0ff2210c7fc80dd0e663f6416a8097113e003c5d381b922b601ba04bccc1176657e46bd408d8fe6652ca8982e30d1200c44808903024a617a042c6a70fe5020e2ff801080f31ba437d870106e231d2035c1ad0e4a222c3f38be32c7e02ec5b2404597e62f744918c47008a3e2a02dc6fb0e3e222489b94472786158c2b090170fe5014e081801080a31bec3808d04808b183c905860f303646cc65b93d907e60fc4c33852b0326030c41a924325ca4f2c2ee854f09a5002ec9e821728e90016008800b0ce601442378461008a1ccc398805f0cea511c00286bb04d2233402983c905de01ac3a4808700f2032c195805b05a212f4042800707b2189c58a815b0105016e02f944711ba0dfc02d86271e69021e31581d30399020e53f8f7080d7001435d86750e6619cc028846104d2017c02983c905de025c35c84e3008a1cc4a238747085e41dc041977311c6682c339846f05a2021403584b481071aec33a867308c209a402f83c905de10bca2388cd039a3cd408f807929121da203cc6bb00f219d2029c0510cea001435d832d00a601e64e5941280a719cc02884610cea001435d82690d72138ca23832d008a1ccc398805f01aa235c41480e100a60fe42139a0b0105014e398826901aa0cb4399882901c21d2432b939e800b1cc402f9447000a59c448098b915f10016339805108de118404b80450e661cc402f8675288e0a24b38957111f224041e4884d214202b416780db06460ccc168808500f2014c38d8a1b0be643d432d8cfb16322c5400297772271014e022805105a202140008673288e017cb38890108de1cc41cf801d13ce5f4c4ee865b00a62c6458a8db50d02049a03cd44711f201dc237976f02b601e4743811f0b3d01e65a48a4280b7017c33a944713060a1c46e896f11fe41c4b5d4051ace2025c03c80510e62017c33988e715f1014604b80790ce61cc4015919d00a217c446785f280a300ac00b80970e6619d402d9a0b056e5e64329914b00a1016ea23805f005a19cc04b919d013600ac398805b27d20a2436782d1010e036c71a81d10c79016eab8809b0ce6025c8ce802d005601e400b804500be511c35c85ed00b61ccc72c862718ee4f4c49880070e3607fc08e8ef10b62434a02dc6bb288e19d4339919d002e1cc429d8749003a027c329800729822a7416081ff002e12d404685c900b6402a04fc02d005607444c5871b0c7a5dcc0ba88ec8137138c1de409780be19d4a2384df2a26652c134890116d23c9a005c01100166524024c73300fe0124c0387310cea511c77180970e2a5ddc9d040978e6601fc02480790e62511c33a98071dc6026c02f879f2ce2025c4678e54813719d402f873300fe0124c03879f2ce2511c77180971caa138c03c80450e62026cbbb857a81371ccc39881cd013e005c04d80a70e925dcc0ec842e814f1cc40e680170e6633ec63b865b27a6194c04389ed2c96032ca0980531632)))) (q (q (ReplayFast.packedGroup 6 0xbc01480bd1f6500be01485bd002e5b8c2dc8025186900a60148387006609d493f801e805b511c757402980523bc45f98029029a113c0128ef1005a1fac3f68847112a407c2dc8bf6805b00a496a8275029a113c778801f00ee01e41b883770dda050474c80291de200942dc8b6480530094016802f01c6222c4219447005200ec3948677002e38c422785bd006d00a6016802f01c6222c42187e7004a007c13a802901f25aa422783710dda2b0c2b6402984ea00b401780e31116210c3f3801f002e16f4014844f2a5d00a600f802d005e011437d8275002e16f4a908143026a038c445802910861f9c444867303be076c15c80012a5e018c2b4845104c206240d4876301720c440388eac808b00bc071888b10861f9c012801f288e07bc022827505060dc4376834f12ce2ff42b6844f2d52077c3ca8016808b511c012802f01c6222c421871d00761ca433b80172dba113c7188037808a030c06a402f988e00940078c2f288e007405396e303de304c1f18017035a032c13a86770cea38c444f8c0301360042016cbf3006609d4012801f165a0504b1a83772bb234f2012c01f004a00dc016801d006609d4017804d2506222c3f3837702822cb2017c02d003a00cc13a9447006e1bec012801f005e0534777927f0b7a005cb71846101762a3a017c02d003a00cc13a98af003d00b601b801f009a4a0c44587e7005a0e1cb1f8275006500b601b804d2506222c3f38025003e01bc0168011005e00ec33b8049002d00be01781ef288e09d4141837106ee0d3c1aa83570286259c61896e3002e0114228844f0ce6077c0ed82b9092a11c40f98000805f2fc4b7180170b7a0142016c06f006e0134941888b0fce07bca23801f00ee17ec03f8609005a01a401982751dc65894039402d805e00b406c40698bf600dc02681ef288e007c47180571ce61fcc3948ee300d25894602407f80de00dc026928311161f9c012801f2b021b04a89872904ea0ddc0a095810d825efcaea8b2d03de511c471808a80df007c01b804d2506222c42180251d462cb400f8037009a4a0c4458843004a3a8c739806f00221fcc599406f8c36575459e404d8d42005cb71891c806f00dc00b8025009a4b5433b808500b7113c0228010809b30ec0f7804d0022005c3508045089e077c3ca404d809a1fcc39986a700fd00deb718c3a804b311c01b81ab004a058c6174025806e06ac068803304ea01dc37d801f00e61fb444a8721004a079461740258df6007c03b803703560344019827500e61fb444a8721029a21343a380bd004a088c12484e9149d00dea238037019609d4394805b0cee38c40f7806f12ce561c05e801723d6222442587f30022310c8f98c3c8197016c8f5888b0fce007ccd483710dd60d3c05e801703de511c601805312ce39cc61e8a571885016e00f803304ea49fc5f94037806e016c00b80bdadc630ba02dc1ef288e17242d88bf300b609d439486771c6201bc4b38c3c80df3bc400f980319ee0b54aee8c0280b7038c44587e703de511c00f927b06e20d3c61e8967015a014c07a4037803e0e1c1f3803304ea02f2019c03b0065007e0658077003e02fc146994901ba02bc39498db011e00dc57e801d04fe55dc3f98e310022259c06b4037807e007e00f801d01c6032c03b890d17ae01bc1f18bd506c600dc029c2eb300500de03b8bdd2dc6005c0f7944701c6222489b888b10b6032c01b89670c0639cc5ef8f2f00a5007e48681ef288e032c03b96e3002e00cc35082832506222c44a87f910222f745e98b2b0b7a00dc0bd860300b62f5c008998b003e2f52065c1ef00ee25cc07080e311162fa442180bf051a55dc13f80170e52113c71891010195038603b8be9015f02fc05740d7911244dc445885b0206015c63f83e300dd0356674856d0022151c6ab40cb998246846654073ac7e49ec03940c7af32511c0188b8701325c2a062c10b0d71030ea4f8010818366c400840bd8df658fc09098ae817709240eb408785c6652a00dc01b09be240404380cf014a135a053cef11e4a568c36080a6816b17c400840b392f60042056cd2f12cd02a61c380b11b65029ea8980108123169400b408f81c600ca046cd01098a005a02bc0571d3e305202bcda9011a371402b8add139a3382046c07719222e0c04680171b8a06ac4ef9632811b371405f8c14811739cc08e40579706063438e80571b6a371c8f5888b0fce06ac09c88430ade1bb41b9814880af2e0c02b816d1b86171c0454057970605b402b808b8e4a022c4454057831a17241ce801700ee015a045cdc70fce305403b8c91026e0ddcaed8275176a352a035ccc9026e2eea032c36302bd01468698051058a00ca028c0170066434c3388794809b511c8e3994b02aa0eec134890130bd009600c803304ea01dc00b80250b9216f453280b31579009600b86a1004a0064019827500ee005c02680510e4a222c3f3927b051a01ac04583cf172a019493f8abc811749fc67340658e4a222c3f39683025e04ec449886b112220ac00785290ca2066c25c84b700ca10f422d8815011e0612035c72511161f9c03c9661315e2a1a028c2750e4a222c3f380510df601acb30927f1a2d01ae13a927f157501466908e192be22c0a026c033051a243403b803300320a345ee803305060a4c00b8077003200941468725004e) (q (ReplayFast.packedGroup 6 0x34430187470e6e0f3c0168bcf00d6000c005812b02421f943f78043004201a4081802f2c8e1c347d3808e80d344dc09180688043002c30187470e6e0f3c01093af026d008609e802082471fbc09096470e1a0174047406980d240e406e4045808a00b65e7874707ae00b48a180b8805b01dc5e7801b005a002c09191e706ee09d4a6d8ba700b5048e03b801b07ae002c3a387e50fd649943d8918d174e030c0918165807e016a091cdcf086a47fa035c02d179e1d1c035860302464e34217821b049619640b181c501ce04f40058137815a60ac028412b82420dca091c21900d603440b184cf0821039e03b801a80d72f3c0778747210e19548c6402d979e0d1407787470c0601ac1219899179e01ac121802d06960d1403b80031f4e56d435384c702b62c1412b8e8480d7511c01680e7127501165e780ee805b0d145e7802d01de040c049958908d648cc89e402d868600b430080450c020d2c3a38b5f03b61ae42168fef0cd501169f48195143d00b65e78103068601dc00580d1214a056c8948f7500021acc1638e7d1ed605cc3418f6f032a3dda005cbcf001601dc0768f5f0209008605380b48017002cc9e8137179e000c09591c500ee01ac0b286010af600b402290d0801704ac09b8bcf238a180400580030246092c12185811dba095c37880211d19048e0958bcf0016000c3a38180801747146ee8edd0016048a022c06b0c3601120c0c6010b0219ac33287a7310653aa09bc12b279d01160228137006505ae0af816a82ff5d341ef854282f711bc5374177805a03142bd402b827a020c8a38149016a00acc4340258e32009200bc499002d05d624b801682e7126c00b416f895a005a0b6c49d002d05a62df801682cf14a400b41658b66005a0b0c481002d057e2d5801682ab16dc00b414d8ba61592008c5f3002105262fb8010828f17e4008413d89be004209dc4e3002104e62728010826b074c00841318bc60042086c631002103f6319801081f7189c00840e383aa004206cc5610021031e2b18010818b17f400840c38bf60042053c55b0021028e19881688137511c0f440978b4634ea04ad447060d021e2d1816a80535dac02c401b81c603ec06183072b0a01140438029003602da014c0110136174c07180fb0186021c05b8029174e043405383e3081a036408d8095018a4e0426686b90d7e1b0416a80392ab2025c381979902061a9c05140c587c6218442f87ff114a4f7cbf082d50dd251aa00dc60309be1fcc26d86a90035021e07d80e3060e026c0149585018a018400880d90bfe137c04387f31202346c97040c5818e025c014803f0136018406c8eb5018a0252063c029007e2bdc04d40c58136183c32085d30052043407e8af700c2000c04b80d901865614bcc87f11fd60314a1f9217018d006e043801b006104be056822d0101023e031808f07da0122094d7dd030104861a983510099047e3fc87e724f62d5c98a411395ee0122088c0b900e2032c57b805a80b365240814015802a0162035c01500d5000e00a8002821b0054098410b802a04a2082c015036d040e00a81fe81ff00540c840fb802a2f9a07cc0151c0103d600a83a481e7005488f40ef802a30e2076c0152fcd03ae00a816e81cb0054b9d40e3802a25b2070c0151c75037600a8d8281b3005466440d7802a354a06ac0151c2d032e00a8d1e8187005465940bf802a387a05ec0151b6102ee00a8e2a817300545d240af802a2f22056c015167d029e00a8c98813700546434097802a31ca04ac015197d023e00a8d28811700546224085802a316a040c015183501fe00a8c6280f3005449b4071802a38ca037c0151b2901a600a8e6080c70054728405b802a35b2028c0151815013600a8cf0809300546bc4045802a337a021c01517f100ee00a8b8a806f00545bc4033802a2f42017c015189d00a600a8b54803f00545dd40199762005600a801f0032005402e8029003e005c394853b005e19c413d402f805e007c014853b002e400477890cc8053038c44587e7005e005403b80290e5224845ed827505060a4c1bb8e35249e2a3a017c02904cd00b62aa80108053017400a402586c61bda00fcb5f002b0094057801d004a00b405f8017005e1724146808f112a2044449879d112221a444587e7015e0e1c96a9949003e06ac0198011002a519c1b986eb06ae00a46bd8b711aee46ac11298912baa28340d183e90c3a05fa014c03f00490056016802f004a02bcca4828d0052007c03b83e11e2e04dc00a8bb516e100ce012828d146e1ca2017c025017e0a3404792d5015e6524014801f0e3a00b45878b0b14ee1b0c01f801d012a2adc021402d804a02fc146808f1116210c3948017005201dc2de80812aed00a6012828d01ba02bc39498db005234bc7684029804a02fc146802925aa007c00b888501ba636c39480af329200b45de811d2baa1824754805b2aed00b6012828d017e023c44588430052005c2de829f233d00a601280af003a00a4012828d011e222c3fc80dd0e661ca403b802d007e55dc51b80111fb20b5404b402d8356009406e8733051a1ca496a80af0df600b479287590d820cdc35c957709de0c2a016c1ab07c600a4012828d011e222489b8bb5004a037414698db0e5202bcca48afd1aee5754abb827f005a5dec71880ac805302fc012c71d004a) (ReplayFast.packedGroup 6 0xac03880d50006002ca23802f017e005433b8275052e0a54029801b00b60d4c93d87e50fd61fbc43580230c96194430a8617003e070cbcc80b9006e03ec065822b1e2a51740a24023a88e19dc14b805300b609d414a801b24f61f9489b80710da6042406597990386007e09c970a802b113c0158003288e007c14b829500a6005200fc03b005600bc05f80a70006008c0168071176a016c01c89cb274e5244ab78309019602f400f94288073016c0538071028e06f49b3803927ae032a01dc02b000601c43618058805f00ac03880d500161524309802f089e15b404b88430da63c4a017c00b0006035433b8275052a006c07d8088805b00ac03880d50006002c320802d017e00bc35c8caf0d8200ea017c0bf00e2190409d863d01b600bccaa90a50077021c04b99dd01e500be03882e500b6018405c402d8c1200ac001800b0c82511c011810d01fa00b409881390e6e1d241a0802f05aa0b9402d80e700e200de07d836f002a252422783ed0cee06bc065402f80e245bc13a8297052a070c029801b2f32016c93d80cb0ba21f92016c003329232ba015c00300161904a239585004a00ac010c083027a1ae435f8021015600c40638125016a1bdc291803d0e2a558a015c00300ee006c04a800b005600b4024812111d601ba016c0770036002c01680370ff61ff442f806b0c1e00bc0e383b100c500be42291af000601dc00d8095003200bc7fc4037801600ac01696a10006009403b801b2b0a025401b8099007600640708dcf2f32023a01dc00b005600b403b801b0a965bbc019817103c100de005802b005a01dc00d86bf05aa4e3c0e380190a965bbc019402d8056000c03b801b012a002c26686bf05aa00b43fe87eb271e071c2ec80192e0200be227867704ea00a2016c02b0006002c423886b0c96183c2ea9577089e15b4031402b80165b8c0b34029a4f604841bb4025808a1ccc03a400381ce002c32080ef2dc603147d98003020601fc7268d51005e182430780c08007000c00e804306a2002c32080ef2dc63ecc1b7808b2b6a113c08296568007022c00580030dc201dc00d808101de02b40158ff5005d000e07380810116002c0128051000604bc07c802f295e107a012c081001604bc07c8348803f02f43ff88a70051002ea23801f00160f5c03b801b004a02545ca803b001d009600f800b005a02ea005c01f01de021404588a90c06002ccc5801b0056014400d80ef011602b40178549305e01543f5813d108e67d4048856e803f007c03f801f01de039c07c808b005600bc0128081029e39cc021402b815a000c0288055014e00aa012c01f010a039c056808102060094001805101d201fa012c10301de03c4017807f0e121b0cab184cd027a583430d95e2803f039ca238025006e01e400f803b815e00d601a809b00aa020a01bc02500e2016c05c80650179007ea238025014a01e4301958506de013401b803b01d600cc1a98045051a5b9c33b80c30062113c35c86bf15be1b0416a80ed2efe182430d822f003d030e1f195890cee4e9c08f830b1016041a022d005050a0b8c022404d8a9656140129447013601bc06b80cf12ee1aec35f9955099a1364061803103864014ac4844f274e07246798305009a0534c2591528187050406c95c10185033ea23809b0282152cac282e3019e133404c80d904ea19dc22785710392034442040d986ee04fc3f280d1809a46e4bcc960d01b9033e17194470136561435c86c1015600c414f80c38282152c2b881c91082212402691370fda5e641b980dd0dd25a2a055c46505ee5b9a052c6032b0a04f44f886b90d7e0b8c01080a53322036401840a58c06031c09a80b5019e02943cd409bab0a60bc02a87e5027a499435f82d505c64e3c0de802180420524063803080f3009403181ab00320124032c0e900b1014e04d994d0272235a012c0e706de02540328025012a01c2012c01b07a60b9404a86bb01a202f4360827523a2032a001c04101ce03e403c800306c603bca5d80250a8e02ac1bb82750cee014c5c340abaf32010404580790fd6211c2b8844f1dc619da001c0e70082000c056808b008601fc040963b07ce1f943f391371016584caf240038186010403f810b000603bc060813d010603f408692e30d7e32bc38a80aa8217022c07781632dc602147d980c511d503ee06a81410171030e073804101f1000e06180fb0f82000a016cf5f005903160b38084808b0c2427786be8083011433a80412a2e0a3409b40a3833e4322022c04127420104022867127a10116cf580412a2e03bc02091c52a2e67ac05d80c5025609f40884041b2b667ac077828d32b60104099880c808367ac0c28041023603ba020d9eb02660614096853b01e6042c0b9934b08ce052c0a8874900ee5184095944700621cdc2cf8a93195e01141b482eb008203f405183cc82170944085901a830b67ac0958183938203ba0c0cfab219206640cb8ebb2312406a099d0f90266008c09b4133830211cc23c811708ce04cccf5818108e603ba0c0d34b02e705cc302813682e715dcabb412d825a017409bd9eb01dd04ae788995b1d6a03ba091c9cb02a9048601b81410091034633b830906060d1c9bc406ba692177c0e3801880d301bc01a95a90091011601882eb0d761afc290833a8043036409c8148800701dc5e7801b008a))) (q (ReplayFast.packedGroup 6 0x54026800300521bcc0198733005a00441e393f5007e0f1400e97e52ce2673c339844f00a219d437c8035065e05e402482891c6e2594000800b2e92001400681b5023224a403d8017024e00c40178023003e3cfa006c18d006600142818001009a4fd402f8731297a462415880170096258c882906f1f6e427c7c08205063a03dc00640178002013401a8175002e258c88c81531a41008600a8675006a008402a802b0202002a010c015009a000c01486f300661ccc0168011078e4fd4b38801d339e19cc02886750042033401297490d7206d408c895e80430054026800300521bcc0198733005a00441e393f52ce20074ce78051006a18f400480432db2150a004c04d0cea00d4000800b058200840ba801712c60022010c04d006a049c01880232212258c883910520de19fc010402382be05bcc118026802300b400a80290de600cc399804d0006004410a93f5006d004600a8033005219d4026801d006a000c011800b0ce600e412b818d00020144023804525f2015c39986f3005a59c4ce7805f0de21cc401e8011079600dcc9481f10d72111c4af833b09de043c02084b5009705bc861404182ea005c28390751f82264488d9119063e16340c5403dafca01dc9f98041007a06d408c89292acd00fe00a8033003a0134b38800300521bcc399802d339e19cc01a83c7007e4fd40008179043e04a201fc03f02de05d4870403fa1e2005c86e403b9daa0184027402d800600b400a805f0ce659c401a803b16be1f240bd8001007e014a01dc003005a0054019867300a219d4b38804d003a001442682cf088e012c06f833b00025b8c029803b00b642fa029d0a902ea42ba01fc05d007e348201dc05302aa00ea00fc60b0c36007a011c02302fd0186011971080073c44001405d804602a202dc0231f3d016601180d280af008c0ae405580460562029c09d0005014674f8002809b613400140498046358a023c023269d011601183de8087008c1af404180460de201fc023016100f60118a048077008c8ad403980465d3201bc023144500d68c8800280671cbc00140318046015a017c023035500b601184088057008c12940298e5a000a013c02319fd00960118f188033008c128400f8052000a000c00300460094cf4802b04a2000c012800130f2003a000c003005e00048658025005a01f4cf494f90056006403b802702ee038c0ab400f804600ac007965907ed00be001800121960094cf494f90056006405980268003000c011901b005e00b401299e929f21ad40158019001e4334ca7863d215a07c410982171fce3eac08a80312cb20eac0e787a50712000415d86df212100c60019879004900be001802530f2008c001802533d253e435a802b219a003c1ef90ad0efe61a4c3690cb0a4642f4867867d2b62034a016c75b0049009e001802300ee003c0158027004a67a4a7c825102b6406c7b786e7014261a4309957a8057000c01280298d6a472a012c003219242f40b686b121990076b4380028033003c00c801c801f00a4015800f030245c2007c003005600940209541219205a4036800e804b009480d80291d7652dc0518f6e804b00a40128eba8057000c0148ebb031a53e4015802d1f560664864402d80063c444fe402b80523aec012901a8053000c03b8029203606348648197033a3eac7b7811730e2010478881868053000c0118029031a00acc37987504160e7c15f94768057000c0148387031a67a44278a9d29820afc16390411e36000421090908053000c080818d00565504cf489fd306600a47d5402b804606341284029871a3dba012c1a12191007e03b80b71796009400f8a5918ba38b404a8034804b000c0208e5b2d0e1ac473881610126430a00fc025003e00ac0148023001e06ac11696f5005a057c9e4915b1a2e063c5f9402d801e008c0d596f5000623c468b4029804a00ac0078029003e008c0af81ab045a059c033915b007e311a014c9cb188d007e00197510046000c01281ab001e08b400f98790052057c0b3806707ba35946234029803e003c0128d7b000661e40af816716364fc43588004803f008c00181ab001e0094c3c8167003d00960018029004a3c4469140298052009471e40298052003c015c17d000500a6011800303560f9c116966b0542202489b95e50d820094ad8811c804b67ac0014023979e000a00cc0192f162c9200cc61b0031008608e8d390c26350200dc003179e032200cc60f16250056358800380ee0084ca480150006006400d8103004a008ca0f88a7017a2dbc05c4025804200640b240238032000c00a83e30179000e0108003318601c2010c01901dd007e0af816b0daa098a00ec0472195006602e8002802b000c02e801d0305002e04f86710119000ea23800b0c82000c00a801f012a01dc012801b0042006407a956501ca0a04ac4817104ea1f940144019a88e002c3208003003e009401080770036561404a8015004600c4bcc80192b1213ec13a84cd00e61f948dc806900d6183c3228063136600ca00cc6412dba0554b6881130031008e232957680435614010401f802a000c005812301a90056001800b0056035403880150c1e007c2278ff9108244dcca480fe803f01c4307867704ea0a5400d801f00b6653405c84cd21f9007e8fe927b02861f943f591b9108e21ac0f18ff8802b) (q (ReplayFast.packedGroup 2 0x14507803b001e00640018015000a007401a80510ce6283c01d800f0002001c024801b13c1001e001801500521bcc0198733005a001400e803500a219cc507803b001e59c4ce7800700b2004a002c015006659c400e800300521bcc399802d339e013401a8011078e4fd40028021043e20a41038008800b) (ReplayFast.packedGroup 0 0x1d002a000c01a80510ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41637 : (runProg 6 (evenMask 217) (s41637,get4 s41637 0) p41637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R Z7392 u108 108),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R Z4512 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R (R Z5224 u22 22) u38 38),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z5680,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z185,Z3833,(R Z7656 u108 108),Z185⟩,⟨(R u84 Z892 84),(R Z4749 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,Z5332,Z1773,Z1773⟩,⟨Z2623,Z6742,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z365 71),(R Z4086 u78 78),(R Z7824 u99 99),(R u71 Z365 71)⟩,⟨Z1119,(R Z4857 u38 38),Z1119,Z1119⟩,⟨(R Z1976 u118 118),Z5438,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3022 57),(R (R Z6936 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,Z4324,Z538,Z538⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4981 u78 78),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5554,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3388,(R (R Z7154 u99 99) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7451 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z764,Z4564,Z764,Z764⟩,⟨Z1634,(R Z5248 u22 22),Z1634,Z1634⟩,⟨Z2418,(R (R Z5724 u38 38) u127 127),Z2418,Z2418⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3882,(R Z7719 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z935,Z4786,Z935,Z935⟩,⟨Z1828,Z5354,Z1828,Z1828⟩,⟨(R u56 Z2683 56),(R Z6799 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4212 u22 22) u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),Z4884,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R (R Z5463 u38 38) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6999 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4379 u38 38),Z564,Z564⟩,⟨(R Z1389 u92 92),(R (R Z5005 u38 38) u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2241 u99 99),Z5593,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,(R (R Z7238 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7526 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z791,Z4624,Z791,Z791⟩,⟨(R u1 Z1669 1),(R Z5270 u22 22),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2454,Z5763,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3996,(R (R (R Z7751 u28 28) u92 92) u99 99),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R Z4812 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1863,(R Z5381 u127 127),Z1863,Z1863⟩,⟨Z2825,(R (R Z6846 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z459,Z4259,Z459,Z459⟩,⟨Z1210,(R (R (R Z4936 u22 22) u78 78) u127 127),Z1210,Z1210⟩,⟨(R Z2080 u120 120),(R Z5502 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7055,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z603,(R Z4426 u38 38),Z603,Z603⟩,⟨Z1487,(R Z5031 u78 78),Z1487,Z1487⟩,⟨Z2258,Z5617,Z2258,Z2258⟩,⟨Z3491,(R Z7288 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R (R Z7595 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z825 1),(R Z4706 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1741 114),(R (R Z5306 u22 22) u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2501 u108 108),(R Z5816 u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z333 71),Z4044,(R Z7780 u99 99),(R u71 Z333 71)⟩,⟨Z1054,Z4831,Z1054,Z1054⟩,⟨(R u117 Z1909 117),Z5418,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6879 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R Z492 u78 78),Z4288,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1271 121),(R Z4956 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5531 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7114 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z653,Z4462,Z653,Z653⟩,⟨Z1556,(R Z5200 u22 22),Z1556,Z1556⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5655 u38 38),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,(R (R Z7353 u28 28) u92 92),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7418,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4523 u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u127 127),(R Z5228 u22 22),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2401,Z5691,Z2401,Z2401⟩⟩,⟨⟨Z194,Z3858,(R Z7682 u108 108),Z194⟩,⟨(R u84 Z901 84),(R Z4770 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1790,(R Z5339 u127 127),Z1790,Z1790⟩,⟨Z2644,Z6748,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z369 71),(R Z4114 u78 78),(R (R Z7829 u99 99) u108 108),(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z4861,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z5444,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R (R Z6961 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z544,Z4331,Z544,Z544⟩,⟨Z1358,(R Z4986 u78 78),Z1358,Z1358⟩,⟨Z2198,(R Z5565 u127 127),Z2198,Z2198⟩,⟨Z3415,(R Z7167 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R (R Z7470 u99 99) u108 108),(R u65 Z30 65)⟩,⟨Z772,(R Z4586 u127 127),Z772,Z772⟩,⟨Z1642,(R Z5253 u22 22),Z1642,Z1642⟩,⟨Z2429,(R (R Z5731 u38 38) u127 127),Z2429,Z2429⟩⟩,⟨⟨(R Z294 u78 78),Z3895,(R (R (R Z7734 u28 28) u92 92) u99 99),(R Z294 u78 78)⟩,⟨(R u84 Z944 84),Z4790,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1832,Z5361,Z1832,Z1832⟩,⟨Z2700,(R Z6814 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z436,(R Z4218 u22 22),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z4903 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z5471,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7018 u99 99) u108 108),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z573,Z4394,Z573,Z573⟩,⟨Z1393,(R Z5012 u78 78),Z1393,Z1393⟩,⟨Z2246,(R Z5599 u38 38),Z2246,Z2246⟩,⟨Z3447,(R (R Z7251 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R Z7553 u108 108),(R u65 Z62 65)⟩,⟨Z803,Z4644,Z803,Z803⟩,⟨(R u65 Z1694 65),(R Z5277 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5772,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z320 71),Z4003,(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z320 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4816,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5388,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2842,Z6853,Z2842,Z2842⟩⟩,⟨⟨Z469,Z4266,Z469,Z469⟩,⟨Z1222,(R Z4940 u78 78),Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5511,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7064 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,Z4432,Z615,Z615⟩,⟨(R Z1497 u125 125),(R Z5040 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2262,Z5625,Z2262,Z2262⟩,⟨Z3501,(R Z7300 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R Z7601 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z4734 u22 22) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5315,Z1749,Z1749⟩,⟨(R Z2505 u108 108),Z5830,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4059 u78 78),Z7788,(R u7 Z337 7)⟩,⟨(R u117 Z1064 117),(R Z4838 u38 38),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5422,Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4306,Z503,Z503⟩,⟨(R u121 Z1279 121),(R (R Z4965 u78 78) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z5535 u38 38),Z2145,Z2145⟩,⟨Z3357,(R (R Z7129 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4467 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1562,(R (R Z5207 u22 22) u127 127),Z1562,Z1562⟩,⟨Z2332,(R (R Z5662 u38 38) u127 127),Z2332,Z2332⟩,⟨Z3566,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7430 u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z4536 u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R (R Z5236 u22 22) u38 38),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2405,(R Z5709 u38 38),Z2405,Z2405⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R (R Z7692 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4774 u22 22),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1820,Z5343,Z1820,Z1820⟩,⟨(R Z2661 u113 113),(R (R Z6769 u28 28) u92 92),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u22 22),(R Z7843 u108 108),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5449,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z6975 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z548,Z4351,Z548,Z548⟩,⟨Z1378,(R Z4992 u78 78),Z1378,Z1378⟩,⟨Z2212,Z5579,Z2212,Z2212⟩,⟨Z3425,(R Z7184 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R Z7483 u108 108),(R u65 Z34 65)⟩,⟨Z777,Z4602,Z777,Z777⟩,⟨(R Z1654 u92 92),(R (R Z5259 u22 22) u38 38),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2438,(R (R Z5746 u38 38) u127 127),Z2438,Z2438⟩⟩,⟨⟨(R Z298 u78 78),(R Z3974 u78 78),(R (R Z7738 u28 28) u92 92),(R Z298 u78 78)⟩,⟨(R u84 Z952 84),Z4797,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,(R Z5368 u38 38),Z1837,Z1837⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z6835 u108 108),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z446,(R Z4235 u22 22),Z446,Z446⟩,⟨(R u71 Z1172 71),(R (R Z4925 u22 22) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z5480 u127 127),Z2058,Z2058⟩,⟨(R u126 Z3202 126),(R Z7031 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4415,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5019 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2250,(R Z5606 u38 38),Z2250,Z2250⟩,⟨Z3456,(R (R Z7255 u28 28) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R (R Z7578 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R Z807 u78 78),Z4655,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1714,(R (R Z5284 u22 22) u127 127),Z1714,Z1714⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5788 u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4011,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u71 Z325 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4821,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1893 u38 38),Z5395,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6858,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z481,Z4275,Z481,Z481⟩,⟨(R u57 Z1239 57),(R Z4945 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z5516,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩,⟨⟨Z637,Z4440,Z637,Z637⟩,⟨(R u126 Z1533 126),(R (R Z5056 u78 78) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2268,Z5633,Z2268,Z2268⟩,⟨Z3517,(R Z7316 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R Z7623 u108 108),(R Z162 u20 20)⟩,⟨(R u65 Z854 65),(R Z4738 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1754 114),Z5320,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2602 114),(R Z5846 u127 127),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4063 u78 78),(R Z7792 u108 108),(R u7 Z341 7)⟩,⟨Z1104,Z4842,Z1104,Z1104⟩,⟨Z1961,Z5429,Z1961,Z1961⟩,⟨(R u121 Z2956 121),(R Z6910 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R Z4311 u127 127),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4969 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5542,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4482,Z705,Z705⟩,⟨Z1571,(R (R Z5211 u22 22) u38 38),Z1571,Z1571⟩,⟨(R Z2342 u125 125),Z5667,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3574,Z7362,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R (R Z7446 u28 28) u92 92) u99 99),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),(R (R Z4550 u38 38) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5240 u22 22),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2412,(R (R Z5716 u38 38) u127 127),Z2412,Z2412⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R (R Z7696 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 Z910 114),(R Z4782 u22 22),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1824,Z5350,Z1824,Z1824⟩,⟨Z2666,(R Z6789 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),(R Z4205 u22 22),(R Z7849 u108 108),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z4875 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5456 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z555,(R Z4367 u127 127),Z555,Z555⟩,⟨Z1385,(R Z5000 u78 78),Z1385,Z1385⟩,⟨(R (R Z2237 u99 99) u108 108),Z5588,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3433,(R (R Z7205 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R (R Z7502 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z782,Z4615,Z782,Z782⟩,⟨(R Z1658 u92 92),(R (R Z5266 u22 22) u38 38),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2450 u127 127),Z5756,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3986,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u7 Z305 7)⟩,⟨(R u84 Z1000 84),Z4801,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1844,Z5374,Z1844,Z1844⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R Z6841 u28 28) u92 92) u99 99),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z453,(R (R Z4251 u22 22) u127 127),Z453,Z453⟩,⟨(R u56 Z1191 56),(R (R Z4929 u22 22) u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2074,Z5489,Z2074,Z2074⟩,⟨Z3231,(R (R Z7043 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4420 u127 127),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1476,(R Z5024 u78 78),Z1476,Z1476⟩,⟨Z2254,Z5610,Z2254,Z2254⟩,⟨Z3471,(R Z7279 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R Z7591 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z811,(R Z4672 u127 127),Z811,Z811⟩,⟨(R Z1736 u50 50),(R (R Z5291 u22 22) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2489,Z5800,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z329 71),Z4022,(R (R Z7768 u28 28) u92 92),(R u71 Z329 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4827 u38 38),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u117 Z1900 117),(R Z5402 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2885 56),(R Z6867 u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z488 u78 78),Z4283,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1248 57),(R Z4952 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z5522,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R Z7091 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z647 u78 78),Z4444,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1544 126),(R Z5196 u22 22),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2310,(R Z5646 u127 127),Z2310,Z2310⟩,⟨Z3524,(R (R Z7333 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3764,(R (R Z7643 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4742 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u114 Z1758 114),Z5328,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6731,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4074 u78 78),(R Z7804 u108 108),(R u71 Z361 71)⟩,⟨Z1110,(R Z4850 u38 38),Z1110,Z1110⟩,⟨(R Z1971 u118 118),Z5433,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3018,(R (R Z6922 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z523,Z4315,Z523,Z523⟩,⟨Z1320,(R Z4977 u78 78),Z1320,Z1320⟩,⟨(R (R Z2183 u108 108) u122 122),Z5549,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3382,(R Z7141 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4506,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1580,(R Z5220 u22 22),Z1580,Z1580⟩,⟨(R Z2347 u125 125),Z5673,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3591,(R Z7377 u99 99),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R (R Z7401 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4515 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R Z5225 u22 22),Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z5682,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3835,(R Z7663 u108 108),(R u84 Z186 84)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z4750 u78 78) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1779,Z5333,Z1779,Z1779⟩,⟨Z2632,Z6743,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z366 71),(R Z4089 u78 78),(R Z7825 u99 99),(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),(R (R Z4858 u38 38) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z6937,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z540,(R Z4326 u38 38),Z540,Z540⟩,⟨(R Z1339 u122 122),(R Z4982 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨Z3390,(R Z7155 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7452 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z768,Z4571,Z768,Z768⟩,⟨Z1635,(R Z5249 u22 22),Z1635,Z1635⟩,⟨Z2423,(R Z5725 u38 38),Z2423,Z2423⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3883,(R Z7723 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z938 u20 20),Z4787,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,Z5355,Z1829,Z1829⟩,⟨(R u114 Z2694 114),Z6800,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4213 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z4887,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7002 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4383,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1390 u92 92),(R (R Z5007 u38 38) u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z5596,Z2243,Z2243⟩,⟨Z3443,(R Z7244 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R (R (R Z7527 u28 28) u92 92) u108 108),(R u1 Z43 1)⟩,⟨Z794,Z4631,Z794,Z794⟩,⟨(R u1 Z1672 1),(R Z5272 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z5766,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3997,(R (R (R Z7752 u28 28) u92 92) u99 99),(R u7 Z317 7)⟩,⟨(R u84 Z1009 84),Z4813,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5382,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 Z2830 56),(R Z6849 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z460,Z4260,Z460,Z460⟩,⟨(R u84 Z1213 84),(R Z4937 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2081 u120 120),(R Z5508 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3302 126),(R (R Z7058 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,(R Z4427 u38 38),Z605,Z605⟩,⟨Z1490,(R Z5034 u78 78),Z1490,Z1490⟩,⟨Z2259,Z5618,Z2259,Z2259⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R (R Z7596 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z827 1),(R Z4707 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,(R (R Z5312 u22 22) u127 127),Z1743,Z1743⟩,⟨(R Z2502 u108 108),Z5818,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z334,(R Z4046 u127 127),(R Z7781 u99 99),Z334⟩,⟨(R u117 Z1056 117),Z4833,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z5419,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2897 56),Z6884,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z4958 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z5532 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R (R Z7118 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z654,Z4463,Z654,Z654⟩,⟨Z1557,(R Z5201 u22 22),Z1557,Z1557⟩,⟨Z2323,(R Z5656 u38 38),Z2323,Z2323⟩,⟨Z3550,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7419 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R Z4524 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u127 127),(R Z5233 u22 22),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2402,(R Z5692 u127 127),Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R (R Z7688 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R Z4771 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,Z5340,Z1791,Z1791⟩,⟨Z2646,Z6753,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),(R Z4115 u78 78),(R Z7833 u108 108),(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z4863,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z5445,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z6964 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z545,Z4334,Z545,Z545⟩,⟨(R Z1363 u28 28),(R Z4989 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z5567,Z2204,Z2204⟩,⟨Z3420,(R Z7168 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7471 u99 99),(R u65 Z31 65)⟩,⟨Z773,(R Z4587 u127 127),Z773,Z773⟩,⟨Z1646,(R Z5256 u22 22),Z1646,Z1646⟩,⟨Z2431,(R Z5736 u38 38),Z2431,Z2431⟩⟩,⟨⟨(R Z295 u78 78),(R Z3898 u78 78),(R (R Z7735 u28 28) u92 92),(R Z295 u78 78)⟩,⟨(R u84 Z945 84),Z4791,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,(R Z5362 u127 127),Z1833,Z1833⟩,⟨(R u84 Z2701 84),(R (R Z6819 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z440,(R Z4219 u22 22),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z4921 u22 22) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R Z5472 u127 127),Z2048,Z2048⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z7019 u99 99),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z574,Z4396,Z574,Z574⟩,⟨Z1447,(R Z5013 u78 78),Z1447,Z1447⟩,⟨Z2247,(R Z5600 u38 38),Z2247,Z2247⟩,⟨Z3451,(R (R Z7252 u28 28) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R Z7561 u108 108),(R u65 Z63 65)⟩,⟨Z804,(R Z4646 u127 127),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5278 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5773 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4004,(R (R Z7760 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4817,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5389 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u117 Z2863 117),Z6854,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z470,(R Z4270 u38 38),Z470,Z470⟩,⟨(R u84 Z1225 84),(R (R Z4941 u38 38) u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),Z5512,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z7065,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4434,Z620,Z620⟩,⟨(R Z1498 u125 125),(R (R Z5041 u78 78) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2264,Z5627,Z2264,Z2264⟩,⟨Z3503,(R Z7303 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,Z7603,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z845 65),(R Z4735 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1750 114),(R Z5316 u38 38),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2506 u108 108),(R Z5831 u127 127),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4060 u78 78),Z7789,(R u7 Z338 7)⟩,⟨(R u117 Z1067 117),Z4839,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z5423,Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z6894 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,Z4307,Z514,Z514⟩,⟨(R u121 Z1280 121),(R Z4966 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5537 u38 38),Z2151,Z2151⟩,⟨Z3359,(R (R (R Z7130 u28 28) u92 92) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4470 u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R Z5208 u22 22),Z1564,Z1564⟩,⟨Z2334,Z5663,Z2334,Z2334⟩,⟨Z3569,(R (R Z7359 u28 28) u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R (R Z7434 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z4546 u38 38),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5237 u22 22),Z1606,Z1606⟩,⟨Z2407,(R Z5710 u38 38),Z2407,Z2407⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4775 u22 22),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1821,Z5344,Z1821,Z1821⟩,⟨(R (R Z2662 u99 99) u113 113),(R Z6772 u99 99),(R (R Z2662 u99 99) u113 113),(R (R Z2662 u99 99) u113 113)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4195 u22 22),(R Z7844 u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z4869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5452,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z6978 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨Z1379,(R Z4993 u78 78),Z1379,Z1379⟩,⟨Z2228,(R Z5580 u127 127),Z2228,Z2228⟩,⟨Z3427,(R (R Z7192 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R Z7484 u108 108),Z35⟩,⟨Z778,Z4603,Z778,Z778⟩,⟨(R Z1655 u92 92),(R (R Z5260 u22 22) u38 38),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2440,(R (R Z5752 u38 38) u127 127),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z302 7),(R Z3976 u78 78),(R (R Z7739 u28 28) u92 92),(R u7 Z302 7)⟩,⟨Z969,(R Z4798 u127 127),Z969,Z969⟩,⟨Z1838,(R Z5371 u38 38),Z1838,Z1838⟩,⟨(R u114 (R u84 Z2708 84) 114),Z6838,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z447,(R Z4246 u22 22),Z447,Z447⟩,⟨(R u71 Z1174 71),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5481,Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z7032 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4417 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5020 u78 78) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2251,(R (R Z5607 u38 38) u127 127),Z2251,Z2251⟩,⟨Z3458,(R Z7258 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R (R Z7588 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R Z808 u78 78),Z4666,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1733 u38 38) u50 50),(R Z5285 u22 22),(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,⟨Z2482,Z5791,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z326 71),Z4012,(R (R (R Z7764 u28 28) u92 92) u108 108),(R u71 Z326 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4824,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5396 u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6859 u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z482,Z4276,Z482,Z482⟩,⟨(R u57 Z1242 57),(R Z4947 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z5519,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,(R Z7075 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z638,Z4441,Z638,Z638⟩,⟨(R u126 Z1535 126),(R Z5193 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨Z3519,(R (R Z7322 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3760,(R Z7627 u108 108),Z163⟩,⟨(R Z859 u113 113),(R Z4739 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1755 114),Z5325,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z5852 u127 127),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4065 u78 78),(R Z7793 u108 108),(R u7 Z342 7)⟩,⟨Z1105,Z4847,Z1105,Z1105⟩,⟨Z1963,(R Z5430 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6913 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4312 u127 127),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4970 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5543,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,(R (R Z7134 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),Z4486,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R Z5212 u22 22),Z1572,Z1572⟩,⟨(R Z2344 u125 125),Z5670,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,(R Z7366 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7448 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z758,Z4554,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5245 u22 22),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2413,(R Z5718 u38 38),Z2413,Z2413⟩⟩,⟨⟨Z247,Z3875,(R Z7701 u108 108),Z247⟩,⟨Z917,(R (R Z4783 u22 22) u127 127),Z917,Z917⟩,⟨Z1825,(R Z5351 u127 127),Z1825,Z1825⟩,⟨(R u56 Z2671 56),Z6790,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4207 u22 22),(R Z7851 u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z4876,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R Z5457 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3069 u127 127),(R (R Z6996 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1386,(R (R Z5001 u78 78) u127 127),Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z5589,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3434,(R Z7211 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7518 u108 108),(R u1 Z39 1)⟩,⟨Z783,(R Z4618 u127 127),Z783,Z783⟩,⟨Z1659,(R (R (R Z5267 u22 22) u38 38) u127 127),Z1659,Z1659⟩,⟨(R Z2451 u127 127),Z5759,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3988,(R (R Z7746 u28 28) u92 92),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),(R Z4802 u38 38),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1856,Z5375,Z1856,Z1856⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z6843 u28 28) u92 92),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z454,Z4254,Z454,Z454⟩,⟨(R u56 Z1202 56),(R (R Z4930 u22 22) u78 78),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2077 u120 120),Z5492,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7046 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4421,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1481,(R Z5027 u78 78),Z1481,Z1481⟩,⟨Z2255,Z5612,Z2255,Z2255⟩,⟨Z3472,(R Z7283 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7592 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5296 u22 22),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2490,(R Z5801 u127 127),Z2490,Z2490⟩⟩,⟨⟨(R u71 Z330 71),Z4030,(R Z7777 u99 99),(R u71 Z330 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z4828,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1902,Z5410,Z1902,Z1902⟩,⟨(R u56 Z2888 56),(R Z6874 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z489 u78 78),Z4284,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1265 121),(R Z4953 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z5523,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,(R (R Z7097 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u78 78),Z4450,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1547 u78 78),(R (R Z5197 u22 22) u38 38),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5652 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3525,(R Z7336 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3789,(R (R (R Z7645 u28 28) u92 92) u99 99),(R u84 Z181 84)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4743 u78 78),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1760,(R Z5329 u38 38),Z1760,Z1760⟩,⟨Z2613,Z6732,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4079 u38 38) u78 78),(R Z7808 u108 108),(R u71 Z362 71)⟩,⟨Z1113,(R Z4851 u38 38),Z1113,Z1113⟩,⟨(R Z1973 u118 118),Z5434,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z525,Z4318,Z525,Z525⟩,⟨Z1322,(R (R Z4978 u78 78) u127 127),Z1322,Z1322⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5550 u127 127),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3384,(R Z7145 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4508,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R (R Z5221 u22 22) u127 127),Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z5675,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R (R Z7379 u99 99) u108 108),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R Z7407 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4518 u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R Z5226 u22 22),Z1591,Z1591⟩,⟨(R u126 Z2391 126),Z5685,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3837,(R Z7674 u108 108),(R u84 Z187 84)⟩,⟨(R u114 Z897 114),(R Z4768 u22 22),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1787,Z5335,Z1787,Z1787⟩,⟨Z2633,(R Z6744 u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z367 71),(R Z4092 u78 78),(R (R Z7827 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),Z4859,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5442 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R Z6939 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z541,(R Z4327 u38 38),Z541,Z541⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z4983 u78 78),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2194,(R Z5558 u127 127),Z2194,Z2194⟩,⟨Z3412,(R Z7159 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7457 u108 108),(R u65 Z27 65)⟩,⟨Z770,Z4582,Z770,Z770⟩,⟨Z1640,(R Z5250 u22 22),Z1640,Z1640⟩,⟨Z2426,(R Z5727 u38 38),Z2426,Z2426⟩⟩,⟨⟨Z289,Z3885,(R Z7728 u108 108),Z289⟩,⟨(R Z940 u20 20),(R Z4788 u38 38),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,Z5356,Z1830,Z1830⟩,⟨(R u114 Z2695 114),Z6805,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z4888 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5465,Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7005 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4386,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1391 u92 92),(R (R Z5010 u38 38) u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2244,(R Z5597 u127 127),Z2244,Z2244⟩,⟨Z3445,(R (R Z7248 u28 28) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7535 u108 108),(R u1 Z44 1)⟩,⟨Z801,Z4642,Z801,Z801⟩,⟨(R u1 Z1678 1),(R Z5275 u22 22),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,(R Z5767 u127 127),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z318 71),Z3998,(R (R (R Z7753 u28 28) u92 92) u99 99),(R u71 Z318 71)⟩,⟨(R u84 Z1012 84),Z4814,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5383,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u56 Z2832 56),Z6851,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z461,Z4262,Z461,Z461⟩,⟨(R u84 Z1219 84),(R Z4938 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2082 u120 120),Z5509,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3303 126),Z7059,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,(R Z4428 u38 38),Z606,Z606⟩,⟨(R Z1495 u125 125),(R (R Z5035 u78 78) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2260,Z5623,Z2260,Z2260⟩,⟨Z3498,(R (R Z7297 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R Z7598 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z830 1),(R Z4730 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u114 Z1744 114),Z5313,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2503 u108 108),Z5821,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4055 u22 22) u78 78),(R Z7783 u108 108),(R u7 Z335 7)⟩,⟨(R u117 Z1058 117),Z4836,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z5420 u38 38),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),Z6888,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z497,Z4295,Z497,Z497⟩,⟨(R u121 Z1276 121),(R Z4959 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z5533 u38 38),Z2131,Z2131⟩,⟨Z3353,(R Z7124 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨Z1558,(R Z5203 u22 22),Z1558,Z1558⟩,⟨Z2325,(R Z5658 u38 38),Z2325,Z2325⟩,⟨Z3563,(R (R Z7356 u28 28) u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7420,(R u1 Z14 1)⟩,⟨(R u71 Z740 71),(R Z4526 u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u127 127),(R (R Z5234 u22 22) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2403,(R Z5701 u127 127),Z2403,Z2403⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R (R Z7689 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4772 u22 22),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1818,(R Z5341 u38 38),Z1818,Z1818⟩,⟨Z2657,(R (R Z6754 u28 28) u92 92),Z2657,Z2657⟩⟩,⟨⟨Z386,(R Z4116 u78 78),(R Z7837 u108 108),Z386⟩,⟨Z1129,Z4866,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5446,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6965,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z546,Z4336,Z546,Z546⟩,⟨(R Z1364 u28 28),(R (R Z4990 u78 78) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z5570,Z2207,Z2207⟩,⟨Z3422,(R (R Z7178 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7475 u108 108),(R u65 Z32 65)⟩,⟨Z774,Z4590,Z774,Z774⟩,⟨Z1652,(R (R Z5257 u22 22) u127 127),Z1652,Z1652⟩,⟨Z2432,(R (R Z5737 u38 38) u127 127),Z2432,Z2432⟩⟩,⟨⟨Z296,Z3939,(R (R Z7736 u28 28) u92 92),Z296⟩,⟨(R u84 Z948 84),Z4792,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1835,(R Z5365 u38 38),Z1835,Z1835⟩,⟨(R u84 Z2702 84),(R (R Z6829 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z441,(R Z4223 u22 22),Z441,Z441⟩,⟨(R u71 Z1169 71),(R (R Z4922 u22 22) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),Z5474,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z7023 u108 108),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z577,Z4403,Z577,Z577⟩,⟨Z1461,(R Z5014 u78 78),Z1461,Z1461⟩,⟨Z2248,(R Z5601 u38 38),Z2248,Z2248⟩,⟨Z3452,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7563 u108 108),(R u65 Z64 65)⟩,⟨(R Z805 u78 78),(R Z4648 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1706 u99 99) u113 113),(R Z5280 u22 22),(R (R Z1706 u99 99) u113 113),(R (R Z1706 u99 99) u113 113)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5781,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u38 38),(R (R Z7761 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R u84 Z1019 84),Z4818,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,Z5390,Z1871,Z1871⟩,⟨(R u117 Z2864 117),Z6855,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z476,(R Z4271 u38 38),Z476,Z476⟩,⟨(R Z1232 u120 120),(R Z4942 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z5513,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4436,Z621,Z621⟩,⟨(R Z1499 u125 125),(R Z5049 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2266,Z5630,Z2266,Z2266⟩,⟨Z3505,(R (R Z7310 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7604,Z141⟩,⟨(R u65 Z849 65),(R Z4736 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5317,Z1751,Z1751⟩,⟨(R u57 Z2521 57),(R Z5837 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4061 u78 78),Z7790,(R u7 Z339 7)⟩,⟨Z1070,Z4840,Z1070,Z1070⟩,⟨Z1955,Z5424,Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z6897 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,Z4308,Z515,Z515⟩,⟨Z1282,(R Z4967 u78 78),Z1282,Z1282⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5540 u38 38),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R (R Z7131 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4474,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z5209 u22 22),Z1566,Z1566⟩,⟨Z2336,Z5664,Z2336,Z2336⟩,⟨Z3570,(R (R Z7360 u28 28) u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7440 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4547 u38 38),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z5238 u22 22),Z1614,Z1614⟩,⟨Z2409,(R Z5712 u38 38),Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R (R Z7694 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 Z908 114),(R Z4776 u22 22),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1822,Z5345,Z1822,Z1822⟩,⟨(R (R Z2663 u99 99) u113 113),(R Z6775 u108 108),(R (R Z2663 u99 99) u113 113),(R (R Z2663 u99 99) u113 113)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u22 22),(R Z7845 u108 108),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z4871,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z5453 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),(R Z6988 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨Z1381,(R Z4995 u78 78),Z1381,Z1381⟩,⟨Z2234,(R Z5586 u127 127),Z2234,Z2234⟩,⟨Z3428,(R Z7198 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7486,(R u1 Z36 1)⟩,⟨Z779,Z4604,Z779,Z779⟩,⟨Z1656,(R (R Z5261 u22 22) u38 38),Z1656,Z1656⟩,⟨(R Z2448 u127 127),Z5753,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z3982 u22 22),(R (R Z7740 u28 28) u92 92),(R u7 Z303 7)⟩,⟨(R u84 Z997 84),Z4799,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1839,(R (R Z5372 u38 38) u127 127),Z1839,Z1839⟩,⟨(R u84 Z2712 84),(R (R Z6839 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z450,(R Z4247 u22 22),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z4927 u22 22) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z5486,Z2067,Z2067⟩,⟨(R u126 Z3209 126),Z7037,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4418 u127 127),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5021 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2252,Z5608,Z2252,Z2252⟩,⟨Z3469,(R Z7261 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R (R Z7589 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z809,Z4667,Z809,Z809⟩,⟨(R Z1734 u38 38),(R Z5287 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2484,Z5794,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z327 71),Z4014,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u71 Z327 71)⟩,⟨Z1023,(R Z4825 u127 127),Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z5398,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6864 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z486,Z4278,Z486,Z486⟩,⟨(R u57 Z1244 57),(R Z4950 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R Z5520 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,(R Z7078 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z644,Z4442,Z644,Z644⟩,⟨(R u126 Z1539 126),(R Z5194 u22 22),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2306,(R Z5637 u127 127),Z2306,Z2306⟩,⟨Z3521,(R Z7325 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,(R Z7628 u108 108),(R Z164 u20 20)⟩,⟨Z864,(R (R Z4740 u38 38) u78 78),Z864,Z864⟩,⟨Z1756,(R Z5326 u127 127),Z1756,Z1756⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z5868 u127 127),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4067 u78 78),Z7796,(R u7 Z343 7)⟩,⟨Z1107,(R Z4848 u127 127),Z1107,Z1107⟩,⟨Z1965,Z5431,Z1965,Z1965⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z520,Z4313,Z520,Z520⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4971 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,Z5544,Z2171,Z2171⟩,⟨Z3378,(R (R Z7135 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),Z4494,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z5214 u22 22),Z1574,Z1574⟩,⟨(R Z2345 u125 125),(R Z5671 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,(R Z7370 u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R (R Z7449 u28 28) u92 92) u108 108),(R u65 Z22 65)⟩,⟨Z759,Z4560,Z759,Z759⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5246 u22 22) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2415,(R Z5720 u38 38),Z2415,Z2415⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z7708 u108 108),(R Z268 u22 22)⟩,⟨Z928,Z4784,Z928,Z928⟩,⟨Z1826,(R Z5352 u38 38),Z1826,Z1826⟩,⟨(R u56 Z2672 56),Z6793,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4210 u22 22) u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z4881,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z5459 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z559,Z4371,Z559,Z559⟩,⟨Z1387,(R (R Z5002 u38 38) u78 78),Z1387,Z1387⟩,⟨(R (R Z2239 u99 99) u108 108),Z5590,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3437,(R (R Z7217 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R (R Z7522 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z784,(R Z4619 u127 127),Z784,Z784⟩,⟨(R u1 Z1663 1),(R Z5268 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),(R Z5760 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3990,(R (R (R Z7749 u28 28) u92 92) u99 99),(R u7 Z312 7)⟩,⟨(R u84 Z1003 84),Z4803,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1857,Z5377,Z1857,Z1857⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R Z6844 u28 28) u92 92) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z456,Z4255,Z456,Z456⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4932 u22 22) u78 78),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2078,(R Z5493 u127 127),Z2078,Z2078⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7049 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1484,(R (R Z5028 u78 78) u127 127),Z1484,Z1484⟩,⟨Z2256,Z5615,Z2256,Z2256⟩,⟨Z3475,Z7284,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R (R (R Z7593 u28 28) u92 92) u108 108),Z88⟩,⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R Z5297 u22 22) u127 127),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2495,Z5809,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z331 71),Z4042,(R (R Z7778 u99 99) u108 108),(R u71 Z331 71)⟩,⟨Z1050,Z4829,Z1050,Z1050⟩,⟨(R u117 Z1903 117),(R Z5411 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6876,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z490,Z4285,Z490,Z490⟩,⟨(R u121 Z1268 121),(R Z4954 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z5525,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,(R Z7103 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u78 78),Z4451,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,(R Z5198 u22 22),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5653 u38 38),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R Z7339 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3823,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u84 Z183 84)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z4744 u78 78),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1767,Z5330,Z1767,Z1767⟩,⟨Z2619,(R (R Z6738 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z363 71),(R Z4082 u78 78),(R Z7812 u108 108),(R u71 Z363 71)⟩,⟨Z1114,(R Z4852 u38 38),Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z5435,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3020 57),(R Z6925 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z529,Z4319,Z529,Z529⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z4979 u78 78),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5551,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3385,(R Z7148 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4510 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R Z5222 u22 22),Z1582,Z1582⟩,⟨(R u126 Z2380 126),Z5678,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R Z7384 u108 108),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z7413 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4519 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5227 u22 22),Z1600,Z1600⟩,⟨(R Z2396 u78 78),(R Z5686 u127 127),(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨Z189,Z3854,(R Z7678 u108 108),Z189⟩,⟨(R u114 Z899 114),(R Z4769 u22 22),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1788,Z5338,Z1788,Z1788⟩,⟨Z2634,Z6745,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z368 71),(R Z4103 u78 78),(R (R Z7828 u99 99) u108 108),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z4860,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5443 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R Z6942 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨Z1341,(R Z4984 u78 78),Z1341,Z1341⟩,⟨Z2196,Z5564,Z2196,Z2196⟩,⟨Z3413,(R Z7163 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7464 u108 108),(R u65 Z28 65)⟩,⟨Z771,Z4583,Z771,Z771⟩,⟨Z1641,(R Z5251 u22 22),Z1641,Z1641⟩,⟨Z2428,(R Z5730 u38 38),Z2428,Z2428⟩⟩,⟨⟨Z292,Z3886,(R Z7729 u108 108),Z292⟩,⟨(R Z941 u20 20),Z4789,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,Z5358,Z1831,Z1831⟩,⟨(R u114 (R u84 Z2696 84) 114),(R (R Z6808 u28 28) u92 92),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4215 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z4896,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2038 56),Z5466,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7012 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z572 u28 28),Z4391,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1392 u92 92),(R (R (R Z5011 u38 38) u78 78) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,(R Z5598 u38 38),Z2245,Z2245⟩,⟨Z3446,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R (R Z7548 u99 99) u108 108),(R u1 Z45 1)⟩,⟨Z802,Z4643,Z802,Z802⟩,⟨(R u65 Z1692 65),(R (R Z5276 u22 22) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5769,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z4002,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z1015 84),(R Z4815 u38 38),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1867 u99 99),Z5385,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2834 56),(R Z6852 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z462,Z4263,Z462,Z462⟩,⟨(R u84 Z1220 84),(R Z4939 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z5510 u38 38),Z2083,Z2083⟩,⟨(R u126 Z3306 126),(R Z7061 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,Z4430,Z609,Z609⟩,⟨(R Z1496 u125 125),(R Z5037 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2261,(R Z5624 u127 127),Z2261,Z2261⟩,⟨Z3500,Z7298,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,Z7600,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z840 65),(R Z4731 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1746 114),Z5314,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2504,(R Z5822 u127 127),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z336 7),(R Z4058 u78 78),(R Z7787 u108 108),(R u7 Z336 7)⟩,⟨(R u117 Z1062 117),(R Z4837 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z5421,Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R (R Z6891 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z500,Z4305,Z500,Z500⟩,⟨(R u121 Z1277 121),(R Z4964 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z5534 u38 38),Z2136,Z2136⟩,⟨Z3355,(R (R Z7128 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4466 u127 127),Z663,Z663⟩,⟨Z1560,(R Z5206 u22 22),Z1560,Z1560⟩,⟨Z2330,(R Z5661 u38 38),Z2330,Z2330⟩,⟨Z3564,(R (R Z7357 u28 28) u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R (R Z7424 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R Z4535 u38 38),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z5235 u22 22),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2404,(R Z5707 u127 127),Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R (R (R Z7690 u28 28) u92 92) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z4773 u22 22) u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,Z5342,Z1819,Z1819⟩,⟨(R (R Z2660 u99 99) u113 113),(R Z6760 u108 108),(R (R Z2660 u99 99) u113 113),(R (R Z2660 u99 99) u113 113)⟩⟩,⟨⟨Z387,(R (R Z4118 u78 78) u127 127),(R Z7839 u108 108),Z387⟩,⟨(R u7 Z1132 7),(R Z4867 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5447,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6967 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨(R Z1365 u28 28),(R (R Z4991 u38 38) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,(R Z5571 u127 127),Z2210,Z2210⟩,⟨Z3424,(R Z7181 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7481,(R u65 Z33 65)⟩,⟨Z775,Z4594,Z775,Z775⟩,⟨(R Z1653 u92 92),(R (R Z5258 u22 22) u38 38),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2434,(R Z5745 u38 38),Z2434,Z2434⟩⟩,⟨⟨(R Z297 u78 78),Z3955,(R (R (R Z7737 u28 28) u92 92) u108 108),(R Z297 u78 78)⟩,⟨(R u84 Z950 84),Z4794,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,(R Z5366 u38 38),Z1836,Z1836⟩,⟨(R u114 Z2706 114),Z6830,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z443,(R Z4227 u22 22),Z443,Z443⟩,⟨(R u71 Z1171 71),(R (R Z4924 u22 22) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z5476,Z2057,Z2057⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z7027 u108 108),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z583,Z4413,Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5016 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2249,(R Z5603 u38 38),Z2249,Z2249⟩,⟨Z3454,(R (R Z7254 u28 28) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R (R Z7568 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R Z806 u78 78),Z4654,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,(R Z5283 u22 22),Z1712,Z1712⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5782 u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4010,(R (R Z7762 u28 28) u92 92),(R u71 Z324 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4819,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1882,Z5392,Z1882,Z1882⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6856 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z480,Z4274,Z480,Z480⟩,⟨Z1235,(R Z4944 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5514,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,(R (R Z7072 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z625,Z4438,Z625,Z625⟩,⟨(R u126 Z1530 126),(R (R Z5050 u78 78) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2267,(R Z5631 u127 127),Z2267,Z2267⟩,⟨Z3506,(R Z7313 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z156,Z3758,(R (R Z7614 u99 99) u108 108),Z156⟩,⟨(R u65 Z851 65),(R Z4737 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1752 114),Z5319,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u57 Z2522 57),Z5845,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4062 u78 78),(R Z7791 u108 108),(R u7 Z340 7)⟩,⟨Z1103,Z4841,Z1103,Z1103⟩,⟨Z1957,Z5426,Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6907 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z517,(R Z4310 u127 127),Z517,Z517⟩,⟨Z1288,(R (R Z4968 u38 38) u78 78),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5541 u38 38) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R (R Z7132 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4478,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1568,(R Z5210 u22 22),Z1568,Z1568⟩,⟨Z2339,Z5665,Z2339,Z2339⟩,⟨Z3572,(R (R Z7361 u28 28) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7444 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R Z4548 u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5239 u22 22),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z5715 u38 38),Z2411,Z2411⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R (R Z7695 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u114 Z909 114),(R Z4777 u22 22),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1823,Z5347,Z1823,Z1823⟩,⟨(R (R Z2665 u99 99) u113 113),(R (R Z6783 u28 28) u92 92),(R (R Z2665 u99 99) u113 113),(R (R Z2665 u99 99) u113 113)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4203 u22 22),Z7846,(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z4874,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5454 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R (R Z6992 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R Z4366 u127 127),Z553,Z553⟩,⟨Z1384,(R Z4997 u78 78),Z1384,Z1384⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5587 u38 38),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3430,Z7199,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z7491 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z780,Z4614,Z780,Z780⟩,⟨(R Z1657 u92 92),(R (R Z5263 u22 22) u38 38),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2449,Z5754,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z304 7),(R Z3983 u22 22),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),Z4800,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1843,Z5373,Z1843,Z1843⟩,⟨(R u117 Z2761 117),(R (R Z6840 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z452,(R Z4248 u22 22),Z452,Z452⟩,⟨Z1182,(R (R Z4928 u22 22) u78 78),Z1182,Z1182⟩,⟨Z2071,(R Z5487 u127 127),Z2071,Z2071⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7038,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4419 u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1473 u61 61),(R Z5022 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2253,Z5609,Z2253,Z2253⟩,⟨Z3470,(R (R Z7274 u99 99) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u65 Z69 65)⟩,⟨(R Z810 u78 78),(R Z4670 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5290 u22 22),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2488,(R Z5795 u127 127),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z328 71),Z4018,(R (R Z7766 u28 28) u92 92),(R u71 Z328 71)⟩,⟨(R Z1044 u22 22),Z4826,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1899,Z5401,Z1899,Z1899⟩,⟨(R u56 Z2884 56),(R (R Z6865 u99 99) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z487 u78 78),Z4279,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1245 57),(R (R Z4951 u78 78) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),(R Z5521 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R (R Z7085 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z646 u78 78),Z4443,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1541 126),(R Z5195 u22 22),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z5645,Z2308,Z2308⟩,⟨Z3522,(R Z7328 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R Z7639 u108 108),(R Z165 u20 20)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4741 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u114 Z1757 114),Z5327,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z6721 u28 28) u92 92),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4070 u78 78),(R (R Z7799 u99 99) u108 108),(R u7 Z344 7)⟩,⟨Z1108,(R Z4849 u38 38),Z1108,Z1108⟩,⟨Z1968,(R Z5432 u38 38),Z1968,Z1968⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6920,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4972 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2180,Z5546,Z2180,Z2180⟩,⟨Z3380,(R (R Z7136 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4495,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,(R Z5215 u22 22),Z1579,Z1579⟩,⟨(R Z2346 u125 125),Z5672,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3589,(R Z7373 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7450 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z761,Z4562,Z761,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5247 u22 22) u38 38),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2417,(R Z5723 u38 38),Z2417,Z2417⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R (R Z7714 u99 99) u108 108),(R Z269 u38 38)⟩,⟨Z932,Z4785,Z932,Z932⟩,⟨Z1827,Z5353,Z1827,Z1827⟩,⟨Z2674,(R (R Z6796 u28 28) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4211 u22 22) u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z4882 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5462 u38 38),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6998 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4374,Z561,Z561⟩,⟨(R Z1388 u92 92),(R (R Z5003 u38 38) u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5591,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3439,(R Z7234 u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R (R (R Z7524 u28 28) u92 92) u99 99),(R u1 Z41 1)⟩,⟨Z790,(R Z4620 u127 127),Z790,Z790⟩,⟨(R u1 Z1666 1),(R Z5269 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u127 127),Z5761,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3994,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),(R u7 Z315 7)⟩,⟨(R u84 Z1006 84),Z4806,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1860,Z5380,Z1860,Z1860⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z6845 u28 28) u92 92),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z458,Z4258,Z458,Z458⟩,⟨(R u84 Z1209 84),(R (R Z4935 u22 22) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u120 120),Z5501,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7050,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4424,Z602,Z602⟩,⟨Z1485,(R Z5029 u78 78),Z1485,Z1485⟩,⟨Z2257,(R Z5616 u127 127),Z2257,Z2257⟩,⟨Z3489,(R Z7287 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R (R Z7594 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,(R Z5305 u22 22),Z1740,Z1740⟩,⟨Z2500,(R Z5810 u127 127),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z332 71),Z4043,(R Z7779 u99 99),(R u71 Z332 71)⟩,⟨(R u117 Z1053 117),Z4830,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),(R Z5417 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6878 u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R Z491 u78 78),Z4286,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z4955 u38 38) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5530,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,(R (R Z7108 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4461,Z651,Z651⟩,⟨Z1554,(R Z5199 u22 22),Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5654 u38 38),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R Z7349 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,(R (R Z7650 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),(R Z4746 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1770,Z5331,Z1770,Z1770⟩,⟨Z2620,(R Z6741 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z364 71),(R Z4084 u78 78),(R (R Z7823 u99 99) u108 108),(R u71 Z364 71)⟩,⟨Z1116,(R Z4854 u38 38),Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z5436,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3021 57),(R Z6928 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,Z4322,Z535,Z535⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z4980 u38 38) u78 78),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2187 u122 122),Z5552,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3386,(R Z7153 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R Z4511 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z5223 u22 22),Z1584,Z1584⟩,⟨(R u126 Z2382 126),(R Z5679 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,(R Z7388 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41637 ok41637)
