import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408153) (lf 6051225691885624573972) (lf 90117)) (node (lf 2214846491) (lf 100064887128118) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629402) (lf 8486466129995403804700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644751572) (lf 15033253984) (lf 16644751572) (lf 16644751572))) (node (node (lf 9740205143287027277830) (lf 3227973) (lf 828752501456273430) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 119856096428122) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235342531) (lf 819754093060210740) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103509463195516966) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731940489) (lf 3187075) (lf 7305676353091263610912) (lf 9731940489)) (node (lf 58827831894059) (lf 1116991671687872536) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 112162400469046) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016101) (lf 828747002958528520) (lf 16712016101) (lf 16712016101))) (node (node (lf 84023517438318590189256710) (lf 963856087935844363) (lf 7453277332776530870314) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 774704901707366428) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 125357211287616) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018089) (lf 5903633720499123699724) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1204359) (lf 3244321) (lf 7453205263087864905748) (lf 1204359)) (node (lf 1318945) (lf 136347495383051) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 10469851164) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 134702523547656) (lf 14832853205) (lf 14832853205))) (node (node (lf 95117487743109) (lf 3211601) (lf 7674701301061115166742) (lf 95117487743109)) (node (lf 125906229436549) (lf 1117018061242564708) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 8265006135112823734324) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1103496271069052996) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812127763) (lf 94567328481304) (lf 7453376406470775062560) (lf 1812127763)) (node (lf 103915728511147) (lf 963875879145439256) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 12214681654) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 6272631650169745866760) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527668744) (lf 94567328596012) (lf 7305766433879904206896) (lf 1261025489527668744)) (node (lf 101716973740181) (lf 8043591149838238384156) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698586323) (lf 15301640264) (lf 14698586323) (lf 14698586323)) (node (lf 2105593) (lf 7674539165976971395084) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7674638249566820237332) (lf 2483134469)) (node (lf 123708011454621) (lf 119855827861576) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389105) (lf 11543199788) (lf 106115691389105) (lf 106115691389105)) (node (lf 14698602703) (lf 1103509461450686476) (lf 14698602703) (lf 14698602703))) (node (node (lf 253963) (lf 3490139) (lf 7453205266386399789082) (lf 253963)) (node (lf 127005875298467) (lf 918820090991050776) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 954862084163272756) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 6493884492663606050824) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 29139004497941) (lf 116557561364504) (lf 8560081973902582349860) (lf 29139004497941)) (node (lf 4228259887) (lf 112157300195352) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 14630469690) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7674638242969750470664) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 864790088797028363) (lf 936859785516154954) (lf 981871590588432522)) (node (lf 11437512784544503578646) (lf 954848888547131420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916693) (lf 1117004865827848268) (lf 14295916693) (lf 14295916693)) (node (lf 3514795) (lf 6272640659568023879692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8781587009179482718228) (lf 1105927)) (node (lf 12013838499) (lf 14228185172) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 954857686116761644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843361) (lf 1103496268653133856) (lf 1843361) (lf 1843361))) (node (node (lf 1695879) (lf 3285391) (lf 7674728324857902694426) (lf 1695879)) (node (lf 15637880997) (lf 1026915279751708696) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 954863182198292534) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 7674512142180183867400) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136348821) (lf 136347495104523) (lf 855785095410728998) (lf 117110136348821)) (node (lf 16040452263) (lf 1026943867054456856) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 8265096213702441074752) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186389) (lf 98965375500340) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076626847213796245654) (lf 1008892084880998428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761479) (lf 123159664394326) (lf 1761479) (lf 1761479)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 828747003763834900) (lf 155659)) (node (lf 4228112411) (lf 105557411708939) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 119857237147676) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 1117018059967381604) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 106507) (lf 3227975) (lf 7305658333195195957270) (lf 106507)) (node (lf 99517413499043) (lf 1026943867054456843) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 134702523875376) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715081) (lf 9059893259) (lf 7305703374689027883040) (lf 10805715081)) (node (lf 783720904639398026) (lf 12214255640) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 8412679167994082541622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 6051252706886319079432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782210711) (lf 1026906483658555403) (lf 1044936280029069354) (lf 118209782210711)) (node (lf 12282405043) (lf 7822194192156302082076) (lf 12282405043) (lf 12282405043)) (node (lf 114912791199888) (lf 136352327729216) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105589) (lf 828744804203675660) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335435) (lf 3195173) (lf 6493992585651732906004) (lf 1335435)) (node (lf 53328528777233) (lf 954868679756480523) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575583) (lf 810742495758942252) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1103492968507588616) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049477) (lf 3391829) (lf 7453376400973216923670) (lf 95118293049477)) (node (lf 56628003266595) (lf 1138794) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311429) (lf 954862082686779444) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1103496271471706186) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 100059182202891) (lf 8560199065293870940192) (lf 10403094675)) (node (lf 103915460059277) (lf 12885426200) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448837) (lf 12885426234) (lf 5436448837) (lf 5436448837)) (node (lf 974931) (lf 7674584199774221926408) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 963864887317676076) (lf 8560181059691454447664) (lf 50031738724379)) (node (lf 101716973625493) (lf 810733701947621404) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 868424) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 6272613637970259607564) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 909828289731313684) (lf 4630814725)) (node (lf 1008911880453079196) (lf 1138760) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744817) (lf 8412580083304722071596) (lf 141300197744817) (lf 141300197744817)) (node (lf 1761439) (lf 1103489670777962516) (lf 1761439) (lf 1761439))) (node (node (lf 647215) (lf 3408225) (lf 6493992588950267789338) (lf 647215)) (node (lf 11208532105) (lf 1008892084880637976) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 117659824472116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 8559919828922833928200) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 29139004465157) (lf 119852807421963) (lf 1044936279626416164) (lf 29139004465157)) (node (lf 7449468971) (lf 1008922871206674456) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 15301640250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 936849886690279432) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 918833289358835764) (lf 1071984267011932264) (lf 15944730714125)) (node (lf 105015777091735) (lf 1116978477548388380) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295802005) (lf 8265123246295321624660) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3522875) (lf 7674539171474529533974) (lf 581639)) (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 119858310889516) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 1103478676735262756) (lf 15101304993) (lf 15101304993))) (node (node (lf 7600842271574581133446) (lf 3359091) (lf 8560181047596826542106) (lf 7600842271574581133446)) (node (lf 15637815433) (lf 819754091852234776) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 1035927976698921014) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 5903633718300100444168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087519248530) (lf 810733698323546123) (lf 936849888703545382) (lf 954862087519248530)) (node (lf 1369121227842879504) (lf 1117015860944044056) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695943) (lf 963875880487796800) (lf 1695943) (lf 1695943)) (node (lf 2023639) (lf 6124985642184786214924) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682645) (lf 1116991671687872523) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416639157) (lf 8486421093999130017820) (lf 12416639157) (lf 12416639157)) (node (lf 14430036119) (lf 136353804124246) (lf 14430036119) (lf 14430036119)) (node (lf 3326223) (lf 7674728317161321299980) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 7674539170375017906196) (lf 548883)) (node (lf 12819112095) (lf 117656804573242) (lf 12819112095) (lf 12819112095)) (node (lf 864795044384964764) (lf 1008892085552283676) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1558295504352788506) (lf 16643981418) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1155211) (lf 3408201) (lf 7305676347593705472022) (lf 1155211)) (node (lf 11611185285) (lf 15033491552) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 864790088797077556) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 1103509463866605616) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14027071633) (lf 117656804573195) (lf 882806692772347936) (lf 14027071633)) (node (lf 95668988559498) (lf 119852807700504) (lf 95668988559498) (lf 95668988559498)) (node (lf 120410416455883) (lf 8412697182392592056374) (lf 120410416455883) (lf 120410416455883)) (node (lf 827469) (lf 828750301493461000) (lf 827469) (lf 827469))) (node (node (lf 963870386419851398) (lf 10469212171) (lf 7674737340853250474026) (lf 963870386419851398)) (node (lf 12282388627) (lf 8486276978811053899804) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 14227767368) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 6051225687487578062860) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1597603) (lf 3162407) (lf 828753600833699860) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 1008911878707740736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1103463281961631756) (lf 14832738461) (lf 14832738461))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 8560226081394077073430) (lf 6346382602072256233604)) (node (lf 10847144912192639614982) (lf 16644104312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 12080185396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 1103512766159634536) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 9328607256) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 846773498580123812) (lf 119852807815192) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 981901273039798330) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7674593206973476683784) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 11543830572) (lf 891820490707484740) (lf 85232590957989897410068490)) (node (lf 9002839869819446395028) (lf 7822239228152575868956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8043744303020015894674) (lf 116561923440716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 7305631306099873546252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 1335331) (lf 13690830859) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 963864884029227052) (lf 106115557105825) (lf 106115557105825)) (node (lf 23623114784) (lf 1103478675795738646) (lf 23623114784) (lf 23623114784))) (node (node (lf 1302673) (lf 3539297) (lf 7305658335394219212826) (lf 1302673)) (node (lf 15637815463) (lf 10469212184) (lf 15637815463) (lf 15637815463)) (node (lf 127008023044291) (lf 8412724202890844700724) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 6051198663690790535176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 123154631229464) (lf 8560172045895129923620) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 14227767320) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 136347495776314) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635340) (lf 963869285364187188) (lf 7674737355146901635140) (lf 1279039888305635340)) (node (lf 105015642841239) (lf 8043645193033766928412) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 123159530176596) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 8560054939110678544396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3375425) (lf 7010483406417541988374) (lf 1630343)) (node (lf 1351717) (lf 1026938372113596502) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 1026915280154820652) (lf 5570617411) (lf 5570617411)) (node (lf 17248821409) (lf 1103490771363348516) (lf 17248821409) (lf 17248821409))) (node (node (lf 3288473613) (lf 3252619) (lf 7674584212968361459744) (lf 3288473613)) (node (lf 1044931881714614408) (lf 918833285130780696) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874249) (lf 8043645207327418089526) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 6493929528659879837704) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1237015) (lf 85771235573788) (lf 7674728331454972461094) (lf 1237015)) (node (lf 12953460911) (lf 126450951569432) (lf 12953460911) (lf 12953460911)) (node (lf 44535523156041) (lf 119859653066816) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577650871) (lf 7010429357724455305228) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 864791193073483830) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622839) (lf 8043735265026314502172) (lf 16711622839) (lf 16711622839)) (node (lf 14430036119) (lf 8486529214475047567450) (lf 14430036119) (lf 14430036119)) (node (lf 3277077) (lf 5682272796012252938260) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6272613642368306118676) (lf 1138821)) (node (lf 1302683) (lf 1105978) (lf 1302683) (lf 1302683)) (node (lf 35738356244511) (lf 1026906484061798428) (lf 35738356244511) (lf 35738356244511)) (node (lf 14698569883) (lf 1103469878763061256) (lf 14698569883) (lf 14698569883))) (node (node (lf 1155085) (lf 3195211) (lf 891813891356016662) (lf 1155085)) (node (lf 15369281669) (lf 15301927012) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 12080070708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134550210374361710628) (lf 134704134553680) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1543675923) (lf 85763786211339) (lf 1044936279357980704) (lf 1543675923)) (node (lf 24741897609229) (lf 136347495383064) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 1026920777712959542) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648378493627318318) (lf 7453205256490795139080) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 18143619768329) (lf 1116978478823964700) (lf 891813893100847152) (lf 18143619768329)) (node (lf 169328347856916) (lf 810733698726395932) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839151171) (lf 123152416637000) (lf 5839151171) (lf 5839151171)) (node (lf 16577847487) (lf 828747003226963980) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 7010528441314304147476) (lf 1409359877)) (node (lf 123705863954589) (lf 1116998269764829248) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926222913568) (lf 8412535047308448284716) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101288607) (lf 1103475376589717516) (lf 15101288607) (lf 15101288607))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 6493974574551758274586) (lf 7527046286980775231620)) (node (lf 15503515811) (lf 810733698323546136) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8043735278220454035508) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 5903588682303826657288) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7748434236364146507923) (lf 112159246352408) (lf 8560054952304818077732) (lf 7748434236364146507923)) (node (lf 846773498580074636) (lf 136347495497752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1117009263874179130) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 7674611221371986198536) (lf 2007219) (lf 2007219))) (node (node (lf 711654513434574986) (lf 1116987273641295883) (lf 1071964475802632260) (lf 711654513434574986)) (node (lf 30239992635415) (lf 819740901202378780) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647124) (lf 1026932872340865100) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 3422871587) (lf 981901273039798283) (lf 3422871587) (lf 3422871587)) (node (lf 141300197630113) (lf 918828889097732140) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843421) (lf 1103509462121775126) (lf 1843421) (lf 1843421))) (node (node (lf 1433739) (lf 3228009) (lf 891813891624452122) (lf 1433739)) (node (lf 12416589989) (lf 94562832187416) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575395639430) (lf 125356405981236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108525670547) (lf 9329000472) (lf 6494019617145101828134) (lf 117108525670547)) (node (lf 11745452199) (lf 14362001432) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 12885491776) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 8560181037701221892104) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 981883684142137396) (lf 8560226107782356140102) (lf 88521223397517)) (node (lf 135801968320663) (lf 864776897476165660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540295949585793046) (lf 126458065109076) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3260685) (lf 7305703363693911605260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 8560009908611962896406) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 14362435670) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 11543593004) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3449251) (lf 7305658338692754096160) (lf 5435957257)) (node (lf 1400875) (lf 1026919677798285336) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 100062672257078) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1621361843598311496) (lf 7453160220494521352200) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 47830836387863) (lf 954848891969896476) (lf 8560226090190170095654) (lf 47830836387863)) (node (lf 12953460881) (lf 136347495776280) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 1008911876761583680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 7674512144379207122956) (lf 25233924214) (lf 25233924214))) (node (node (lf 8117414157133615939724) (lf 981884783653765174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 954848890023739420) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 8486529217773582450784) (lf 16711950549) (lf 16711950549)) (node (lf 3227927) (lf 7010438369321756573716) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 6125012668180596998164) (lf 155653)) (node (lf 2214846487) (lf 12214919222) (lf 2214846487) (lf 2214846487)) (node (lf 1414162721943142426) (lf 963856089278496796) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833494) (lf 136354475212896) (lf 16644833494) (lf 16644833494))) (node (node (lf 9731907717) (lf 3342661) (lf 7305649325995941199894) (lf 9731907717)) (node (lf 11611185315) (lf 14630871130) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 7527091336166825705524) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1103512761730449446) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3219847) (lf 7674611234566125731872) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 1026920777309929496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081278531) (lf 8043735279319965663286) (lf 50033081278531) (lf 50033081278531)) (node (lf 136355080093924) (lf 7231817306008113594376) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84023517546408279848181766) (lf 981870486713761803) (lf 8560081977201117233194) (lf 84023517546408279848181766)) (node (lf 3557187619) (lf 7084324429206577840156) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 1035933474525855808) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018041) (lf 6051207673089068548108) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1335431) (lf 3277089) (lf 7674566191972782178324) (lf 1335431)) (node (lf 53328528793625) (lf 136348770959418) (lf 53328528793625) (lf 53328528793625)) (node (lf 11732417495893667069982) (lf 1116978477548781596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 1103486371437723656) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293082253) (lf 3244369) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 15435874315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 8412580087702768582708) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004484) (lf 1103509465208782916) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 3422740499) (lf 98965106622488) (lf 7674737335355692335136) (lf 3422740499)) (node (lf 97318390292621) (lf 1026926274868150296) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 136351656640566) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 6493992579054663139336) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 918828891043889196) (lf 7305793455477668479024) (lf 1269787)) (node (lf 103915996995733) (lf 8264952078723155656732) (lf 103915996995733) (lf 103915996995733)) (node (lf 14295916739) (lf 1117018059967332424) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 8559982881516640485388) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 855785094202769428) (lf 4630618117)) (node (lf 123708011454609) (lf 123154362794056) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 864785691287486508) (lf 106115691389089) (lf 106115691389089)) (node (lf 1794263) (lf 1103472078591655956) (lf 1794263) (lf 1794263))) (node (node (lf 647179) (lf 3539291) (lf 7674566195271317061658) (lf 647179)) (node (lf 8486322024707295297670) (lf 954848888546885656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 116560312827956) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 828739306377019400) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 117656804573208) (lf 882806693040783396) (lf 46731190542357)) (node (lf 7449485359) (lf 13690830872) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 1117012562409111610) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 855785093397463048) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 98965106786356) (lf 1044946176573243466) (lf 1286173)) (node (lf 11437512780695877238806) (lf 981870486714007580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 136353133035596) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3391803) (lf 5903651740395191353366) (lf 73735)) (node (lf 15235063971) (lf 14227767307) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 116559775957036) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821457) (lf 1103509462792863776) (lf 17248821457) (lf 17248821457))) (node (node (lf 1433759) (lf 3309935) (lf 8560172040397571784730) (lf 1433759)) (node (lf 15637717129) (lf 94565113888792) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 981884780365168694) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 8559955857719852957704) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283269) (lf 136348770959384) (lf 882806693175001126) (lf 117110136283269)) (node (lf 16040583343) (lf 1035951066443415576) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8412670166292385923136) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 5682263784414951669772) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 12080701492) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361651826838) (lf 85769021095964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023639) (lf 125358687682646) (lf 2023639) (lf 2023639)) (node (lf 3244303) (lf 936849886958714892) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 7231817312605183361044) (lf 286731)) (node (lf 4228112407) (lf 4832313355) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 9150566931048665137180) (lf 12685058221) (lf 12685058221)) (node (lf 190221619183690) (lf 136354743648356) (lf 190221619183690) (lf 190221619183690))) (node (node (lf 221195) (lf 3260743) (lf 7674593214670058078230) (lf 221195)) (node (lf 125905692565667) (lf 1026943869671735392) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 8412535051706494795828) (lf 42336097181763) (lf 42336097181763)) (node (lf 1035953273856082082) (lf 1103489672657010736) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 11879456905) (lf 85770966892555) (lf 7674638256163890004000) (lf 11879456905)) (node (lf 783720904639398026) (lf 1116992771199516696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385855918090) (lf 8486466144289054965814) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876645) (lf 6125039683181291503624) (lf 876645) (lf 876645))) (node (node (lf 819742003734659206) (lf 1035913685262712860) (lf 1071957877793341482) (lf 819742003734659206)) (node (lf 12148170915) (lf 7895981168451274506268) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322190992) (lf 112157300195400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 7305586270103599759372) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597579) (lf 3227941) (lf 828752501322055700) (lf 1597579)) (node (lf 53330676293661) (lf 963875882433953856) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1103496267042521096) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093893) (lf 3424597) (lf 7674737329858134196246) (lf 112710479093893)) (node (lf 56628540203047) (lf 136347495776267) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 981883680853655604) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 1103509465611436106) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12013707411) (lf 100064886702104) (lf 8560226086891635212320) (lf 12013707411)) (node (lf 103915728511141) (lf 1116998268757737496) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 119852807815226) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 50031738740763) (lf 1008900883591462956) (lf 882809992917844030) (lf 50031738740763)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 136347495776328) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 828750301761896460) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3326257) (lf 936849887495585812) (lf 9463472261)) (node (lf 8265006124671624773776) (lf 1026932874555457612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744801) (lf 864785693569187884) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008926177661403294) (lf 1103490770289606676) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 81605370723245044590002182) (lf 3440993) (lf 828752501724708890) (lf 81605370723245044590002182)) (node (lf 15637733541) (lf 1026906483658555416) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768226848774) (lf 8265123228703135580212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 5534689829625983565832) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 119856096296984) (lf 7305766427282834440228) (lf 46732801187861)) (node (lf 4228243495) (lf 1026937269984591896) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 1117018059967332410) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 1044936277747367944) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 954862086109429812) (lf 7674737351848366751806) (lf 18143888187405)) (node (lf 101717107859607) (lf 864776895194464284) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 119860995244116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3244351) (lf 6125039690877872898070) (lf 1122439)) (node (lf 12013887651) (lf 981902372551442443) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 8412724198492798189612) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 134702523777060) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 3391859) (lf 828752502127362080) (lf 1187857)) (node (lf 15637880969) (lf 98959939239960) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874309) (lf 100062672142390) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 6051207670890045292552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954862087049461892) (lf 810733704162213916) (lf 1044936279760633894) (lf 954862087049461892)) (node (lf 1369129474381430800) (lf 125351439925272) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714439) (lf 117660629778496) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 6272559594774731063308) (lf 2023607) (lf 2023607))) (node (node (lf 103914654638221) (lf 1116991672963498036) (lf 103914654638221) (lf 103914654638221)) (node (lf 136901614297269) (lf 918820093004709916) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577650839) (lf 8412724223781565628506) (lf 16577650839) (lf 16577650839)) (node (lf 3178773) (lf 8560172032700990390284) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3375389) (lf 8559982885914686996500) (lf 548899)) (node (lf 1319071) (lf 117653516009483) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 123155772080156) (lf 1564735) (lf 1564735)) (node (lf 14832853195) (lf 1103458883646619656) (lf 14832853195) (lf 14832853195))) (node (node (lf 1269899) (lf 3457353) (lf 7305703369191469744150) (lf 1269899)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 954862082686664756) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 1103512762401538096) (lf 7047258149) (lf 7047258149))) (node (node (lf 14027202705) (lf 123154362793995) (lf 891813892027105312) (lf 14027202705)) (node (lf 1417261) (lf 123151745237016) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 119858981978166) (lf 120410282221763) (lf 120410282221763)) (node (lf 827437) (lf 7010483398720960593928) (lf 827437) (lf 827437))) (node (node (lf 7896026205551422750854) (lf 10470121500) (lf 8560181056392919564330) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 774704904928591900) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5839167571) (lf 117654858416200) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 6125012663782550487052) (lf 1810621) (lf 1810621)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7674593213570546450452) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 1008911876090232843) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 9150395803058917769260) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101288663) (lf 1103464381473275916) (lf 15101288663) (lf 15101288663))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 6051252716781923729434) (lf 7526974222789667537028)) (node (lf 10847144912193109417990) (lf 16643981323) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276495052932) (lf 8412634130898297126964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 105562176487448) (lf 828755800930730020) (lf 14161207443)) (node (lf 792728653582860428) (lf 125351037042712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 1008922871206674490) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 6494019600652427411464) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87421711769747) (lf 11543085067) (lf 909834889216999492) (lf 87421711769747)) (node (lf 9002857884217955877012) (lf 8043600157037493141532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 7453205258689818394636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 2617548835) (lf 13691347020) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 94565114118188) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556703776) (lf 1103489670912180246) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1433745) (lf 3375461) (lf 6494019610548032061466) (lf 1433745)) (node (lf 12416508041) (lf 1116978477548142616) (lf 12416508041) (lf 12416508041)) (node (lf 127008023109831) (lf 123157382692916) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 6124985639985762959368) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371656237074) (lf 125353386082328) (lf 7674737337554715590692) (lf 83418980840616371656237074)) (node (lf 11879702695) (lf 1117009263874179096) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 16643981370) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 963869282075574283) (lf 8560181070686570725444) (lf 1279038238836817932)) (node (lf 105015642742935) (lf 8265006121918684200988) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540295949585891398) (lf 9150593983432754987092) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3178765) (lf 8781415867995595816972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3408193) (lf 7231844335302459260950) (lf 1122313)) (node (lf 29140078338083) (lf 1035945571099918422) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 125355869110316) (lf 6644359235) (lf 6644359235)) (node (lf 141302345375905) (lf 1103496268921569316) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5435957261) (lf 3375481) (lf 8560027928508030550048) (lf 5435957261)) (node (lf 1044936279761125512) (lf 963869282075574296) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532530700077023300) (lf 864791191127326774) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 30238247673875) (lf 864776894657298443) (lf 7453376409769309945894) (lf 30238247673875)) (node (lf 12953460909) (lf 15435874328) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 9150566950839874437184) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 100064618414134) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526453) (lf 8265096193911231774748) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 125358956118106) (lf 15101255893) (lf 15101255893)) (node (lf 3293461) (lf 5903633724897170210836) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 828750302298767380) (lf 1204357)) (node (lf 12819095703) (lf 475147) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 125354795368476) (lf 35738356211759) (lf 35738356211759)) (node (lf 14698504347) (lf 1103472077786349576) (lf 14698504347) (lf 14698504347))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 936849887629803542) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 15301959780) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 1116991671687921716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474425541) (lf 134705745166440) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1812111379) (lf 85771235328024) (lf 7305793446681575456800) (lf 1812111379)) (node (lf 26941055082509) (lf 105557948629016) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 125356540198966) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503516619794991923246) (lf 7674566185375712411656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619751945) (lf 810742500255236140) (lf 936849889374634032) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 7084360458003596869660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151123) (lf 15033172040) (lf 5839151123) (lf 5839151123)) (node (lf 2023615) (lf 7231817308207136849932) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 7674611227969055965204) (lf 2483101701)) (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421881) (lf 819749697295401004) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843415) (lf 1103478675124649996) (lf 1843415) (lf 1843415))) (node (node (lf 253969) (lf 3359067) (lf 828750302701420570) (lf 253969)) (node (lf 12282355879) (lf 85765799510040) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 8265096207105371308084) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220629) (lf 112159514787864) (lf 828759099465662500) (lf 1220629)) (node (lf 1433647) (lf 954875276826345496) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 14362001466) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 1116987274916986924) (lf 936857586492899398) (lf 8043492070650799079562)) (node (lf 34638307581975) (lf 100066027552796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 125358016593996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 8560181044298291658772) (lf 13221666949)) (node (lf 6644097059) (lf 1008922873824018516) (lf 6644097059) (lf 6644097059)) (node (lf 7121298999747529801888) (lf 112161729380396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305041) (lf 1103472079396962336) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695883) (lf 3309929) (lf 936849887898239002) (lf 1695883)) (node (lf 11879620745) (lf 918828887084204056) (lf 11879620745) (lf 11879620745)) (node (lf 1035945575865442438) (lf 126455917625396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136283283) (lf 1105944) (lf 828755801064947750) (lf 117110136283283)) (node (lf 12819226795) (lf 1026940568519524376) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8265060184905422045248) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638235) (lf 1008905281637974068) (lf 103914654638235) (lf 103914654638235)) (node (lf 7010591510958326464662) (lf 105563585773596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761491) (lf 14227947604) (lf 1761491) (lf 1761491)) (node (lf 3293453) (lf 8560081960708442816524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 8781370837496880168982) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 1117010364392734806) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 1103489671985922086) (lf 6913024067) (lf 6913024067))) (node (node (lf 3288604689) (lf 3473785) (lf 7674593220167616217120) (lf 3288604689)) (node (lf 32438747504683) (lf 1035926877187244056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 12214403126) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 7674521149379438624776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 47832447000599) (lf 954848888546885643) (lf 828759099868315690) (lf 47832447000599)) (node (lf 864788446912544912) (lf 16643981336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 123158187999296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924200) (lf 8559955859918876213260) (lf 25233924200) (lf 25233924200))) (node (node (lf 8117414155484147122316) (lf 1008906381149601846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1116998273120780468) (lf 116558702215196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354475983060) (lf 1026943867457142880) (lf 136354475983060) (lf 136354475983060)) (node (lf 3277079) (lf 7305586274501646270484) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 6272586620770541846548) (lf 286725)) (node (lf 4228128799) (lf 1116992772206690358) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 117658213859356) (lf 12953559221) (lf 12953559221)) (node (lf 16644833492) (lf 126459138850916) (lf 16644833492) (lf 16644833492))) (node (node (lf 79174032212100) (lf 3162439) (lf 7674584207470803320854) (lf 79174032212100)) (node (lf 12148056227) (lf 1117012563684425818) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 7822239241346715402292) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1103478677137915946) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3416479) (lf 828759099197227040) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 1035927976698888216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 116560447045686) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 7305604282303086018568) (lf 7449960523) (lf 7449960523))) (node (node (lf 84023517546408279781031942) (lf 1008892087498440732) (lf 8781442906086034505770) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 774704902646890524) (lf 3557187603) (lf 3557187603)) (node (lf 123159329751244) (lf 126456722931776) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712016057) (lf 6272568601973985820684) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597575) (lf 3326241) (lf 8560009907512451268628) (lf 1597575)) (node (lf 35736342732825) (lf 105562176553024) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 136349911810076) (lf 12953575607) (lf 12953575607)) (node (lf 14832853149) (lf 1103489669972656136) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3342673) (lf 7674728322658879438870) (lf 112710479126669)) (node (lf 1368103) (lf 15436177510) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8486367063997741006900) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004452) (lf 1103496271203270726) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5570224147) (lf 98965375057944) (lf 8560181050895361425440) (lf 5570224147)) (node (lf 103915460059301) (lf 1035933474257109016) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 981890277923356730) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 828752500516749320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 50029859676187) (lf 954857684640038923) (lf 7674728336952530599984) (lf 50029859676187)) (node (lf 99517816152213) (lf 8412526031313100505116) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 126450951569480) (lf 14295916691) (lf 14295916691)) (node (lf 2105537) (lf 6051252709085342334988) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 882806691967041556) (lf 2483200005)) (node (lf 864779649745649808) (lf 126452897726536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197744825) (lf 7896071249239915102252) (lf 141300197744825) (lf 141300197744825)) (node (lf 1794207) (lf 1103475377126588436) (lf 1794207) (lf 1794207))) (node (node (lf 385055) (lf 3318163) (lf 8560009910810986151962) (lf 385055)) (node (lf 11879637157) (lf 963856087935844376) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 9150539922645040398388) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 7305541231908302716936) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46730922074117) (lf 119852807421959) (lf 891813892295540772) (lf 46730922074117)) (node (lf 3154468903) (lf 963886874261880856) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 15033172026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 882806691161735176) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 98960878764043) (lf 1044949475108126800) (lf 18143888236565)) (node (lf 101717107957927) (lf 1008892084880883740) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 8043744303011894837332) (lf 14832804037) (lf 14832804037)) (node (lf 3383707) (lf 7305658327697637818380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3440955) (lf 6272586621870053474326) (lf 188423)) (node (lf 11476983971) (lf 14228217940) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 9150539918246993887276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101206689) (lf 1103473179177041956) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695903) (lf 3342703) (lf 7453376403172240179226) (lf 1695903)) (node (lf 12416589961) (lf 11543085080) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 1008906378532044854) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 8781316786604770230280) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 810733704834072708) (lf 774704907143184412) (lf 891813892429758502) (lf 810733704834072708)) (node (lf 1450033) (lf 123152416636952) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 116561118134336) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 12080021515) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653868811560468630) (lf 10469572636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761431) (lf 126458199326806) (lf 1761431) (lf 1761431)) (node (lf 3260687) (lf 1044936278015803404) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 7305604288900155785236) (lf 548875)) (node (lf 10805829787) (lf 116553870163979) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 8412724189696705167388) (lf 12685058205) (lf 12685058205)) (node (lf 190221619183642) (lf 15435907174) (lf 190221619183642) (lf 190221619183642))) (node (node (lf 352267) (lf 3293511) (lf 6494019608349008805910) (lf 352267)) (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734143692867) (lf 8486322028001467220020) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 1103490772168654896) (lf 1876069) (lf 1876069))) (node (node (lf 14026940553) (lf 94567060045835) (lf 8560081971703559094304) (lf 14026940553)) (node (lf 95669055742090) (lf 105557411708952) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291233317385788735498) (lf 963870382929657910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876621) (lf 6272613635771236352008) (lf 876621) (lf 876621))) (node (node (lf 963857191810515078) (lf 85771235967004) (lf 7305793452179133595690) (lf 963857191810515078)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 123159329751184) (lf 13690830920) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105533) (lf 7674521151578461880332) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1335443) (lf 3260709) (lf 7674584206371291693076) (lf 1335443)) (node (lf 53330676293657) (lf 963875879145439243) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1103509461182251016) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835717) (lf 3473749) (lf 8560181045397803286550) (lf 112711552835717)) (node (lf 10846928735012479320070) (lf 136348770959466) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839618) (lf 1026919677798449204) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 1103509466014089296) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 9060171800) (lf 8781695102167609573408) (lf 14161191059)) (node (lf 103915728511117) (lf 112155286896664) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 589882) (lf 5436448781) (lf 5436448781)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 1008900880973791243) (lf 891817192172601406) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 9150395794262824747036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 16643981384) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7010483400919983849484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 1044936278552674324) (lf 10000343173)) (node (lf 1008911880453079184) (lf 112159515033676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557171377) (lf 105564659515436) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 1103496267847827476) (lf 1843297) (lf 1843297))) (node (node (lf 1187979) (lf 3490145) (lf 6272640667264605274138) (lf 1187979)) (node (lf 12416589991) (lf 1035913683047514136) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 119858847760436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 5682263782215928414216) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801122309) (lf 123154362794008) (lf 7305793448880598712356) (lf 46732801122309)) (node (lf 7449468967) (lf 1035944469373550616) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 15435874362) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1071957875511640072) (lf 2007253) (lf 2007253))) (node (node (lf 10477894764999764770828) (lf 954862082686615563) (lf 8560181067388035842110) (lf 10477894764999764770828)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 9150566961834990714964) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 7305676342096147333132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3309887) (lf 6272613643467817746454) (lf 1237127)) (node (lf 15235113123) (lf 1008923973335646294) (lf 15235113123) (lf 15235113123)) (node (lf 5570601027) (lf 123156845821996) (lf 5570601027) (lf 5570601027)) (node (lf 17248821457) (lf 1103486373316771876) (lf 17248821457) (lf 17248821457))) (node (node (lf 1140957193) (lf 3424627) (lf 7231862355198526914592) (lf 1140957193)) (node (lf 828759099600830600) (lf 864790088797028376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 12214288438) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 6124994647185017716744) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 819740903416971292) (lf 1071957877524906022) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 15301640216) (lf 11879702701) (lf 11879702701)) (node (lf 1958095) (lf 8265123235300205346880) (lf 1958095) (lf 1958095)) (node (lf 16577781975) (lf 6493920523659648335884) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 100059450884107) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526455) (lf 112160655638556) (lf 12953526455) (lf 12953526455)) (node (lf 14430134471) (lf 123159932829786) (lf 14430134471) (lf 14430134471)) (node (lf 3195157) (lf 7674737324360576057356) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 6051252713483388846100) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 119855827861562) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 9150593952646429409308) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 1103463281693196296) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1400971) (lf 3490121) (lf 7674638250666331865110) (lf 1400971)) (node (lf 12148056197) (lf 1117015860944044043) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 981883680853540916) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7674638256168252833928) (lf 1105931) (lf 909828290536620064) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 125351036928024) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 8486511180285328752694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 630829) (lf 7231844327605877866504) (lf 630829) (lf 630829))) (node (node (lf 18143619768341) (lf 1116978478555529244) (lf 8560226092389193351210) (lf 18143619768341)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 14362001480) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 6272586616372495335436) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1089541) (lf 3227943) (lf 6494019607249497178132) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 1035933476472012864) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 819749695013699628) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101288655) (lf 1103472078054785036) (lf 15101288655) (lf 15101288655))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 6125039693076896153626) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 16644137080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 918833287144243252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 5534653800828964536328) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12013756563) (lf 105557411430411) (lf 7305676355290286866468) (lf 12013756563)) (node (lf 846773498580123788) (lf 7114129432) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849541) (lf 1026937269984591930) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023669) (lf 7231889363602151653384) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 11543863340) (lf 936856486981271620) (lf 120407194837147)) (node (lf 9002857885867424645268) (lf 8412535038512355262492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 119860458373196) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 7674566187574735667212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 7674728321559367811092) (lf 11074117765)) (node (lf 2885984291) (lf 1117004865827602443) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 11543314476) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556703776) (lf 1103490770423824406) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695889) (lf 3457381) (lf 7010528444612839030810) (lf 1695889)) (node (lf 15637880999) (lf 810742494416699416) (lf 15637880999) (lf 15637880999)) (node (lf 963883583311200390) (lf 8486529193584326639668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 6493920521460625080328) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980840616371454885892) (lf 125351036649483) (lf 8560181053094384680996) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 1008923970718318616) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 981890277923422272) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 8560172030501967134728) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 981883683873701940) (lf 7674755369545411149892) (lf 1279039888305586188)) (node (lf 135802505322663) (lf 8412580074508629049372) (lf 135802505322663) (lf 135802505322663)) (node (lf 1540295949585891350) (lf 1026937270387376212) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195149) (lf 828759097855049740) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 7305631311597431685142) (lf 40133852209157)) (node (lf 55528894275619) (lf 117657073172566) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1103509463061299236) (lf 1859683) (lf 1859683))) (node (node (lf 2214731785) (lf 3408249) (lf 828753601639006240) (lf 2214731785)) (node (lf 1044936280432230536) (lf 981883680853491736) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532526851584983048) (lf 105565330604086) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500738633) (lf 7231799291609604079624) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 47830433718291) (lf 85770967253020) (lf 7674737338654227218470) (lf 47830433718291)) (node (lf 11879686289) (lf 1117019159478976536) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 7305577262904345001996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8117288054694580748428) (lf 954863185621057590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 136902151184565) (lf 8412670146501176623132) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711868629) (lf 14630600794) (lf 16711868629) (lf 16711868629)) (node (lf 3162391) (lf 6272568606372032331796) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 7231844334202947633172) (lf 1335429)) (node (lf 1302679) (lf 1138746) (lf 1302679) (lf 1302679)) (node (lf 35738356211743) (lf 1035913683316555804) (lf 35738356211743) (lf 35738356211743)) (node (lf 990912328639266970) (lf 1103473177297993736) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000833945388945089052676) (lf 3342667) (lf 1044936278686892054) (lf 81000833945388945089052676)) (node (lf 125906229502117) (lf 1117018060974129252) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 7822284277342989189172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425509) (lf 1103509464806129726) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 3422724115) (lf 94567060045848) (lf 7674728328156437577760) (lf 3422724115)) (node (lf 3288703013) (lf 918839882200645656) (lf 3288703013) (lf 3288703013)) (node (lf 981897982089117834) (lf 1035927976967716918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1648378493627121710) (lf 8560009900915381501960) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1261025489527685140) (lf 819749699509993516) (lf 1044936280431722544) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 810733699665920028) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107586627) (lf 1035953265466703944) (lf 6107586627) (lf 6107586627)) (node (lf 1958079) (lf 7305604284502109274124) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 828759098391920660) (lf 4630585349)) (node (lf 106113677893777) (lf 116557292929096) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 100067101294636) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843407) (lf 134702523580428) (lf 1843407) (lf 1843407))) (node (node (lf 385041) (lf 3391835) (lf 7231844337501482516506) (lf 385041)) (node (lf 15503581351) (lf 864776894657298456) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 8412670159695316156468) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 6124949611188743929864) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 29138736029715) (lf 116557292929048) (lf 7305703376888051138596) (lf 29138736029715)) (node (lf 3288719403) (lf 1026932871938015256) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 1008926169741606970) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615114) (lf 819754097556504628) (lf 1044943977549987910) (lf 981871590655615114)) (node (lf 65424633159703) (lf 9150404801462079504412) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922681532436) (lf 126457528238156) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 7674755343157132083220) (lf 13221798021)) (node (lf 11208532131) (lf 1035944471588290644) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 9150503889449974857772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843409) (lf 1103478676466827296) (lf 1843409) (lf 1843409))) (node (node (lf 1302663) (lf 3162479) (lf 1044936278955327514) (lf 1302663)) (node (lf 15637815461) (lf 954857684640038936) (lf 15637815461) (lf 15637815461)) (node (lf 8486466157489704943750) (lf 12080463924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626117) (lf 136347495104519) (lf 828759099599880230) (lf 99516339626117)) (node (lf 16040452267) (lf 14630469656) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 112163071557696) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 7674755336560062316552) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 1026919680415924276) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134471) (lf 136353669906516) (lf 14430134471) (lf 14430134471)) (node (lf 3326221) (lf 882806691430170636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3178821) (lf 6272631657866327261206) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 1117010364661170262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 136350985551916) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 1103490771497566246) (lf 6913024035) (lf 6913024035))) (node (node (lf 5436088337) (lf 3506553) (lf 8560036935707285307424) (lf 5436088337)) (node (lf 32438613270563) (lf 98963160465432) (lf 32438613270563) (lf 32438613270563)) (node (lf 50033081294923) (lf 8412634131997808754742) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257893) (lf 8559964864919107715080) (lf 15638257893) (lf 15638257893))) (node (node (lf 47832446984211) (lf 954848892238331932) (lf 7010555475006696325162) (lf 47832446984211)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 9150593972437638709312) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130793) (lf 8781316788803793485836) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117414157133615890572) (lf 1008906378532012043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576050203) (lf 9150539909450900865052) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034138836) (lf 125359358771296) (lf 15034138836) (lf 15034138836)) (node (lf 3293463) (lf 7674521155976508391444) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3522841) (lf 6493947549655459119124) (lf 548869)) (node (lf 2080595991) (lf 1116992772475125814) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 8265123215508996046876) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 15301689444) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3211591) (lf 828753600967917590) (lf 1138699)) (node (lf 15369281699) (lf 1026943869403299936) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 8043600170231632674868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1103509463463952426) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940557) (lf 3383707) (lf 7231916398394055458848) (lf 14026940557)) (node (lf 90068884532267569981440010) (lf 100062672109592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 8043744286519220420662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 7674539163777948139528) (lf 7181262891) (lf 7181262891))) (node (node (lf 118209782145171) (lf 1008892084880637963) (lf 936849888971980842) (lf 118209782145171)) (node (lf 3959873587) (lf 7527046286976412385308) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 12885770304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 6493929530858903093260) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1204363) (lf 3178789) (lf 6272631656766815633428) (lf 1204363)) (node (lf 53328528777241) (lf 954868683179196480) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1103490769484300296) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552868493) (lf 3375445) (lf 8560172038198548529174) (lf 112711552868493)) (node (lf 30239724199971) (lf 868363) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 1103509465343000646) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10134659219) (lf 100064618266648) (lf 7674755349754201849888) (lf 10134659219)) (node (lf 95119232770189) (lf 105560230330392) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996941) (lf 1008911876090232890) (lf 5167996941) (lf 5167996941)) (node (lf 974947) (lf 7305649318299359805448) (lf 974947) (lf 974947))) (node (node (lf 50029725442067) (lf 954857688331354156) (lf 7674737344151785357360) (lf 50029725442067)) (node (lf 103916265447573) (lf 8486313007608072929308) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 15435874376) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 6125039685380314759180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 891813891221798932) (lf 4630683653)) (node (lf 1008894837821505680) (lf 1105992) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691323553) (lf 8265006130714777223212) (lf 106115691323553) (lf 106115691323553)) (node (lf 1761487) (lf 1103478675661520916) (lf 1761487) (lf 1761487))) (node (node (lf 647199) (lf 3375457) (lf 6272631660065350516762) (lf 647199)) (node (lf 12416508069) (lf 981870486713761816) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 8412679166894570913844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 7674476113383164837896) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 119855827861528) (lf 936849888569327652) (lf 46732801155093)) (node (lf 4228243499) (lf 981901273039798296) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 1117015860944044090) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1108019663920054450) (lf 891813890416492552) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 918833285130780683) (lf 1071971072872398928) (lf 18143888236557)) (node (lf 105015777091751) (lf 10469457948) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803989) (lf 117661971955796) (lf 14832803989) (lf 14832803989)) (node (lf 3178761) (lf 6494019602851450667020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3506491) (lf 7305604289999667413014) (lf 319495)) (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 117659287601196) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1103475378200330276) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695919) (lf 3482023) (lf 7674737332057157451802) (lf 1695919)) (node (lf 15637881009) (lf 1116987273641295896) (lf 15637881009) (lf 15637881009)) (node (lf 44535120453641) (lf 1026920777309962294) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 5682272789415183171592) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 954848892909928580) (lf 810733703893778460) (lf 909828290939273254) (lf 954848892909928580)) (node (lf 11215908654132681342992) (lf 15033171992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 8486466149786613104704) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638229) (lf 1116991672695062580) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288719541) (lf 8412634117704157593628) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 14362165334) (lf 16577650887) (lf 16577650887)) (node (lf 3293455) (lf 1071957875780075532) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 7453178241490100633620) (lf 286739)) (node (lf 10805829783) (lf 116557561364538) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 8486511165991677591580) (lf 12684992669) (lf 12684992669)) (node (lf 190221619118106) (lf 136354877866086) (lf 190221619118106) (lf 190221619118106))) (node (node (lf 614411) (lf 3342663) (lf 828755799991205910) (lf 614411)) (node (lf 12148121765) (lf 123154362876000) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 100067638165556) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 1103496269726875696) (lf 6778806309) (lf 6778806309))) (node (node (lf 11879587985) (lf 112159246352395) (lf 855785095008075808) (lf 11879587985)) (node (lf 94569476931722) (lf 116553870163992) (lf 94569476931722) (lf 94569476931722)) (node (lf 113813212455107) (lf 117659958689846) (lf 113813212455107) (lf 113813212455107)) (node (lf 876589) (lf 6493974564656153624584) (lf 876589) (lf 876589))) (node (node (lf 963870385950048390) (lf 10470088732) (lf 7674728333653995716650) (lf 963870385950048390)) (node (lf 12282388643) (lf 8412490002516081475612) (lf 12282388643) (lf 12282388643)) (node (lf 123159329734800) (lf 1117004865827602504) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007261) (lf 5903651734897633214476) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597587) (lf 3309861) (lf 6272640663966070390804) (lf 1597587)) (node (lf 53330676293649) (lf 981890277923356683) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 810742498040643628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 1103512759717183496) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3490133) (lf 7674755344256643710998) (lf 112711552966797)) (node (lf 10847144907794593103878) (lf 16643981319) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 98963160629300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 1103512764549021776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3892510731) (lf 828753601907441700) (lf 10403111059)) (node (lf 103915460010125) (lf 116553870278680) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 13690830906) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 7305658325498614562824) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 1008900883859898412) (lf 1044939579503476798) (lf 85232590831888008332066826)) (node (lf 9002857885867424759956) (lf 819740897981153308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 8412670172889455689804) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7231844329804901122060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 7674701299961603538964) (lf 11074084997)) (node (lf 1008911880453062800) (lf 13691314252) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557171361) (lf 918828887084433452) (lf 106115557171361) (lf 106115557171361)) (node (lf 23623114832) (lf 1103509461987557396) (lf 23623114832) (lf 23623114832))) (node (node (lf 1187975) (lf 3514795) (lf 828753601236353050) (lf 1187975)) (node (lf 11879637129) (lf 85769020735512) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 9150566944242804670516) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 5903624711100845686792) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 83417800140907063963435012) (lf 123151744958475) (lf 7674728330355460833316) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 116555346771992) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 868410) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 7305766411889671651336) (lf 2007221) (lf 2007221))) (node (node (lf 1279039888305635348) (lf 954862086377865268) (lf 8560226103384309628990) (lf 1279039888305635348)) (node (lf 105015642841255) (lf 7896071240443822080028) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 8412724220483030745172) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3350935) (lf 828750302432985110) (lf 1368199)) (node (lf 8338730055520019054755) (lf 1008923970718318603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 8486529189186280128556) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 1103489671851704356) (lf 15101206689) (lf 15101206689))) (node (node (lf 2214731789) (lf 3506547) (lf 7305649331493499338784) (lf 2214731789)) (node (lf 1044936280432230564) (lf 98960878764056) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 1116992771199549494) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 6272568599774962565128) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 954862087519248516) (lf 85765799510027) (lf 7305766428382346068006) (lf 954862087519248516)) (node (lf 106114751783085) (lf 1117018059967332376) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 8412697187890150195264) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 828743704692031500) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 100064886734902) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184567) (lf 9150503880653881835548) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577650887) (lf 9150593986731289870426) (lf 16577650887) (lf 16577650887)) (node (lf 3227925) (lf 8560181039900245147660) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 6125039689778361270292) (lf 1106053)) (node (lf 12819095707) (lf 119852807700491) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 8486529180390187106332) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698569931) (lf 1103464381204840456) (lf 14698569931) (lf 14698569931))) (node (node (lf 1663115) (lf 3162443) (lf 882806692101259286) (lf 1663115)) (node (lf 15369412773) (lf 1035953267949748324) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1008905279020417076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 134703463465030) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 85770966892568) (lf 936849888300892192) (lf 1204243)) (node (lf 26941055131661) (lf 475160) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 123157516910646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 1116978477548142603) (lf 882806693846089776) (lf 13745439023113)) (node (lf 169328347856932) (lf 6715425576528734748700) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107619411) (lf 1008926169741606984) (lf 6107619411) (lf 6107619411)) (node (lf 2105535) (lf 6493947545257412608012) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3260711) (lf 828755799856988180) (lf 872488965)) (node (lf 106113677910173) (lf 12886007872) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 7527091331768779194412) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843419) (lf 1103473177566429196) (lf 1843419) (lf 1843419))) (node (node (lf 7527046286980976582794) (lf 3424599) (lf 6272613645666841002010) (lf 7527046286980976582794)) (node (lf 12282290339) (lf 774704900767711256) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839556) (lf 112162266251316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365607) (lf 5682227753418909384712) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14161240211) (lf 9060286488) (lf 7674611236765148987428) (lf 14161240211)) (node (lf 846771849111306380) (lf 589848) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 14227767354) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 1116987274648551468) (lf 1044942878038360132) (lf 120407060603027)) (node (lf 1499191) (lf 8486322014807327686684) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 8412724216084984234060) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 8560009903114404757516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 8560172037099036901396) (lf 13221601413)) (node (lf 2886000675) (lf 963886874261880843) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695649) (lf 8412634126500250615852) (lf 141300197695649) (lf 141300197695649)) (node (lf 193520556703776) (lf 1103496267982045206) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1302667) (lf 3457383) (lf 7305703371390492999706) (lf 1302667)) (node (lf 15637733513) (lf 864785690750451736) (lf 15637733513) (lf 15637733513)) (node (lf 1035941177349128326) (lf 1026919678201331764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516339626131) (lf 126452897726488) (lf 8560226089090658467876) (lf 99516339626131)) (node (lf 16040468655) (lf 117654858416152) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1008911876090298432) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7674737322161552801800) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 981883680853491723) (lf 8560226106682844512324) (lf 88521223397525)) (node (lf 135802505322647) (lf 8486367050803601473564) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419007622332438) (lf 125358553464916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 7010555458514021908492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 7674566193072293806102) (lf 40133852274697)) (node (lf 29140078338053) (lf 14362402902) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 126455380754476) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1103478676869480486) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473609) (lf 3424633) (lf 7231871362397781671968) (lf 3288473609)) (node (lf 1044936280432214152) (lf 1008905279020367896) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12101532530700077023240) (lf 981884780365283382) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1621353597059760200) (lf 7305586267904576503816) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650343447) (lf 85771235688476) (lf 8560181054193896308774) (lf 30238650343447)) (node (lf 106114751766673) (lf 868376) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 8486511185782886891584) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 7453151215494289850380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8117414157133615939732) (lf 954863182198259723) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 8486457122796149047324) (lf 16711622837) (lf 16711622837)) (node (lf 16711950551) (lf 136354072559706) (lf 16711950551) (lf 16711950551)) (node (lf 3211543) (lf 828744804740546580) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 7305631310497920057364) (lf 1597573)) (node (lf 1564831) (lf 136347495383047) (lf 1564831) (lf 1564831)) (node (lf 34638576148527) (lf 126454307012636) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 1103478674856214536) (lf 15101305051) (lf 15101305051))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 7305766419586253045782) (lf 81000834017446539126980612)) (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 8043645206227906461748) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1103490773510832196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570207763) (lf 94560952975371) (lf 8560172043696106668064) (lf 5570207763)) (node (lf 97318390292645) (lf 954868679756480536) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 126456051843126) (lf 1679437) (lf 1679437)) (node (lf 1648378493358686254) (lf 8781370829800298774536) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1261025489527685128) (lf 94561892663307) (lf 1071957878195994672) (lf 1261025489527685128)) (node (lf 103916265447603) (lf 7896017197248293535772) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430150867) (lf 125351439925320) (lf 14430150867) (lf 14430150867)) (node (lf 140753999085758) (lf 7453178237092054122508) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7010555462912068419604) (lf 1409392645)) (node (lf 123705863938193) (lf 117656804573256) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 1026915279751823404) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843359) (lf 1103496267310956556) (lf 1843359) (lf 1843359))) (node (node (lf 647185) (lf 3440987) (lf 7305631313796454940698) (lf 647185)) (node (lf 15503646887) (lf 85766739034136) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 8486457135990288580660) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 6272523563778688778248) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29139004465171) (lf 116553869885451) (lf 7674638258362913259556) (lf 29139004465171)) (node (lf 3288719399) (lf 1035940071326973976) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 1026940568519524410) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 981870491076804746) (lf 98965375107124) (lf 1071965575314260038) (lf 981870491076804746)) (node (lf 11437512784544503578662) (lf 864776894657544220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 13691076684) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 8560226080294565445652) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 116557561544788) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 8412670155297269645356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2105569) (lf 1103490771094913056) (lf 2105569) (lf 2105569))) (node (node (lf 1433735) (lf 3244399) (lf 7305793443383040573466) (lf 1433735)) (node (lf 12416491657) (lf 1008900880973791256) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 136351522422836) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108525670533) (lf 136348502523928) (lf 7305703377987562766374) (lf 117108525670533)) (node (lf 12819226791) (lf 1117012562409111576) (lf 12819226791) (lf 12819226791)) (node (lf 1712335) (lf 8043735284817523802176) (lf 1712335) (lf 1712335)) (node (lf 2040055) (lf 8560226073697495678984) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 1035926879402246196) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925142) (lf 954848888547246108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134423) (lf 119861129461846) (lf 14430134423) (lf 14430134423)) (node (lf 3162383) (lf 891813890684928012) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 6493992586751244533782) (lf 9740205143286557491204)) (node (lf 10773348923200854310916) (lf 1008926169741606923) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 7084369478396991160372) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 1103496269055787046) (lf 7181459523) (lf 7181459523))) (node (node (lf 5436219409) (lf 3539321) (lf 7231889376796291186720) (lf 5436219409)) (node (lf 58827831877675) (lf 12080021528) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 918834386655871030) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712016103) (lf 5903651732698609958920) (lf 16712016103) (lf 16712016103))) (node (node (lf 84022336846697872777953286) (lf 963856091224653852) (lf 7305703380186586021930) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 1026926275271098432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 5682272791614206427148) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 1035927978913873974) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629418) (lf 8412679153700431380508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354475983060) (lf 126458870415456) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326231) (lf 8559964871516177481748) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p38174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6640c053598e1214329abc41504614d5698b88a2a6a713a43dac0630f694cbe0cc932ea6a31f7c06552b7a56e0aba475c90511d61cca5fcc09b17f220e29a7c66f0b194d260319348a69b4c5c423534b81ea02060318080a69300ec03c5347833203d419f92c0a68b018c96a52e988660daa960c06325d2231441c82ad001e001496052e980c61f3c3fe92e8a5bb4b7415953438ff22032963c01501964b1c3d852cb812a4b2a18fc25f063d4d06073858ca67f01b410e85e503194cf6104808b267922064788880911f21bc447533d884206b4436933b918a204297dd2fb01951f863f080caa5930ff406592c90359053e01c806301ea071403d87ed029d2d3e04a8b4ea6732ea421c431f812a0c7c1875337a63208c299ad3170fad4cce090817ea663165c3064303811a0c0a431c90510c54cbe03180f5040608c40bf87f910413306452886f0fb92fe646287da975323dc43a47b98f7222925a7c26506b20c4257ecb4f15fa33040a18ba8969f2d3c0a0814717f12d3e5a7814b159d4cb646287b6a657165495447c18f8222ba45ec58f0ca1218648288bc8f8b1f1443048f791f223da3f3c7e7019522a648288a8a47f0e041cc483d907a48fc1b35329858a0f72993d299072d4c961c08396a647215c43d88ff23d54c8642b887b11fe1de2956c10325591fb63f689030f914c7e2b080e8a5b3040496c531d920220f298dc2570d760ad241ac8f110694c66410931791e21f2a98ac1c504614c0e0339302a6270664118531180ca032c96f8184a61f241c430530d88620daa985d2990eed4c261a192b0a60f20fc9718368a60b013490c5303807201e294dc38125361dda3eac9030fa94ac69588368a603240c41f52dda5ba20d297fc24108c94bbe03392eea5fb08040e380cb013a4bee3ef89010fa54be6078831b06d14b66048804b016120c65c88ba704f2305a3dec04b009a07ea3dcc0cb0f7a1fa23d7c83110721ebc3dc87c7111a4b6297bc55f01d14bd63f180ca8f6b032c3ef87e30f5e1ed43e3888925b34b6403e52f391e22222978c839118a2232977c257055d4bb608892eb8cde0932974c079000605fa973c09b06ce4b963ea92e392062112970c0970ab603a296dd2db01951fe647887f8a5bf1fe496ec8f10fc54b6e3f2923102fd21263dc8848a5b3001c26452ad8122079495647f592021fd296bc065007603d40cc92d580f24abe06592af0f8d203e470880ea5a749041b352bda57a20c2968c20702fd4b3e48088309017240c40552cd866a0ce404a835b2597097c188488592022212964c80b258f240c3f052c5903a08ca0dec09303794b0e093818a8ff71fec4708836a58305fc03c92bf8fea4af648087c6a577240c3f65229812e48a295cc7b910714ade41c80cb0f721f9a0e0c09303814ad612b82ac838304bc0e052b386ce4ac60658843255f24043ef52ad80a602c2923c297248d217e04981c08f871f0c42f5279a4f22182955c26704d21d1a954c5b9254f22bc3bc87c18f8223f2952c2270ca14a8e052854aa5431d4c3798774a53f06a40e7529d915e0e043e08855073149ae9358860a5370e6494cc8f5109f2414427529791ea1de2948c74f25211efe47b87bf10ea10d294ac5930b714a4e3ac84c30ba54a461c483aea51f04ec1cc528d8e620e62945c26100654a261158650a50f08b43285285915616e2941c8cd0f8221dc21b52818b2a1832438c22d086d1f163e28871086d49fe4388859920e216293ec64f11522414464527b845a2b82428c851086e1efc43a5279920e213293bc37f073149d60bd83c0a4e7205c455c8f9115522ee45d8907102549c63af879e900b1f04402526f914e49b648388baa4d7241c47948ed8e6622fc47c88eca4d3229c459c9071165499e9308746a4cb205c931c8f910a14986016802f0d15497e3ae817b0ba949762048794a4b70d6418552598c5a12942a152578c9e163e47b88f9119516162c280d50b1d1a8e3a586a2a4ab1e843c352538b2616da928c01b005e12ba192c35b06150c2612f83250611492e2b4924aa49f17c42f68138a49b0e9409581648cd711f4335524b8bc2487a924c0970ac611f428e52478e9e0fcc20283aca48b049c0b2524386d24906418923f9202210a91ec569043a17c4325523b8f4a48e62038794a46f03540728246a46b01c426b876d09a948ce445923191c21fea917c4d70d8f1b1c3678746a45b036c070803284c309841318746a45701c42b184d4a453159428e52278f0a1812912c56d01d1488e3148546a443157c90fc2130c9548762a7857ca43704241078246a4330424042c06b0109485e0938166a42b18a42a5424f819e03741254249849e034412452138cca48462af858ca41f043c1bd46738af22214480889e8cd7025c2b185148cc719cc33587948cb7198c32d8794a41b1d3c14b86aaa403025c23b9200a4171574904c07108ea135a903c55d0b194816035855d09ad480e035810d01094806298855b0a2947fe2ae84d4a3fb0a841468032a3f718c42078794a3f318c43ca51f786ba0c328fac265061147ce3148794a3e31b748f051ef8eaa1de28f6c137037547ae3ab8778a3d3168c2d28032a3cf1de43958396a3cb4794387829719b9479614982971861478e1c3841507fd478613283590585477e2cb860aa3bb15d48edc4c309e5) (ReplayFast.packedGroup 6 0x4ffe076803700f14ff61a492f4a7f7039c2c353f98f4a1e7a9fbc21f085d4fd63168794a7e70ff410481aca7e30d5410f9390a44b087c912535b84aa0c149ad827ea7df059c0b7812b07594fb623484c6a7d7063401784d4a7d308cc04e87d5103d4f9e01b81c7266d4f9619f86b10e3548961b19224a7c71fbc3eb5319a63208ca9f0c56909a90ffe1c083fea7bf14ac04e53dd8aba161a331c1030cc50cbe1978794888b11143ca53db8bc213529ecc03109614f5e00384c6a7ab0cfc3589243055d4b1646792c4a6cb233c9b253d3805a0a8a9e8c157050a00ca9e7c65d0b194f363cb8794a68706049a181aea797086c9e4c5e503214f1e23a84dca78b0c4c05a53c3876e10ba9e0c26105454efe98b807ca77b15ac90453bb8ce21e529dcc0e7085d4ede1b193b58ad603a2983c33d260e0c1245cc6a109651cce45c8732a7671fd496853b1886210ba9d7d31701014e6698b8078a72708040e28039266d4e3e23a84b2a6ef014c0b78165016202e4016810724b20a8a41ec08d062a095441e5371a57e01e29b6c47b08f21d1a9b5c079257e4b429b4c85910994d6e4158840a6b30cfc973c0f100820c6c97353518222161a9a3c19925a1198e331858ca63717a426a52fda04209321f1c83505590f6e1ed873f07c54bc697884c8a56b019c95a483d867a20f2973c08925cd2fe60448bf8a5d302249c752b780ce4ada96ec06725b94b5e07792fca45f01c49174907811e4daa3d7c0690f5d241610192d6920703e49bb490186824ba247cc08f26b123c61a5937091df01a498d414f8236053a474c2032731239e038939291cb080c9ad48e384064d1a470c55126d12376044936c80fb018c03e407980c601e203fc06300fd01ee031807a835b022c0d642ad80ce0ab204fc089013d0c160468304835f022c0d741b1811606c2264c0690991026e044809a8a13023c28444c780d2131a266c0690999132e03484ca8563019c15842b580ce0ad2159c067056506160328184830301940c0418380ca060a0bfc06502fd141e04785068a17023c285409d81120272183c08d060d1436047850c916f23e445b485d91f22172401c8f91005205648288148f6723c43d948d991e22362415c8f110551fbe47887ee919f24049a847ad92021eb244bc90111b921ee480889690f321ec43c486990f621a242bc87b10ad206e43d881a900f21ec40348cd919e2332460c8cf118122e646788b8915f233c4574895919e225240cc8cf1031235e47388d69127239c44948d591ce23523ddc9070f7521be43788e4914b21bc452488390de220a462c8c511c5236e46288da905f2314417482391c2208a3d8c9030f6121fe481887e9053240c414473391de1cca3ddc8e90e6500563dd80148f6f1edc00a47b38f6600523d8c7b100291eb63d68014a66f03d40319336a75b0ff4104834708414e060339380a5a3048403292d0a74708049d1525b812a496a192c095064949563a49254a4971984925524d80b24932184c095061147fe03891fea757043490353a98222484a28ac0970a2902e604880b8816b024405a46a58e961a921d8c74f07610ece3a783b2a3e301bc8f84517812e145a28dc0970a350b0e03782c286230254188430b812a0c2a186c095061947d604a91f4861f025418744d780e2135a0c5c06d031506460368190832701b40c940b3812202ca058c091016102de04880b6831f01b40c7418d80da0632355c74b0d551a9e3a586a68d531d2c35445cb8e9a172a1d7c74f075d0ed63a783b4875b1d3c1d647878e921e1a8f6c09323d906ee04981ba8373024c0dc41bf812606fa26cc07109b1136e03884da89ab01c426a522b88fa48aa9d3c0512431478603791e0907b20f41825337a66e01e29d2c20f258701b496153a38116046c0e281aca60714f42c447cb8f9623c4423836a83eb03dc98141f383ea1e4c0f953a188160cc2810c4570f293ece7d981c7038a3dda7d9cfb303924082971c34101f610cc1b3483fa5c620fa999c20900ce0eec99952218cca48829cfc2130cc2091a9cec66f04914cee330824889bb01c426e52d382221622436c8c510d920e699d883888c71e2c3c9845c88b7118c3c6845a913b21bc44e48099202202295ad2b505fe4b4a5fcc33f01e24ad418b8bf8a7370224078831b0082026a996c015265a20e29ccc119032a05fa9cbc09304324e429cac20f01d147de04a91f6a407014490147e58096040404242af80ce0aba065c7e501954e4e089855d01d14e4608992f6a71f4bec04f538d86e203a23f8c8e10fe14e2e1898368a6f701c49bd5389886608c29c3c08d26214e1644287c6a707147c2bd535988de4d6296ed2dd01954e061a292b4a6ff221c44cc90311314df604a835101d1146604b8518a6f717a40c647df80c6032c3ef89010f8e01f400292b6a5bf043c123488981964b7c0c047e381961f7c3f1890111e21f1c444807b000e131a9bac0cb0fbe1f8c48088f10f8e22249ba84c68a3b025c28e537980de0d4c074537789da15e29b8c20901164dc29bac00700f94dce1dd92c0a6e304849b7c3bb26214d8e9b1851ca6db00dc04f536b81ee15549a953678a9e018c2379366a6d3018c9b3c4e709914d9644f857aa6c70094074536181ca03449a747e98fd2032a9afc0cb0fbe24043e3807ca6bb1724302535b80c6)) (q (ReplayFast.packedGroup 6 0xb648004a4d9502188c38a8a4c9feb187c1234ff3812202547e381c920693f5e18c83151fad3e5e048809306320c547cb4fa9812a42dc7d481c7039240627d4d0b7012202547b581c51f512a06540898c9fe318ac12081f894fb1bb43524a698b2a16e24e7c09701261884a99497d94d229f42218ff8928325f44e78925029625024e7c1430282273a4bec91b12d6051c4be4a7d9fe23d840e38ff294d33fd41fe8ff093d71d7493a49bb9446281c4dd89eb133206a454295390c4229a4a96838702960e6442a88af252a190c53e5539944626ec4f5899903522a1450380970126548c30e8a7d0b221684534896324d31d740bd81430baa49a42dc49eb940e0e1c2048091004e006404983f312c627ac86484572a7207ec0b5953b8e9a1e52a9cc62f0c4a29a454295378b2a051ca98c5b92a570e64a0ac8571161432604880270032024ca0a49bb8122009c00c80932a56266420483f32a6e54c44dd90c908a65056a0a81f2a193024404a809321922ab417f8f950636434a864c091012a024c7c890c7062e4322a9bc3f313d6281c1c3827105b24c94426930f080654dc4dd82ff155954de20495358122025419a55338b421872a98c4092a5f024404a8336aa5754aca9781c30122009c00c809501260fcc4b1816513d605047b1900106324012a97c1c30122009c00c809501260b641f9896302ca27ac0a08f63200e0c5c802552b9376024404a952b1376101c048809505b20cd2a96c3f313d554ae1b983328d8b1b143a347c388161f0aa2ec40701220254a9450b7812202540498f95216e072c8024aa98aaa5172540c1a9150126d6554870f136954a61b9833495372a6c3858aa88f870a3c19b43c18eae0f043bc87c311fd52663a79498aa4f1c3c50055258b1a151aa91c097012654862d3861ca6d31d5c1c3839926d20f02a8fc02701ae062a7d0c1cb038a3e82a58c407296154763c98464aa374afc0bf472d80ae02d2393c7270e5a174a135c26b04da1d1aa53c08d067a1f9a9bfd4a7081e02ca286c55508de13349bf850caa33019c12987acaa2f155c23786bb0999545607880fb1d71544e129827caa23041419180b4aa1f085c0dc550d821e0844074550b821e542610980e8aa0f412c2769044aa0b15ac26d55038aba1622a80c21106aa111c21751a188a6110c8d044c58242081c03287e125ea4c443d88835098a0ad2a7fcfe5007e41328f3c43710e621d442788f723cd53f60278084a9f71bd46d354f98de61bbc6d054f78a4614847b954f5975247aaa27d44f098d53ce44e8014a9e304440818f788997154427394450995539e22183b729cd53be3849436a9db00dc291809ca9d701640b554e98f4e1e52a73c211085e18ec069824ca9cb081c09081aca9c717d40b554e186aa10baa6fd3550af553769cc87d6a9b70b847af471d8e121c72a6cc09506b603a2a6bc1350c86217aa6ac11902423d8aa69c13510bd53463d887c89113019444454cf80ba00caa66c687107f1dbc3a34303867a0d9c41f8302a9970cf412a8315060953262ac86af0991531e10a812f032553162f094c38ad2136aa54c563295153062f08ffaa97f0e2420683aea97b085c1ad842ea97717cc25754b9a4c621d2a5bc45f03d21e52a5ac631015e07f2a59c2210ca152c61b98464a95f0a3c1d654ad8f521e520b7c6270f2905a60b7801b02d152ae40a88c8a95311f426b44b7815e0ce2256c4ad003e12daa53c1070169529602b853708ee12baa51c7430d5152862d085caa93f0a741d9549d894a172aa4dc405052e0ed2a4cc4050f29525e1c483b0a92b1294354486590ca498c91f54938482117aa48c8c90c9d523e3428032a91b022c04794710b2a4a1694288bea91721fc4505485a90a0e62a44c15f0b95521e3428683006552163958778a9071d2c3ca4ba9975210da11fc23f047203a2a40c161076551fe0a581d2a8fb4c3c409547b8702100aa3cc25f061551de1b9845ca8eb022c044947384560742a38c5950c2151be033888d25e64ae497a800b055d51b60478557119d51ae048810301d151a63c98542a8cf188c30e546588ea1352a31c0570165518628c851d08ee4852a2fc7d5110d517623784e928b71324a22d38500f918662b4820d0bda511430c823f0c954bde109811125ed51663fa87d2a8af00f407b945589de01f2210c34108661f9c4368420a8a718ac0fe5451807a138c264944fa70a01eaa26c61f0c5206ec00d80b2a897012c0595449812618f431b80e9004206eaa23c215025e06e2a22c61923d9510e357871aa88310cc1029336a87f082c1dd817ea87b1a84258543b825208340eb81b8a7c311d42f893e0a87303cc021852b013d50de18a8255260d50d60f481e727754cb699682aea867083c223824ca8630844126542f83d61e5236cc03b00f91b4e36986d90e8d50b63458746a8571d3c3ca542983da07ac9dd5427865a1e52a12c62f0f29508e240847f0e8d508644784c6a59302341a392c8a83f10341d6541d8c52150aa0dd2bd055d4cce1dd93330ff60ab2a0cc66f0b09114622c84510f29505e2ae84d6a82b05ac31781f8a827094c9a49411a57a0ab2a07c73b0f0d50361c483ac8463071c118540b8bd247fa226c44d0f29502601b84ed0a5601eca03d33501395016220842ea8070cb41bd539580da4e52a00c0e30489) (q (ReplayFast.packedGroup 6 0x374067824d01c201c4037858d2a7e419489186b3225554fe07080cf0b1a01b4a9e895aaa730384067806d004a005c9df84b30b1a256ca9c953d8332066c7fe5539a23a13bc8954a35951a255c51a89df13fe2974116953386fe051c32a94a38732498c465417d819e1d7c93f878515020fc407085f50b1a05f2515ca6d045a28aa0bec0dd019e093403694a302fa290c49b8a2513e628fc116817b20ed528e038806f00da45e48ec90b12256066449394a307761ba43ce91ce82fb16cc06e80cf049a01c403684e909de42ac89191d101ea06642e4894d1266249c4a19059045605f401c87ed82a21fb403c5531a77e254aa96c40d23f13f1e4b38fc6aa4f4c9442a9525919a1952a91c6250f294f9e49e8a5b045a289a93fd27f0bea1d7c92a80e101ba033c038806d00d61bfc2c6909b23763d24a5193e7032e412c2e491b5049a138c91c8a3f02f627caa8fc07100da01ac84c8f470332444aa51c957126e130c4a1545d853a506ea5183aca4ff1d7c92a8025002e1c0425980e1019e1634037927f22d14f9e036806b21363d240cc9116a77f01c403793438d021b9a991c701096549fe0358f4900e246ec07080df236a138c37f8a450d761c948e352758eb21ccc949526981c2033c2c6523980de01b421283daa33b051c94a51858f9a222c27384c7000e01ea8c0c33f256d45f63d782aea2b349fc21b50d58e821d1413750d3842a4dea866c25321970d3415750c78af242e69df88a2a16f48b426b506d8ad6135a832d0f909ce43ea81fc0e501aa093281cc537206b11dc28a502f8ed61e7a420c7b310820c12813c34301e24bd280cc20702420612803c4850e8d19ae30d866aa00b0d1415a4ff9841606127f9c207024207140ca93429fe32ea43bd48c18c7623027ebc70d1a013f4e697870d1a9d3f3e6df871518f136f63868dbc9f971c346d84fc9881e07e4a29812910bd29e63868bec949b159c242851691831d5446086371bbd23063aa87571a1e1cac3948fc9082610ac216863d14f229dc0748d3b1bce1c346d98a4d080223044334fc98eaa1d443a98de514f229dc3d1879f0c7e18f439180e91bce1c346d985831bce181c3878c67014e51849114a4d8b06181c0d48c05014a51845264af995f23f24565814717e93f260a0814b16952be657c8ba5028632f27e3c917127a052c49149679f8e259c0a389789f8f050c0a089ca9f8301b40c6802701d12306460860c9f53183445dc8bb03a13e5e2cf8f958ee21d1a7c7c7ab24713dfe394872b2a61391610894d895030fe44df4a75871a056c1d94a5f881e02bc19a4a4d8c52160c0528546941f015c05c4a019e56458c271916493f3456c8b3870922d927be3b089bf8f521e1a4ddc9bb136926f60488095053a0cda4ddc091012a0dcc4d3c28f0665267614783b49337506c03e4993a3123f9418b919c931b025c048922292fb050c94a4971880a0eb24b6c31b1f9125664ac854492cb08049f3495981b603342c6495181b6033404b80912a49252e7cc8319219524ee3898a8a924318c42a344ffa03640240e38f6e89fb23d4427923e84530fe44dd8229143a51744ce83f3127613f431784fe89fb266c4908387134e051c27e493b87e6266c49083870eae24ec4d38941828e24aa49dc3f30e9a13fc2049021219113fe1f9899b12420e1c27f896492574c841cc492585260cca17ec37f02820e62114c3f9137608a417e89ee9237102404880931fe10bf61f98931137e0dfc17e897109ff050427ed32307310bf64df837f12620244049840923d623d442783990276051c0fd862f141d08a61fc89bb2a3e024404a809307e608a420490c908a6110c27f952705fa0fcc20490c908a6110c27f80d9012e02440438095005213f4492891b12560c6c7c283bb1f8124ae84683bb22b1246e16a82c305a6246a492c091012a45f418d8fca92371ab4104841f124a3f3c7c28fc71fa23afc032890701ee3f3436e891b1fa52496356831b008242347999183230201940768aa922fe1b748c2891b8aae1c7c46287e689fb0fcc38784fc89ff024417f891b07fa3f5c27f491b85fe3e5c27fca0109fb2784991932484530fcca8f80d7019a009c00c81650452114c221844f048e264c27e84ff1ff225043a68627204113fe013801902ca02440d483fd09fe3dc418b903e89fb035c0668247089e110c22980270032059404a809309fa26f449581411c8a40140d489f90c3e408227ec02700320594048809501260bf40d48ff309fe3dac18d84fc89ff25044e7894b0282276227ec97d2072409c1dd82c7205d0bf67ca906521a643541dd831b219a0b1c863422987e60fe44dd951f045225b417e82ff13190bf64b582fd264648fa17ec91b019a006404a82fd20da065c0428f0c85fb06540cd80851ddd08a6013801907e60594a8f809101263ea417f82291ff2401c7bf8f8f032a2562114c3f30452009c00c81651f520bfc17e80970126548c30e89cf14ea164452f8a0124d2256217ec027003205947d482ff15010bee80a81c71ecd08a6013801902ca3ea417e82fb05fe547c5268027003205947d480970122021c0498ff91282189c31690071f3e3dfc7c794d500ca080c0ca895112762494114814909fa273c4a544fd89fa13fc9635007862e0c640e590b905b242ca7fcc09101263d8c18b8319200e) (ReplayFast.packedGroup 6 0x1ac111898f1e8e550ca13935d208d52762e685faa84f088c0358071131e3d1c03693e3a132065c4ad5323a9ba027249bc1cb126d3e767ce90bf03923ec27cec1cb038a3e7292ac7310e56174a54cc7f502fd263e4c78a37828a180a4c7c98f09da088c0a2807100da256c51b8a9926ba428c810c19922352a660a280dd019e091c327824d03d2115ca9d8604946f088c4c7895b00da2a645278145146e181254cc19b03325302527c07100da28f683a8197203d28de3a680dd019e091c3279020945704649b888e494331504a1349e38b3e18b4a4e49b180de01c40358f2f069a0d2c7ad879d1e9d263e038822300d601bc797806d1dee15cc2bb814501ba033c30185cd131e3c5c123824d08863d3c10583bb069623c478281d903ae3b1476e808902324c424c7c14500e2088c035860500da3bdc2ba898f1eb213ac7a8935d1dba06544af89390dea12944a9498f8dda0514038822300d618140368ef71c4e15d42b78ab1149e256c3bd862d032a089c11688f51dba263c51b884f0b92058420489e313e226c41ce831d0f2a115479f49f1815e152a111c1450c0a28ac51e8a2b09ca15d452784df09ce15cc2bb822312b52456221824c8447051448a8ab10ef623f4402822313e2180a111c06f00da01ac7768ef5033e1294111870305ce0b843568ef120f63baa4f8c59f028a2ac43bd88fd119a4a944c7862d100a23d442789f1034208841168a3708122a642e5816113c648fc50c507b84a6460254cd35d094a52d454c8713136128ae0a28ab109ca1dec47e88cd09be139c035954b1eaa4d745158ee2a0d705143025021849a18bc8105051917a1dea77fc46f0a0d291606e802110bd290e1d3840907f5279e4db89e704f22a7227ec4fd0ef5290651f8ecf1d66071c7664a3f947e3ae40e48efe947f072c0e28eb6947b139c26f806b1e8a17240368ef31dae1bb40a28ab10ef623f44668a2b92b627c60ca865092eb0374067824d14c124de04e93e302a1051606e80cf00d605f44ba81450f0a291c49b824d13e2139c26f8f450b9229844ad49f18f0a547c4ad493780e201ac0128017126e3d1c9919542926f01ac012801709ce137c82847afaa863d1a0a2c97502fa0374067807100de01b44ad824d0f5e17343b185f5147e27c45158a43126e28f432888c91152291407c8643148229a40cb814520f241d483586b30995291649b80dd019e0934038806f00da01ac78e8f0b1e2e3ba435983bb24aa2912515c0dd019e093401080172a92551caa5819513e605ac1fb8a2780e201ac7a384e51e9527ce038806b144d27c606e80cf049a27cc4f895492a8d289e77184e51db91ebe4ad8a2b144e1eba51fc3f12a891ebe51f8a2b01ba25d4067824d02fa24dc07c807100de01b483c907520d6154435987af28b641ec157545b80260014a2d507b869a0d2c83d879d20e128fe51580dd12ea033c126806d00d628fc49b8ee8947f28ac4ad8a27944e05ec51f5255a9c63c4a513ca2b0ebe289c92a4a2b81ba25d4067895b049a05f43af92552a92551c515954b02f60fc44f8554d8f3a0f92aa5c07100da01ac77e84e51ded5526038806d09e2139c85681992249551e038806b1e3a139478b55458ebe495291cc03d00f6126443f87c892eb25d44ad506589da428a828d3231e8925d6a9f8785247225d276dc06b1e8929de0388a7709ce13b48284a7780e201ac76e84df1db52986036806b20c925d6a9f878502fa298453b897509ce13b4038806d213246c40cb85c9208d25d653085f52a7e1e143d4874901c203744f98a3f02f6192c310925d14860374067806d048e25d4113906e94ef29842fa953f14ee280c0bd878500da01ac7794a61aa7e551401280170e0212cc3c28a4700d6298454c84931e8955160be953f0e021e14012801709665514523417382ee05cc963554580e2550e27384ed23615506a2f809c937f1d941f789beaa7f1d7c5405539828e16f2a99d3490f8e0aac467545188d251429f3d34d06d1419653690651dae01b4035927f832a3bca832c06d14da01ac7884ff78042005c0b3840d02d529b6536819903363fda536d01b032e41ba4efc2b50ff606124c5c9df2a5a262a52dcefb032a3b8251ac1972135289e1f889f28c9f0374067824d0812091a0bec75f24fe1e141fb8a8107e205f44a689330c9e249a512c40f2969193e491837f00de01ac32788c911a2213c43c839704e20bc41b28435082a24b20beca2502fa49fc1f8875f0f0a2a041fb807100de27c452d822d13b64f9c5369065144e28d4a71c79d0dd129b607080cf00da01ac2fa8a6d02f6163477d53e780de01b40358021002e3bb40ca817b1da6538c536506580e201ac010801702d64f9c0a38edd0d663b8a52dd27f0ebe1e145408a36944f01b40358021002e05ac9f381471d960eec76c49f193f608b44f84a2582fa0374067875f24fe1e14540824d01c201ac4e5c58d1e3505f693f83f10ebe1e1454083f700de01ac512817d129a24cc4939539124505f693f878507ee1d7c54083f102fa28944e59065148627cca9989c293eb213c1cc49cb80de01ac4e58a5b13ea289ca9cc65506fe2324468884f10f20e5c21c827106ca0bc2512d06524fe1d7c3c28a81126f290c49b822d14494196010801724fe0fdc0be816b01ba033c3af8785150209341f89539146a)))) (q (q (ReplayFast.packedGroup 6 0x22cc2e985970c6e251a362c4e309da122432e807100da008400b94b5215619840b5816722460ea40e180f50332080c36291528d7b11cc091865f0cba01c401280170d7a234caa191b48d7b048c239865f0cb21af44f9874d0be617e44a1895f0eaa1e541d38923125a28c6990923e93e7008400b8ff7285605aa4edd11709ce444a48ad11b09ce4472469c5c911a5244e7fb879491a73c1c25746c5a6324d2235ec0250042005c35e85c9096612bc0b581670e96197ca9646bd80e201b435e84e72146198481046bd8cba429433081992239174632e91b48b9f0e9c3ca447381862a42238c40f1355096e47a884f24ed048e12d812300e201ac76e812520b213c482d90470f0a29dc725806d1ff6030c06e80cf0c0a25342e28199203e193c97e425b824601c40358edd00da3fec330901f0332256a12cc8a90b79049632e926882470384067812309ce13a409293cf20bd049609180c3024a49a427380dd019e01bc0368ffd209640cc4a681992046093422183ed209e0eec4fd41258246138c27484e700da096c32e904b0f0a198481180f52a7a01bc819806d1ffa250c484895f0986173c2e884bf0eea23cc0928259069a0d2c83082778f3a413a12dc5f30b9a01b4319865d1ffa415445c8661205a2914811901101ea54f40909349257e2392091c12304b617dc0a2425b8246030c2e685db0bc618ec035806f1da601b47658ed700c2244c4a68a9324d23b844f9855109ca11cc23886c51e521f9c772884904b61af425e877511fa20140d082e71daa0b847688277146210cc54342779226018421883ed07e60d9c4fd89db04e609dc0b9425b9226096c54646c581ba033c03580fd01fe3b3c76a8453049911c6036806b1d960374067820b04063b6448a8ece84b701ac76b847300de3b4c0368ecb1c2a018479484711dca0df43624123946e01ac0378ed300da3b2c76b80e10cc23b3c101865d1dc229dc4f9855109ca137c07e87850246130c2e785d104b611cc12c8089011e022c7598edf1d9a186c81c447380d601bc769833f05ce3b5212dc06b1dae1e140378ed304a6096c0928ed111a623cc35086990eea2a7212cc203256d049612d82590f75048e035806f1da601b47658061122229ec794847306960eec97a931125e600440918125099a1af435c8a8e88e701ac5438ee488e34bd497984cd002211cc2389311077a2a3a794c6bb069a4bd497984cd002211cc2389311077a0ee4547c7750f7623ca543c79d1db11ba634d8a870e162a3a061c0e1019e01ac326898f0dd2030c2c68ee092a7222c979923125ea00240c040c38c9a1ba44c780e1019e01c403580c30b1a3d5a061c98f0dd2030c4a9814501c2033c035858d1e524d747a984e129b5255e2708f5292a70384067806b0dd2263c2c68f488cab257c3bc92a10ef61d444ab86ed0dea54c2061c6e9131e05140618655119623dc40181a129821bb42708f5d0d66257c4ab86f50ef2254c3a893bea9831ba40a2898f018619544658803034223dc3bd895e81871ba407080cf0b1a030a8a7c6810d493d76037806b26ba3cb2783c021002e05ac4f3c16712171d3ca964895912a23f2061c06b131e3d240a2935d1ea611a402484e11ebe242c06182e71e81030e036806b1df6080c0378f3104a603ec06189e6921701ac044808b12123b1c783822703be242a4f3c33f00c21f843f391810f624ae435e86b90246049415687bb02e623cc3ba895e818701bc0358f31067e01b477d80dd00c2008406184c10aaa0abc7ae88330f620484783861b10bd1ba64c7814500de01b4a6086e913ce4d748a7955109c6555407a926922e242941298199269224243e382e7259e469419f890509820abaaabc08b25ad55560a2935d01c20374067806f0b1a44748b882e72aa6091c0f291a50862070c9ac8fe8aaa3038406e80cf00e201bcaa8858d22ea448c1739553048e07948d3843103864d647f655518dda051407080cf00e201b42c690ab0332547c4af514fa982279c4c7914f09c60b8407080cf00e216348a9514f8dd205149ae898f01c2033c8a794c105c2279a8a7c58d229d553e44c8832aa930d2c9b949e78dd2263c4f3954909de051407080cf00e24d742c691d0aa93038406780710b1a47624f3c98f01c2033c27184e913ce16348eb49e78dd205149ae46e9931e038406789e70dd213a42c6905ea0d7213c1ce46e9931e0384067807120d51b96374873b0dc9279e4c780e1019e01c44f3906b8b1a41624f3d4c1131e138caa4926920aa41ac2e2954f13ce0b8481649e78dda55440379033007601b40a2833f2aaa555ca8f83f313cd555e21880f70626101c1b38795108e115c98b90232a7a01e2aaac06f20660cfc07b825300da3ff4aa990232a7a080c9a493730f8e413c967879d055e1aec830555381ba033c126554f80de40cc0a280dd019e1a3425286a1205a00ec129954f062609fc4158829108e1f24173904101ee0cfc1b38079086208b41269022aa9f1bb40678017016a3de4aa7831b2aa30b9c820554faa3e26daaa4c025002e1d343a584b31c9154ee7b282031ec153064c780e1019e53042c6904aa983263c0a280710c0a1724a605097a12e0664888551fa4ae1deaa71d4e309de138c8de54e3a36213a48db54c1a4d252d68dd942789c646d245cc025002e22e24c7c14500e2) (q (ReplayFast.packedGroup 6 0x3c9c4c7844d09e23c1406180f500723b64796498f8c9a263a796c07100da0b9c8564f2984064cda793cf05024a1134061806d00e242ac1018119033603d401c8079140b28143e387c90c9a1fd495d88e502a217342d985fc9e0b049406180dd00e200840e181c51e0a06e48734f058042070c06e80c3089a13b427881b91e093c1e2e284ae9e0b07140e1819b01ea01c4067806f00da018400b8f9d21a2436483390df21d202cc101853721ca0b9c047854f21ae07d419f92ae9db3080c5024ed383e6245a762c98f1309290e06e802103c606e249ec0392731199e99a81f48b9f06e47ce444d80e201ac06180df019e389c7a3893d1da63c5c2e78f051eae199c76c80ef01f63b1479f8a43089a500a76cc6670c9a01ac038806d1dee06547138ed914853c16326806b00e201b477b8203023206540c087f91042389c06e80cf01fa08cc76c81c3039607147628f05289a3c0e32f87948b9f01ac038806d1dee030c7a3893d1da63c5c1018119032a06043fc882124d23d5c07e898f0466070c0e58ec500d601c40368ef7040604640ca81810ffa21242e78f031e6d173e07e806b00e201b477b8203023206540c087f9104201bc79780dd004202341a288890ae6173c1194f03819e005c058831300de01c40358f2f06463cfc19f80fb06d13b7e0e58ede864f033c00b832701613b9604682570f613b7e077809c9da701c4035806d1dee046471380e1019e3b4c33095530c9e115c76f8f5723f2161a76fd55300d601c40368ef708863d3c105806f1e5e114c79f833f07763b4c07f8edf262223c40448f0503b23b1276fc57315213b4e067939e9d8f00fc0e481508d6f009400b86270d6d24f603580711d8e030c0368ef7127a06543308f16927b3b1c330806b00e23b4c7ab8ec70c9a17347a380c31e2e03f476c893d0c4e197c76f493d80d601c47138601127a1e9c8f94edf818601ac0388f471d8e193478b8ed31eae03f476c8e270f293b66035807100da3bdc101811900de3cbc06f80dd00c23b6411988210ff223a4a1f83b71e9e10ec2174ed981ba01c403580210386173e0e285ce9dab072c9f44ed39d8e01ac038806d1dee030c3378f171da306544ad493d927a01c40358025002e24e4257848f1ea124de01f80ef126d3b363518ecb8e82172a763c5cd146d38563028603156318b454ec59f0b952a4e038806b150f3c5478d84df1e2d29ee4ab8f5509be3d7a53bc2e71e1d29cea878f00948719b43ca4a3980e201bc3b686e6942b01b40358ef509be3bea4abc4e512ad28461dd88e2940b06644f9d31900f1275618d809e93a31a0435149b18cde4442226c45508991ee63dc857c928f17143ca494384a60ab2496c2ff23c5244e76b904709ce412a3e0c7c10b6d244607b833f119e22243e3800300f1234e75284ed1d3d211612b92b68f6f1ac48664727868a4bba362c0f700e201bc8988fc500760c6ca6e88dc8d7b082c9b946b78c5212ba2e7c1b91e0911ce414884488db0cfc129831b25d2027c26087d7106a0aba1d3c0df00d6008c189830b074e3aec18a8ebe877b1d5c1dcd30b24ed0e9e18b831b1e41048e01280170e9a1d2c25940c388e61974091847301860ee41de86610cb2197c23684df00d6009400b85cf074e234c7a245cf80de01ac012801711a63cb21d3c551004a005c2e78001000a234c362806d00d6018401080171eaa3bd478a87950f0a080c07e83a70d7a05941a28a4325ea0edc1f145cf8d8a1adc3ca87850b9e1af2362c021002e1d3c36246bd81be01ac010801700460e9c7fb81650b92103c1858f348d6f01ac71686b71ea9173e2e782e70d79173e2a880ff0e4e1d3c2e7472784ae0d14046806d00d6008400b816b02ca1d342e487951dea07845218f03076e1312362c74d02d51af60358f3d1c3e1ade2e4891288db11cc32f86590246030c1dc83bd01be01bc03580610042005c0118e2b1e623d247af878508da17247a98795074e05940e1840f148607bc18583b71d8e3ce402182e717f23d02236c06b1c56197c32c8912877b01ac012801709ca13847a985c9095e197c78343b9818611cc091807100d6009400b8f570cbe0ee427588d31ea10ee61dc86bd018601ac0388f471eb21e1423986611e2e048c2e686010b923d441de8ab10eaa1dd447a88f3109e22cc2e9859713aa48fc50a43bd80d601c406e89b101fa01b477b820300de3cbc7a380df019e01840b083a928923c9c782804904a6022c09083bd0eaa1dd447d88f311ae22cc2e985990b2e1ecc3db894725ea4ae40bd8553056a1c9c35f43bd92be26540bd8225140a0f9c51c43b9818601ac0388f471eb21e14239865f0cb2048c71383b914f617cc48943b98d7a030c03580711e8e11cc3308f1701fa048c0378f2f00da3bdc03086c5077a0ee41dd87751e9e23d447d884f112613d431d8911128626c43ce879b1eb6154c35b88eb08da24b41d48f270092094c0b9492d93a248fc50846b780e201bc33a86b70dd629ca362c06b00e2198478b80fd00da3bdc10186c51e9e01ac038806d1dee0374010863b13621e744888f5b0aa6217c98881211e091b16035807101be037401080230c76284442f8f0507fa0c4479b46bd8c6e11ca061c4730246030c038806d0d7a13b427784e30d8a17cc2fc865d21561984891819912be250c3aa877511e6) (ReplayFast.packedGroup 6 0x384067807109ce13a40be80ed01ea093ca7191c51fca446429e848b8cde161a127c17d01ea03dc076841d09ce138c127919b232e3f542459104849f05f407a80ed083a138c07080cf049e16242c6848d0a7a26c2246c66f1f55093e038841d09ce52d40be80ed1fc60c9c061806d2136046407a89db00de45a474c803901be033c16e914704a61134228837b015e0cb49dd824e889b033c0128017096202d4246868d06261fcc417827e864f009400b85411e0d05f6061803900f2107427484e7018600e407080df019e01c4037806d00c2008c3e487d5064e538c8b5909d238a05f433781190b0e147c298853d23863f94237809f1dca0c4c1859188864f1f2422684bf064e030c20e84e700da426c08c92bb0faa00e406e80250042005c2b884af091a16cc7f181511d8e070c279457181ba008428f85371fc602740e181c909e706e486d432781861074273806d2136046403791690f924aec3e3803900c2009400b91c1011e11bca8c8ee5228e461c45c86a10b661714258815103860c9c2a344bf921e05f60be80c300da24243e387f50f921074273803900de018488b909b22d223a41018119030212ec25f84f30f6105f620e84e70cba25340be92570ca913ce15388ce889b107427384e30ba2107427184e724d246d220ec44d018601b4038841d27c512360678025002e02cc25781c31e4d122e09180e1019e005c331853d26fd1076527812301861134245848d007201c4036890f0d7a1e14170841d032e01dc849908309e6427c3628f8b0cf615c40ec811b20cd1b16036807100de065c8448039019e1afc0e1939e8d7f0c6c129833f25ce026c21887d7105620d4a8982ad072a0edc1fd457180da01c40379089067e048c48790ab019e018400b867b03b215c48338811101e022c10488490196153c1b490a9062614dc05a467b81ba033c00b8245048e02c43348f8e8ae301b4038806f21120cfc07080df00c2008c0e181d920ce022c10493f3035e42443039039061642a4189854f256610c42e744f380da01c4037908905c2420c129833f024603740678443126609141db81c3055a20cc3ea809b0b9e3e2a04dc31b0135107622680c3091612340388a4f121e1af43c2803900da13cc07c80790f8e1fd42b8841d21260464a1f91a11cbd15c6038890f0d7a0b84246803900de457c036807100de422407c890900c201e43e38e9f22de0d0410588cf0ae2153c49c86c50a6e45ca20ec0f912be1bb41108039067e07d43e387c90f9e1fd4967882910920b8449183b70eae1dd447d88ff11ae21e44998a9d083a10dc1b5441da59e0cfc12982af121201c403680610776107435f867b0cee546413f828102360c6c09f90671f16076448b441d86d6154c20e88ce953b01c4036908322960464a1f493381be0374493c443085d248e038806d124e504c15683ed07d2420c0078933124650fc8f344f3818611342458071149e243c35e878512be1bb4244848d00de45d48d384f3067e03dc44988fb05c21dd48a9875728251af62468a9d032e1af474fc4431cbf1984aa946bd953a01c40378e5f22ee47648d491cd067e03e435e4e5f80e201bc2789175234e472c19f80f70d792a76038806d215613c48564a4f891611340388a4f121e27ca527c48b018604ec06e80cf0f0a293c91382470c0618bc54e4a4f889a01c4061848b121e293c0cb88d301ba033c33486710f2a113c12285cf081e485448e87151271293e038806d20ca42aa487c0e1019e4d3a246c90f05ce12324f9c9f309da13bc8ec49f3a3a213c48e9493d85b21a92487c2e708a6554c334890f08a601c406f80dd019e01b40119553048a19bc3388795081e0c2c16c89f309e242ac8a98fed127a46424f9c07100da42b48aa91931fde24f60cb83191239243e22982e7091a173e06e80cf2aa650a4122448d80e2048c75384ef1d3d122e22680c300e227cc889848d2212122c49e832d121e173c0388e5f01c2033c27891230cb6161a487c071121d24f603880cf002e02d4487c90f0b9f0b9c892448b80e201b483a811900de43e409d8a4f0072018401280171f62022407685cf127a1f5c04e851f05b243bc9a482530f921ec495d848b02a2446c2d984ae927b01c47d880ed0276293c49e45cf80e2070c2e78f9c940b082caa445cf804203740dc448d818601c44f99113089a0374010848d0386173c061844d13e601c4889848d038604ec527806f21f207d43e78849067e03dc0678017271602c2487c4f109de448c29e911a891b01c40369075023204ec527806f21f207d43e387c910524aec3ea80f7007205442d98a0522463b6488d84ef091e1234892809d1f620b848779519011e243c29991209db301c40128017095e147c29e809d1f612816037807121f2037c0128017004615bc27684f1122a449445c84b321de1a34129827f06260c54185910093e7030c226803900e201bc03680f5033604947828ed913e603140638203040a426484490ab212613b4278898f03ea428c85687c70f921f443c292cf2576229450285b302a2003c08e82ad0782257a502c025002e12bc28f857c93e71134061819b01ea00e4038806f00da27cc8ba90ab234e046450281f493e71134061819b01ea00e44c789f29e4f16cc0a84ed99e0a113407a80c3007201c40368f27131e3cb476c90989e5b))) (q (ReplayFast.packedGroup 6 0x10740be8015098a1b142be878507c51b160be84c50cc2048c3c286050f7e193c4a3467b8b2a16da2f1c657129915f607080cf00de01ac03081971e163c6c12782e71d723c3c01f95150cba161c28f87f2898b00540be841d01860e7c4ad8197098a0384067806b0bc61efc4e544c58246065c2be85c50f2a0384067806b098a17cc32789ca898b065c2be84c500d6180c330865d1e3515f6091806b004a005c25984af0cf615f434093bf14721dfc300467b8f0618142f1c66d0ce23c6a2bec06f00d613cc2be86b31e62243c785457d94ba051c0a1898a89e701ac7af890f1e3913162fc814487c7253432a83a7aa4a23f21cfced1018500560618ed100290ca601f8ed4844722942be415586520c2a00ac41d09ce030c08c817d027601ac1118015074e551c75c878505ce180c3028f0f0b6603fc0aa853713c63c64047846f09e61074273806b00de3c2c19f817d2a8e1e140618119008a0e7a0aac06b00de3c2c19f80cf004a005c25880b501661a34350831303863c24022825304fe209c416882b259e1fc442382ad02aa0d9c1db839508620fea1d3c12301ba033c0128017048e193c3df83a7128e12ba1d3c12323f10056111841d09ca139c091817d018601ac35b80150ce20e9c1f18ec8874f048c17087850aa20374067806f00d61e54173844f048a173c207840d03b63af475d8ec107f60e9c75b804504a603fc19f83b7121a13121f1c67b0482173a00ac6b709ce048c067806b002e3ae400a80b50166103c781401589ce01acaa38015008a13ca00ac06b09ce3ae429b8f1908de023c0378f0b2a8e1e141738f0f067e03fc2a8856f023201841f192590d42180478485cd04a600543d8817308db20cc15643e3811e01ac0378f0b05ce3c3c19f839f80d601bc78580610e061ab417086c51e11088e20e84e70ade030c08c817d00d6026401f80f3073e088c23686612a8e3c64291922300d601bc7858061004a005c25889390d423c241f18a7688db1714091846d0c9e14d63df879488db17142738025002e11b425885350bc511b604c856f0a8d088e061841d02fa0e7c2e2803f09ce048c03582230f82147c236864f2a8e0b9c3ff8f0e88db03cc27387950f7e551c17382e100d63c3c0378f0b01320184784833908d91ffe273954700d601bc78580f300c2256c3f9c3e309e51f061118025018610740be839f0b8a00fc27381230232005c25885350f2a178c3dfc4572aa5178e00b80250962026403595470d420b9c78483391e1e0c6c4d58575134514d6346808909ce01bc035864f1e16551c35082e71e123c3c129833f063609fc41392cf2a3212f41574223883a139c3f98661044511b618d83e31239088e061841d02fa009407082230c6e1452111c4e700d601bc78580f3007e0264030851f05ce3c3c1708f0907c6088c30d8a4487c7094c19f89d508da1f5c0bb83e2873f02642738123004a005c25984af0f7e14d43e087ff0f0a1a6c30086610cbe04ec8f985db0bc618cc3a38a45073e07cc4b382228fff048c273802501321efc00b84af0a6a1f043f9c6612a8d1f0630287850f06551c32787948f7f009400b84af0ade037406787bf244618c430282470f0a551a3dfc025002e151c25746e98f7e1dea00ac551023201ac0308f192a8e023c23788b905ce3c24787804504a603fc19f80151112223c10595171e261e7478f46c584a64cb235ec65d0cc7181c32545d185ce24f22b8c61b037513ce1708f08897f080c07d8888891b0edca5e444d8e963e3a154c4e309ce13a401c811900e201bc030891521f644ac2268fb5011203b417090f104a60aa49a484bb29a1113622682e121e1113603790fb00720184129844d0a6e0b9c893910b011e11bca6881f48553094c04480ed26921f1c3fa92cf2a32060425e80c5055d0a9e0618119054e171415488e5028a5272154c0f500724dc2153c41d09d2139c271817d0186037401091d70f0a0a9c31886230c5a06ec2fd90e10b9a3fcc0e2899512f21dec2ca87c0854f05f420e84e309ce13a48eb878500de45c410180f5018600e408c80e100c2009415386250c5e14542fd91d50b9a023c2aa846f11ca22243fb87ff0f62223c15484cc854f05f420e84e309ce13a48eb87850186033c00b80b31fd2072c4c2951f1329088e09d806b147e3b4a0bec0c3027605f4530806b083a01b41118ef309ce243c51a4223818605f40cb822300d6030c09d817d14c2107476d84df121e3d22111c17d018604ec53082a7004a005c25f848d095e171411144bf82fa030c09d866114c112360be80c30276298406e80cf048e18c411142a78cc225d2111c06f00d605f406181971e56388409d8a6100da193c3ca844b07b63d0c1dd8a0282fb0a9c0be806b083a04947a484df1e8a289c0378f2b00e201b43308223091a27ec1ed879d0f363d341f086bb0e861bac546448d80d601b4779806f1e5601c41dd8f430f3a1e6c7a686bb151a1ba437542a782fa01ac0928f49144e10742a880c300da3bcc08c80df01ba033c0308f111212080c07e898f129a12343fc88e9030212ec15380cb104608cc0e181c528923c02153c90900d601b4779811900de3cac030833f054e3cec3d9804505ba3c92246c06b00da3bcc101806f1e560184010882125ea08cc1a581c3038a29cc7a1424f81c2033c981417d883a) (q (ReplayFast.packedGroup 6 0x16ac3a34d9d8b2a51c493785b6995b1c2c6564d758296051c55e4d638e16358a5fcc70b1ae9231e93688c696f3050c9954a7b8b2629ea5b7d2a70b792c8e3a494ac9573038c126458f8b1e1dea54ed47b24f24c92549c37306712a4637e86a4951b1c2c7054a7b8eaa4aa212dc25b23d529de14f86a894e708340744a61828e052c5644a5d85261aa24e1c0151385293e14986aa948b0a4c3524a4385260ce251fc227164528e65b7870b16f128de11581ce946b08b455c4a278456195ca5581ce942b27c46c34a03845636224fdc9bd184127c63858d8093ab083412549cb86ea0ce24dec70b183526de3858dd693634a342dc49ab99b21c2c66e49a981f2431a4d1c62b1f91265602e943c931f0a549e8498b84124b224c2c06717f1026e07d809a865303bc194497f81f246124bcc089204d132e07c84ca92eb087ca6b49678ab2510a4adc34b266510762b7841c824708340914957821e50ca4a6c04113a9251e2748956927b1d347cb49398dde53ea499c0f327bd248e1aa950c923b03cca04491783364e4a480c0fb120123e62aa88f891df0d24477414f8336053a2b8c2190ae1243e01f8ede921b18c44f84909841e0632474c12f21a523761f9949a917303b446e46b78f4a1ada184c35b061120be20589bc905b1e849384827a322463c2718f389023015415147ff8d7614fa3f9c08b011a51ea3f1c0d301aa0c2c01885168f8315b41ae80e88f7f15a42f094648f0749941cc46c58df61e1c37186e10ad21784a3282c70d4d1afe380953e8d731bfcaa246b7884a40ba333c7e300020034a2746558ed24fe2327c7430dcd178e0cc95488b9f0c54971457d8ace0d74392453fa8b645f229ac257200913ce02c816c88e3113c70387111b7d113e386870b1b75107627389f2873f368ca7c8d9c864f094c1a582ac854f0404a25424f8e8e4db40fac689006505f623a91fe82ab1b2c836414584ca496a024c04909d61a5424c412588165172091c1dd1fea06ea070c25d0585037602b80b0818701440424061848e3e3c1224025803e135200bc6bb21950056036806b002a05f420e814502aa018400b8e171dd2243c3df81251df6552c4a39226802f01b407080cf004a005c27184e70246030c2c3812520ee12bc3df894681870384067858d09c6139c061812300da14d483b40c381ba033c03686310186091c83b40c380da243c29d907280c305540a2806d002a05f420e80c300de093c01c84e709d2066c153851f00c249a484590b11f1a0b9c76f8667212901861538061064e14fc092406181c2033c2c684e30246066c07a84e909ce01b40378061024a422c858853705ce1e548579095011e155419f81f50f8e233c102879721410a9e0cd80f509d2139c01c806d01c2033c0378025002e161c092908b216212c434686a105ce421484a825326921f243ea8829013609fc9e28f8c849f01ac00a806d028a49a477d898f152105560a28015083a038406781550912138c2c68a1482ab05f40a2864f00da01ac00a841d0186038406f80cf00de018401182a71dda3ba40aa8ef5073e3bec2c3824f0a3e14c475a8ef9007e15542378edf0fa621ec2838607148a3b9c96b834506223bba1cfc06b002a01b40378eed02fa107406185512a96263c07e82e11dd6011412982e71de20cfc1cf8eb51486113c773840f038a26121cfc98f0186072c18d84711d890a9e327806d027600e427384e924d242c4170908520ee54f407a93490f8e1f243ea839f259e01b4037908b04a60cfc15784bd01363e3452190690116046ca8c409b8396026a091c06d0246394a0a2c65d00da005403581451df605f420e812502461adcaa5878501860b9c77880ff00de3bb419f855101ba033c010865f0f2a05541538f8f081e102c12281b91f8e0fec7748ee70be60edc0e2820125ba130c4bf42a7802a051420e812502461adc036806b1df613940be954b0f0a030c1738ef100de3bb41708eeb04a6197c3ca8155008a03fc19f855100c2009400b844f1d6a0c6c4db82a7135252ec2f9851f0966275434684c58fae20ac13f444f82aa033c036806b00c2005c52180b501623b9c29b81eb02363be4774846f04024b1a0aac0df00da01ac011808d01123bbc0aa8eb4854f0cfc26184bb0eaa0abc3ba883311e61ec4459811f0ba9051620e8015024a01b40be80c3027600e427384e921621e140a290772a7a03d400a841d09d201b427390b102fa257c153839f85ce4252153c909002a01b420e84e700de422c27490b1018600e40be8061067e07d43e382e1259e42141299413055e1d5c25e86b90eea1eb447a811f023a23aa0a2c78500da1adc09182e10ce24214173909501ee01b4037908b01ba033c3ca844f048a173c0e186bf1f1904960368a1509c6139c8524015883a01c400a814509c60494153839f0cc22452153c17d083a051427184e709d2005409291d70f0a030c0cb813b146e181432a859f11fa172c46682a70bc50f8e31685ca828b030c20e817d002a256c0ca81450cba198454942a983b202ca0a2c2a9028a180a154c06b0f0a29ec2b7890f09e6138478a41458276038406e80cf028a18142cf85cb0c5e18b41238587152500561cf817d098a1e14061841d002a1b142be86ed09120aa427c889311f61952154c0c3083a05f400a84c50d8a15f4154865d0186) (ReplayFast.packedGroup 6 0x25ca5c54db86a20c322c5c0d10b15535e10a818c9267010c49954d184be0c3aa60c21710bd52e623b8032a95b04640c0532d86b60c428fec3e107ba214610d818c872f21441cb51a7868e469a6d5c40d1b55469e1fe932ca34b06cc0fb820f02713e561c48f949e833d048d284e3234d276e4ed8f109b5747f4a2d94ac9b1f36ac3868d8ea96b1dbca268746a95b055c1d754ab88ea516aa4ec3e1293704cc3a3549189ca13c47a3548f8d4a1d0c1d654898d4a1d0c3418685076651760ab8032a8b70e2c1c68032a89310342519448a89b0e3c1c88032a897157c2c3491180ce2442a24c161287d510e1169442a7c74f8c88454438aea195aa1fca7507660e2c019543d82c20ed2a19c7710b560e443a3542b815e2482a14c74507b950261c987468ccf01a433354038eca4fa276cc62b1db14fe6095812d0e8d4fa61c883dca7c7084c0fb53df8c621522672c38106fe33924d1c24d03e508fe11f80e90146268a9e8ccb70aea32c29e2c40f015e4efe1498336a76b488ca30850f24514ce60139338a72733cc593817b1ad14e2e3778cdaa6ff11d426c537385ea53f417753718de2383a9b1c7ab29314cf698183aca67300640b59120a66731f413c8cdea6630b2c1f045818b061604074532d82364cf2995c5a321c94c863b6874703eb1a1c0fa518f8d12463a98cc49f0b954c263b6824ea6070a1414a8032a5fb16a4a664d7f8e1e35fa704cc750e1e382263cc7130e1631e2977c71318f71c2c63d52e381fe4c22802c75720094aa6929884c87d70fac95452d7812e4d8a964c37f028e0e62963c05927a54abe1fc90d2a55305841d750a3a1461c3c3858c72a54f124c33d52a390e252e41cc5299909e2002947c56d10594a3600e802d02d54a062b2864aa4fb01c49da45b1806216c28e5d1cb250149e609d85bca15f165c8579330a4e3508c26e526f828e54aa934c37f2a6d497e0a38fee8d8b1a04362525b81ce0d7492bc6550c95162e072858aa15b42b48ef5253a4da18328f3c15d05420eca8eac7870ec617f28e6d27d0cf5472e45f88ab0cf546a62cb925ea3431c045404f8d828e3e3228bc5650a2d464e2479252a323051c534518f85721b9a67fc6810d4d30de61b87150e1a30ea61bccff0e1e30da62cd2570ef130be62c8c2ea30b07dc0fd8103016945f600e8031095d45de02882f0907f1d2c340883ea2eb376c3878c62815718c400f80ab09523be26e9cdef0b2a374a8b9c111207145c60c683daa2df1a1414386a89dcf3b9c998515f8aca14628a9c56d243d452e2cf8f2ea263033406b824d2191449e06a864aa243024c04881faa23b09340fc510983ee07ec081824c9df33be42a451058a92041c2c6510188ee145a87cc2c70f0d43be2528fcf9f9e1c343878c5aa1d337d43878c68996b38443878c7c98bb317465a50e78e1e30f2870c5910e62438286fd0df1c01439637386e30ad61352870d28f0b95437e3878c6ca1b3129472f50d78dfe1e1a869c6ff13dd43463b3824ea1971c04aa250c782820e72857c8bf116e497a856c8b7117d42a670386f51b51428e703871318f13c16782839ca143014c0584fc78dda1a8a5b5c8f5109e3f1c5b5871315c730ec17e8ae296d7346417e8b6aa13f089c0e74c4b8e26312a84ac2cf0dc9424e3b786890e8d424602981050161422e1bf892aa11322f43bc478386fe05043c181d2a10b016c25850838d0a0a1c35250738eda1d1a834d06919a933f63868cfca0d31dbc127506780ba419602c85ca9f170d947c550398c624a8a813c1470b71408624985b6a00f0174259500586fe23ac94b4ffb828e3b1a7fbc10301613fd639a87370dc13fbea9585bc9fdb236c4464fe98eca0fbc1ee4dd586fe1d6c3dd4c618d561a94254948e98bf317c63087131ba931863878c5f98be1c2c6304fc58e163f127e4c147157d3f1e5c9871318313cde79b91ea9f8b1c4c5c94fb18e161c3c5c74f97813207527c6d52b23393e2e11084389ebb08ac1128af69b830fc43c34db980aa02e2638c37f072d120e241900698bb1c343878c5c98b31c3c3868c2a98af315c63887130e223162638cc710e2a36e265acc7b0e2a370262bc70d0e161c3c62b4c2f985e1c5465a4f5b82963b1a7a7c055016536be386870b1b5d3d0e1b283309d8f3dfc7634f3f890a1a2a79dd28d0b75335e79d8cd70e2232d279ec47d0ac6145a5f3c70b0e1a2f9a79dc70d0e1632ca79cc29306613cde1bf93269e6b51f43f94f3182965232797c7690e8d3cb64278f1e9e4f156c2c64f1fa47e0e641bf8ce69e1f08ac1128b609e1302141784a93880e2a4a675c77b11ea213c91f839906fe33aa6dfcdbf0ef13c1e0ac80329e0b4a643bd4f018dea2f9277cc51d0ab6152a51fca3f17a932be1158ace995b32b46574ef58c5a129ca444ef187da0f6a777c40716453bb66d4870b1b412a365468e109dd71054a7a4ee9805a00bc18880e70a393b2607180e51d913b9e43094909dcb068ca3d4edf805e007c0b54edb881e02bc5214ed98e9253a276ad3390ef13b4e0a3932a9da3121428e4a8f8cf21d4c547426d84da097c3524ec9862200c428e41bb842a04bc0dd4ec78ef23b1647a884f115226c275ec7310b713ade088858c9d6b09c474fd3270ef5293e3808a4e9cbf1bec4e84e538f0a3c42521c373148536fe83588f49b47))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9c34a8f72acd7071c11956698b9212cab33c76f1e6554a60488095136a101ca945477880e51da799c2bf0dce1d0c1ee422987da08a2790c65d24213afe19990a2955b3afc790831b1e652a86556870b154156d6a5494170a8d519e018802f07253b2e31684a51d965252837d5b520dd16b601785ad2bfa519a53bc4ab14ed599619b9663820a02cab30c68505165252b2fc385027e0e62b29ce2d2ca63ab299ad3351171597608494fcac97139c276964aacb70a941764e7189ce39c2b2cd2290a85595e3758702acab1d243a68600ac97592c753565389ce3a9a9c5d38b19b155060e19540aca3186c90f564f81f203dc74742b184a60ac2985c757261631c29c2d3850895580e29981072c05593607f8366ac973a8c02e8bfc9d270d3419f8e92ac93094cb23c33f055d59160538338ac8738b4b20c2e11c4119ce2a88673089558fe29b84b4ac7b14f4a31554181e6112c2919540ac770b0c176563981f2561ab1bc25f2b952ea63ab8ba8ac6b01449c74bfd8e961d349c74b4597fa051c5d64af395e62b140a58b449e8710548f1843505f23d0aa12c74d081e5092b19c3cf0e8d58c62f0922aac5f4fe4019562d827613f2b15c7a5080e1094a3b53d9803a4f62b14c0f72691589e08482468d8b1e8436255678ada559a6e0c7651b8111ce1c1839884fb03dc19e825500760c541b3847304f9588e3c2935ca5cf10cc1a092e6a69b4d349a4561ba7e220b2aa3c7930669012e0259546ac33588cb0c961aac4b18bc2e5540d87d25032b11c1cb2c353e4e0e581c51f2558863a78746a8531cf4a1455e18d665782b0fc76d231e574c01947ff8ab21ffab0ec0ed00f942f62b68724a03f0d74188501d8aba136a80bc3ed08b53e6e7cd81c9038a3eba7cdcf9b039642f2806d00d1ee9400e8018f68a017402c0e3901ca01b407c0e3900ca007400c0e39016ac373eac0e28f98ac33072485d5013a04a3dec0e39012a18b072c0e490c4898b010418d84c51299585e01d807aac2b202c0d75613805a0592b08c02b0961583e0908180ac1b4fe40b2560b881207e2b04c26b061540d62b2861b2069581e82f84e720b544062989100ac0b1a84aea534da69a0d9ab01c55b0b11580601b807aabff1c2c6d451018ab64402afbc01b2bed10061c38400abfb08640dc55fb843a0642afcc69f2ba90c0e12a8315060520f67b68f67107a3daaafbc02f096157d6018802f07264db2af9c1951edd57c63568253055d57be44187dc97af303c566822d17ad57b634086fb0d4957ae884820f03ed535e09794d6abd301340b555e7821209320c7c191031e0344af2c01b0109578e2b1847d09b95786a3784c92bbf00345e7c013256d2c86590822d04562b12590cb21044e2f3a38dc70f0e352a463408a90abbb019403383c2abb71f9417655d9828e27d29f3c0f727ce01f2aebc54f0af5575602e82a2a81f0fdc14b95d5075a1e34a0786a4abab1d0c35255d38d0e134437355d182c252fa242c7410c3a121428b43eb87120faaae7c62d0a95573620295cca5230f9c94855cd87ce5032ae5c05d2971572635d86b12379571e10681b8a85f07b4a1755c581fe15ea9afc06326bd570e3689208ab83148402455bf812a0d64074444b8aaa11bc263443f889610fc3ca544b821a1974a2555bdab5a21caaddc4090e9a5092adcc0f700f956de45e91eeab6b1e1483c55b383465692ad8d265039d175620a95a48b3704642cd85d4a5e3156412992f0ab5f1dcc30155ad90c65692ad5c7730bfd56a60a59276ab4f0dfcab455a5870210022e9c5930ba5568e3128b22ab43138c8eb559f917a4a82acec14b0b79566e0cb81951e3956663a1873b07c1565e1c087baab2b0e1c20a83beab2702cc19c559180e201bc036876f2a3e1d0c1f2558f9d961aa2ac6c26b0621290e2038a42813700fc04d497f8aa225faac4c1952b114f7e05793dea3cf10348f3494d81e22532ac5c127121154ce033953282e701940b952db80ca4b6aa5bc409296d10861028420a56b0c0495a495380ca254a362c7610d894bc635d92f1002d562610194acab0f13b401e807aa89f20dc3e68079000a0aba1bbc19912fe139c91888e50022000ca27436f86ee0dbc074526fa33a0e04937558580b649440b355838d0e1352ac0c22524e555fe149914eaafb013404254af881652baabdc7670e461e7aabcc14b247d55de2058794aaeb016c25752978eaa4a5aab9c111263d55c694f956fa4ca48faab6c2432ac92ea65d48776aad70e04ab4c141125549ce2ca81430b7249cc94f556786ae542aab2c429084e03a2ab1ce110e1a370aab0c05700b607ca88ec09301224472aafc091012e1522aaec093012e1872aadd4a9282e150aaacc18707c155561ef82c707c9268e0498091019a035c4d155538e7a1cfc09c5551894a1a8aaa5c76f057e4392aa3c101016954c634184a30d4554b6a5c861caa571aac3528683095d549636d8746a8a710241209452aa3f1dbc373544989565122a8ac5a10b4a217aa89c68505161a92136c26d06212ae60698ab8aa1b07f40fc812929d553ee02d816aa9f308440f9527f8b52121a6d5c2a11b5529b65368f1124fe3b5a984c59f261153a6252854aa3b715bc8ed54e3862a10d28bdc4a30b46172a6d1c76d1b4544ce3c681fc92db45ec4b69132a23b033406b911ca973) (ReplayFast.packedGroup 6 0x4c4a4d45ed80c624144678f61040208147b18f7107a6531a1eac10f1eca044c7bc80d50076023436e86d11efa3dec1a484f1120a5aac7b085f10d5a09c43e387cf259e236c1ea8f690da23dec27886f728ca59b21eac255068a0aba133d2bd00f9060e0858eb30076043c7b281131ef203ac069820303325b4c7b481830a9e15442f68f771eea0b0caf183b70b9a01e495f9674830703ac0858eb302263de40878f652da63da40cc82030076023406a80d31c62585c7ba826705860edc03c89050f8e0d1c3fa8f7103060f3c1ea85cd24e1585e0878f6502163acc0cc8203011a018c0898f7901d6139cb0b87c7262e233cb5d8f8786925b42133c0eb02163acc0898f79021e3d94b698f6904ce09a401880d51c623e1c26e45ed9c62153c2a88f771eea17b4af156d3811a06641018345120a55242a996d19ee25b3e3ce8f7cad9b0664b65c18b1ec14ec619e831527624d32b64cf6f058e3d9ab63c6171ecd5b1600782aead8701ac08580e8ad83139c32e8f78ad7f070c0dc56bd840a0d0446756bb811a0d1c97a56b9817e031c2a8854f0aa63dd47bb8f7d012e578cab3968d1ed9533e9b694cead6f01bc718934900f23d9c01a825d007a00cc9b68f72ad633dbc1e58f609fdb4e9c7b986610426579cb5b8f75021248447bc94fd1ece3fb4b5856b7a98a17849578602ad6b07fc10182011ec23d8c2f2812f03195ace10e818cad635a0c7bd56af821253c475996a12d5b00ecb5556a980762aa2a45d6810d76223495c90cc9fdb11a4b508551124a5aa4b5286951eda03fc7f686b31ed20d84b5685671eee575ca4595c0ad5b04240359508ad5703e403e4fed9fda1322b54d3a71ee611a47be85171eda0b6cb4d56a79eda5a961728f6ead471acc15756a189ce137c75993a71ee55a7e18a8368ad3b0f2c7b7569b8d5e3dccb3684e129923fb67f686f6ad330f1c7b75697a4563dd2422c08d10895a567b594bd1ec55a46b48969381fe0d3427387fea49344047b947198c364922242c0bb0d621c9c41d886f0e321c247bb848524911c66358833f0e310c363588613011a002c7b593d506b60c4c1864613867e019c95b92b104a2095c18983251ed512160ff84850ade3cf4a788f650402184a79ec56300e21ac4a6c8f6b04ae1c9c9ea92cf062a1f1c7b38f3d0a623dcca2b96919d66185e16f8f6e890b3de428b8f75090a4922309c61b1ec512167bc85171eea11f403886b1018e07fc492833f1c62186c7b182071ec217c430b86132bc606340c8801b076e52d4159883b090a229428f95c48fbf3de4356833f1336249403983650fbe15442a98f751efa01c4b468f65022a48947b88a111ec217c4915499b8002002c4cd568d8d5a084c2b480710dba1b2c7b48f7b067e2494b4692f701d23de40848eb309e22364b47c08f0a9e1f7ab46c6dd1ed20cfc356835d1ed6023412b92b727523de446fc54f11b358c47bb484b841623a47b0471b83fe1e747b8820904163d8c7b0861b0381145e1a180ff0a2e0da435785511096237c38d484b868603fc28b83690d5e139446c87130ded145e2728551108e212c97988a529925714233846f0a3e145c7bb49679eda0d0c07f84e70ffe3da44b3968b858e3dba4b3cf6d2d163dec27383430aa203fc7b3803b00fa1f1c3e88897114a259c38695c4ad170d0c07f84e70ffe3da4b44c2d51edd5a1e0ff93c8ad0b005c7ba568385d63dbab40c6bb08d21564266567f90ca5692b3ec40f06494c4e20780a303f941fe56a871315f113feb0c84fe9f0f179c2ee87468bdb17b42f792aa9f07038417b4c2d81ea4c4a56ecadd06320c547c34add9f060c5c83f4ad595aa2b745c4814716f92b760a0814318592b5656e8ab702962b52b3dc6310a8559e6567870b1595425e84b8f44a9ef53dc82a5677acee41742928f78acef14ac2908f76a17303e485c95d6aceb06640c15673828e32caa09c34528253e9e0468fa6ac7f015c3a5874d2c7d05b602d816cac7f11dcb1f55d78a42575ab38c5cd0c9a17ea660ccc10af559be337860497fb015c5fe557f86921c729abc88912a600442635285959a2fdc0a38ba6a4d71654942860a95830434abe47d995961c4456041ad82421f5c3e987d90ff2202441192d126ae06b2890c4e709be3d52860c01d006212ca807c22b253d3ece2cf90729f3f05847cf4925953624944da4aa5857e0bd2492ca49124a1bb4379957f15493e7e206862f2241278614b8a9093b347ac93591e28f87024404a87c292d727644b589c913c2140404b809101263ecc80790c103963e7a807c0970122024c7d9900eaa5318b4252955ea77f09c4548511d8c563c0a859d04b205640f481b80ff060540a63169015812e02442a3500d8f161e3488e5001812202543c683369f4f0d1c96d4fa586320c5c8144f9d8e7e1d0c37049f38dda13a44f942fb85f64002760cfa52166072480a4ab581b6035c4e785f90bea192a492c9251d821bb47ce89bf15693e7654d8ec10dda2ad406c80cd012202546e0878d277e0dea791c1c91f4d3b0654d86ed1d821a0452289b49d83033406c8ec1124a54a41bd4ec19536036c06c80d7012202543768a43148a0a4c39d83370e4a1e34217879e9d773e748064925953624944da4aad955a3c8c75d83151d813c8e18b83191e45249604880951249193e39f864eacdb)) (q (ReplayFast.packedGroup 6 0x4c6eb72880f025e3d8c04583d50196039c01781ff26363dd435d92dd076e4f22407c0cb01ce034c0978f63026604c41ea802f0042009c05d80c7040208247b28f71244a3fb4491835f1efa3acc7b68f69101e3dd43ff96932d825b9a407c1ff1c6212142f88f7b0d8e1372065c02f101e032c98d8f748dbf181c28e40cbae063df4013802103fe203c07480eb01963dc436f8f69025e3d8c1ea86bb0ab25c1c7b2820127955c1e0758fed29e25c16b5087ff1d654f2e04592dd076e4f2ab81c0cb2e031e747b856ff8d5a1c92407c80f29ab15a47ba480f8abe3de436f8f6929aa3dac40796d18ada3df2407c2570036005c35d883b111e203c2378bcf8aca3dda407c0d511c2021475940cb979e15b4065880f179e5a740978f630dbe3da40998131005a38c4b6886ad0da63dd4b7c96fd84120f5408b802f07fa2114b7dc1b10aaa5bde303851d1eed5b463928bce830717c40c140cb979e04bc7b1820901160f5436f8f6900ce5a74065854d106e00b439286ad0e4e5be2b4ec021004e07fc075966d01d215847bc4bcf8042009c0ff8bcf249f03acb3696fb01d12f3e7be812f1ec6082436f8f6900ce022c1ea96d1249e4bd4979969d0b9a17a47ba86bb179e1332b4ec6df1ed200bcb4e86bb09b23dd2927c131025e15642ab8f751eee493caf156d18d5a3df4b4ec12f1ec6082436f8f6907aa00b41888f6b108a04c4097802f0aa615647bc8f75249e47fa36fd69d0dbd1ed62ac96911d66259c27382d10f6a1abc7bd46df826604c40168e3105865b447ba86d78dae1b7c3a356d1826604c401682c3025e3d8c1ea96f72da259b4b7dc55f1ef15be61888f6aada359d4b688eb2adef38c40998131005a0b0ca928f7d0042009c0ff80e92dee3accb48810d1ef15bde013802103fe03a40758133026200b4161812f1ec60f54b6856f585963d9ab79d50b12cd5b4671895251efa1564356808b03fe06443b687470d923dec27496870f695aa67bc94f1021a3d94759819909d2020284acf7505860b14356909505a23d9c75996a91ef50f56b6883d51efa0d0cb6943d58ada5b4419d8021004e00b40ff80e906223dac39283d52d91549636a9524ade31734a328f74ada33da41a28f6b067653560168310804700b40ff96cb0d5a008c15c8f6880475354b3682510052008c0ff834d2da202340478f6b1eee0d4412f85631ece5b0c0748eb3021e3d941578199259e1f1c9a456d1869a154cb368251256d535601480230406082c7b28f710ad2248a95ec5530ab2155c7bc8f751eee025c473486b9eca080c1db80eb019a3db40ff8073033204547b783c71ee25b44219842310d64c5c16392bca66f0664101811700065354b5f9336addf082c032966d0f8e0024467834b06825b4c7b456ed8d5a1b744708f74add700ecb74c2c51ecd5706ae086ad2989570619f8253055e20cc43f856b0bc25314b1887bf09aa1b2c7bb8f7308ce57047bd56e38d660bac7bd509585d242524a9c953098d178e95c853483ff178c75981ff1eea03940688085003e4f6ab70c4ed2dbf1efc7b95205ac623dd22f1d2051ef259b42f156a5914a15e2b36c0f901fa5b8a9b0c01f010907fe0ff96dea69b137c9f641ffa40a3de42a8934d1ed2019c0ff82131eca03f410f82191ee23d8ca6a834b0776022c97a92db106a0664759934d1ed20344a7e96e8a40b48147b693612d4a3aca902c0d1269a3da419f96e11ef64d8475980e324060214a7e966d003a007c01a8f6704a648141578833105209fc189831506163daa902c6ad0d6648147ba56e9864e3d9ab70d3612daf5a0c75953618bc603d49b08f64adab0c7c7b545e3a69a3da40ff821d043e084c7b08f710bc63d929a6d6d52dae5b849a656e78b1a3de2b72c0fb01ee5b8e7b28fed1d654d367b782d326990dae1a1836aa69b087c9a656e183325b7e10e8f60adbb189c2e556db9eea1ab426d56d98ab2155c46c8f74adaf59d4759534da69a5b561098f64ada73cf47b653e5ad123dea9a6cf3d01c63db48faceb31ee210cc1a080f52d163d9c9a68313062a47d47b552bda6923d9a79ec2cd1edd21bea328f72890b01c449280e929b20cec1af83551ed63da47b6808d04ae4af415780f7230220ec242886f09e24f947bc87091e7a3dda1a4c0f926bd060e2b584dc81c30d247be833d1eda0f540c140bd89d2032405e833b00de249423796d30d5a478416180e11ed600b47b3833d00763db403e87c7110a131c2e681931ec2060c91241938436064ab69c0bd155200ecb6456d186820d3c7b68f7d022615849bc56bb821e4e52b5ac54f08d61422b4dcf7308d25a6ab48c2cf05ae3db428b8f7aaceb0b4c7b7561785ce3dbaa4dc4ef276f135c23a8f72a57b249435986b11eea4edc7be42b5841601941dd89df25ea4c4441a800f0569277e004800b13bd490607f833b06be0d6c7b48f6b2d223d9c39392412d3d3e1e19d835306aa3da47b882570ff70eec15a87fb203117b610182051ec20f4c7b843d5811a1b747ba806901d6035406880d3019a0f54759810d02125b0c7bc8f651eda154419e83152d6a4ac21eac6dd1eea1b347bd80eb007613a403e87c70f9e0f544248f6d09970cf4b4f43d582263de41ea85510aa63dd436e8f7c87ab043c7b281131ef203ac01d86ad011a0f547ba84cb0b9a17b41a38f86a4e3) (q (ReplayFast.packedGroup 6 0x1fa444e87b5119e20743f3886d25ea1fe4073811703fe199c7b28433046a222447295f305a63aca11ac20b0b9a192c326823502f6108a3dac36b1ec64fac7ba86070c3623e47bb46678a0e0d7c1b080e701a60dac7b181ff273e19840db92570499141e1b58f63026e04d40658f6107aa045c0168e311f3a199c2838f7d2a4a1af416183b726221e6e10597008a0f141c3cd8eb327d63dd479e89668ccf141c7ce836b1ec64fac7ba80cb1ec20f542e6866702f221ac7be879b1d6606647b2866111c23ddc04787b490d7032c7b0866702f2141c2b78f9d06d63d8c09b813527d63dd403283d50042009c01681ff1c62549435e856d0586233c07487c70f3a1dacaaa83df1ece0b3416996af0229199e2838f9d06d63d8c09b813501963d841ea8117005a38c43338eb31fda3d94101879b1efa549435e82c3076e4b6a3cdd3eb2d223dd2333d3eb1eea032c7b085cd0a0e3e741b58f6307aa045c016886b0cce080c1058f651ee219844708f770f3a23bc06a866106d63d8c09b8135005a07fc718879b0e8e265416186b7049926567be93eb1eea141c7ce802d0d923decb4c8517212a3db2477d3eb1eea1e747be8021004e5bca470c5652ca121ae9f58f7509ce0dac7b1802f03fe023c0008f7700f6159430d85150fa2192c28f88a5101719342bc466780ca4b6c3f49345076e223c00382c30d5a2382283cf9d06d63d8c9f58f7501963d8403283d5005e008401381ff1ef24bdc2af8f6501d2080c0868eb30332199c2e6865d0c96181c30d8f77011e11bc3f088cf268a22643e3803d0076141cb548f731ece147c4ca8f7a8ccf0dac7b193eb1eea032c7b083d5022e2224333808f09c63ddc7b9861b24011af6016808d2df11086a3795df09990dae1b58f710d7a5b3a1b5c4211eda21ac7b480cb1ec20eec1b544218d7a3df44358f6901963d84103808b27d63dd41ea81170042009c0ff83572d3a108407496c3021e044c7598f651ef206642a892db07765c02210c6bd2da10dae1b596e510d63da4016880b08425be2405d3eb1eea032c7b08021004e07fc2a6855101d23de408694f11d6628447b2436badca1af47be886b1ed2032c7b0820727d63dd41ea8117005e039c1b1835d1ee23dac1dd83fd06d65bec21046bd90d63da40658f61040e4fac7ba83d50d76156486686bd1eda5b9492783bb2b863dc235ed0cd01ce4fac7ba886b1ed21aec0658f61040e045c0ff835106aa3dac7b88f8707fa0eec2e688ef249e20ccb36880b1ef21af40d850cd9f3a4fac7ba855910d63da435d80cb1ec2081c045806507aa1f9c3f492b9111e493c8668f6d2796005c7598013000a13340bd92d4a19b032c7b0886b1ed23dbc9f58f750ab2081c1ea808b00ca1f9c95c86bb05b243347b3524fa7d63dd42ac80cb1ec2081c1ea808b10d63da435d92dc9f3b008401381ff249d21ae010802703fe21acb3696e51ef23db41a9939090d73e7443580cb1ec2081c04593eb1eea0f549d68f7d1ede0b541698f7b1d661abc9a953ad8116032c7b0820707aa01940d18f9d10d61f9c4369553022e00b40ff836105860edc1c89311027217342d7856d0c961e743308f7107be3d9421182cd08663db2435d3eb1eea032c7b08021004e00b40ff854d0ab215447be8f7906c255cc9c882c301d204344358eb29f3b068c06593eb275a5a247ce53ad8f3a59d49f2442181963d840458207022e0f5403287e710da1f8440593f307fa4eb40e1842108624cec7b2567583464fac7ba80cb1ec2008401381ff0dda3e741b096750a9a15440748f7929e2044c0868f651eda3acc8fac19923e959d606593eb03461bb47ce83612d3a1ab40658f61040e022c9f58f7507aa3dbc16993531d653e76aa98f9d0dc21d0409c55c386aa0d6c7b68f6b2dca2112a05d6751ed14fc67b894d91ed542e60658f610042009c0ff93f102263dc49bc83bb1ed119ae01e966d217215ec7bb851f0cd54fae2b4802f27b54c6eae18f7a907320e403e498bab7220e600282ac901f266c96e46d39e7a3da226ec10f1eca0664960436b901a20d412b818387760ab2065c02f06d63df426e80cb03063dd2065c0cb06d63df41b08f690da60d747b5825707aa034c1ab8f6d055e1acc7bd83631ee24e047b783b7025e3d8c1fe96e503fe06441708f67060610c4219863b049a3d92369c0cb06d63df41b08f6900ce04bc7b183631ee20d747b583fd06ae3db4b72880f01ce022c1ea8117005e20cc41a880b2df64bd226ec0cb06d63df41b08f6906ba3dac12b83571eda5b941b18f7101ce04bc7b1813302620f5471886ad0da63dd4b7e8839055d0dae065836b1eda0d441a98f6b1ed21374419898b0d5a1c9a4c5c4dd1066032c1b58f6d06a63da41a88f6b04ae5a1406580e7005e135a26ec12f1ec6032c1b58f6d06aa3dc41a88f6b07fa0d4c7b48257101e039c1ea8117005e4c04405830703621c24b7b436b86d63dd498d8f690196039c01782bd0bd213721b5d31b1ed24fac7598063025e3d8c065835f1ee20d647b596e5101e034c04583d5022e07fc2ac87e7131621240e1836b086210cc1228f6486d75b941b553eb825e3d8c065931b1ed20d7c7b883591ed60ff47b88fed1eca10ccb72830305923d9a9e5d6e50d7641ecb6353c98bd24faa9dbc03d276d4c6e017931b0aa615647bc940b1ee9) (ReplayFast.packedGroup 6 0x4de40118f75058a3d9c1ea889c804715341a98925019607fc47384cf09a63de42bf8035245a0b04011457f80ce3acc1a9892503fe239c7bc84f12cda5aac3e787d111b6229437c857f0ee61934301488d911a1b4a44ec0671d6600ec5548bce911b1f9c7be80671d6607fc1a6883926fa3dac2838727259e1f1c4468f750ab220f2446c0671d66526c0338eb3276e01f241cc34d00ce3acc2a6883929aa20f6274853e9073019c28347e7924a019c75981ff056a0d5c7bc80e92cda15ac2b38f751eee4d9c44692b9155200ec7b382c51ed21c9cb6a461788ea11f47b98f7709d6575a181c34325e9019eb5386172d063dec1818f7d124a01ac0338f79021a07fc3f3855d01d23d9ca0596831ef60cecb728fed1eca1ac412982af27aa20d418a88471ed624041ad8f7086075a0c7bd892500d6019c7bc810d03fe1f9c2ae80e92dca0d947f68f6501960d841ae83631ed23dac7b884330c2e3d9c41e8303256a1ffe1db87e987765b2a3f3c0671ef20434b418f7b124a3fb47b2806b03fe3dd43f387e91efa1584074836106ba0d8c7b48f6b1ee21c9c41a88470b9e5b1a3f4cf7500ce3de4b418f7b0c2e480cb4d47e7821a5a0c7bd892500d607fc35986af1ed23df41b0931e80cf502c03387df1ec1019e19f96e52d063dec7f68f650406019c7ba855109ca5782033cfed1eca080c19f80672d063decb7287e911be1f9c42489011ee23dbc18682df1efa57047b347e9811e23623efc0cb267d1ed67ba8f690ada3df4b498517107117b63da85ed076e3db4b7280cb03fe5a647b884330fbe3dbc1e583cd078a3d84b5b93372a351f7e7b88f6b01263d8c1fe89308f6b0664b584017a59e221400b801329911c6e2b7833f2dca018c356968f13363ddc46787df0aa63dec3658f7c8d7b00ec1a196e50ffe01f47b487c700de4c740ff834329961ffc7b595bf1ed1178e7bd850d1eda3dbc35e82d51ed20b840868eb31ece034c2f18f650ac21e1438d87e90f6a3dd2436c57d10d7023c7bb47e98d9648240aa870309021aa23dad6ff04a60cfcb7280cb03fe0abc96787c726920664b668f61079206347b885cd040a108238dc0cb017e4cfc7b046bd8ac24f3a333c08b0386543c7b145e3822215849a7453588ea0552286d6171ef5141e1ea8eb288a7032c0ff937a87ab03d47b296e51eda59b47bc81ff1ede0dae22992ec863f217c7b1423583fe01bcadf8f6b0f8e225c49280e906c23df42ab957e817f3d947598199046a5c0405f80c700de0aceaa48f68846b0acc0ff8235056b0d5c9c842b3819600a400c802b012e24947bb8f7b0aaa3dd436590b6846b3d947598f6d05663da43ce8eb3046a47d2159ca112e0108d61b083631ed228447b840cb805e4fac7ba836b1ec6032c2a685550a0d032e1b58f6301963d841ea81170042009c0ff82b3056a0c7c7be86bd0ada03a411a8f7929e24e5c0868f651eda3acc0cc84be846b0ad435e8f9d056608d47b493eb1eea032c7b083d5022e14347b2820306ee10844448eb32dc657ca286c2b5063e3df435e8f9d056608d47b493eb1eea032c7b0806507aa00840138fed2ace5a847598f6d26ea1434446888f25721f444c58177010114369f58f752d420c7c7be8fed1d66032c7b083d500ca0acc15a8f9d0d7a4dd4225871b1eed0c7e15a802106d63d8c18f8f6d272e3de49f58f75046a3da435d8f9d0566032c7b083d50842080c7b28fed2e090c7e9f58f75046a3da435d82b51f3a0acc0658f6107aa0084013842104063d947f692f71d665a4c7bc42b5856608d47b493eb1eea032c7b083d5063e14d42868f7d0d760ad47b8835506b63db47b592410e4e3de441d888f2a2e5a047bb92011ee514d607382b3046a3da49f58f7501963d8408b80bb2cda5b947bc8f6d21720d5c1a881851efa3dac3fe86bb0bc5143615982351ed2032c7b083d5022e0d8c1ae8f711ed6082c1dd9386863f0acc11a8f6906d63d8c0658f6107aa045c30d8f77011e0c7c2868f7d06c63dc4105936e8a1b0c7c1b58f630c363ddc30382b3046a3da49f58f7501963d841ea86bb056a14347b8870906b63daa18fc0e70566032c7b08117017659b4b728f791eda42e41ab8351030a3df47b587f711321ed2159c2351ed24fac7ba81ff0b9a0accb3696e51f3a3de47b680e70cba42e41ab83510c963df47b586bb0a6a553c3da42b3a7d63dd40658f610b9a08d47b4836b1ec6008401382b30406082c7b28f711fda19843ce8eb31efa0c7c97b8f792d263db4a858447207d0c7e33080d301ce487c21381b713a90ace33380cb1ec208d47b487e902f60edc1598f7127d63dd403283d525ea4c5c43582351ed20dac7b180cb1ec201941ea802d108a4adc7b58253064a52f47b3831f062610c49598f6c90d71acc261808110735b5c7bd47e985663dc43f496ce85674fac7ba80cb1ec208d47b4806507aa0eec15986bd25ea4c5c41a886d0d66130c7bd8327107221ac7b3486d87aa08d496e8f6890d70b8c75947e9846a3da49f58f7507aa1aec96e866786d63d8c017808f1eee108e2b2842285670dac7b1802f01ce0acc04785079eee108e30d851c856708d47b480cb1ec201941ea92f5106a0acc7be835d27023daa159d3eb1eea0f5435d82b2846b141c1ac8f6b06c23df404683d506a63db4b7280cb1ec201941af8f710416)))) (q (q (ReplayFast.packedGroup 6 0x53c47b284332d7e4cba1b5c01701d6019c75984ed06d61f3c3e88849114a15ec1b4851f06261f8a1b5c067063e3aca0d5c3b70fbe3d84105801701d6019c7598063119e4bd43e3881d0ff20d640d5831f1ee50d663ef8f610416005c0338eb3019607fc7bc94f102263d947b6934708663d8cb5f8c2c83571f7c7b0820b00ce3acc031801701d6233c3e380d5019e03340658e310ade3cf408a8f6f078a0f340d58f6700765abc9af82359eea13c498d41ab84ba533a037c7df1ec23dc4105801701d6019c7599549076e1f7c7b08f710416005c07580d500ce3acc0cc8f6529e2043c7b6806f03563dcca328f7509ce0d64000800b282256e20d5c03d063e13b49af87c700164b3c156406f80ce3acc00b87df1ec206647b28f71041603ac06581ff0b9a23c47b1885f0bc2019c759801729e21f7c7b080eb1eea139c1ac861b10d501b600b80eb00ce3acc0318421046a3de427393750002037a00bc06d1eea15a40368f7500ce3acc00b806f1ed20dac2298f6104163dc426581ff040e3d8c0498071244a3df42428f7b29b23dac19f96e503561f3c424969f1ede0b847b341ab87aa06ac7bc806d1eea019c759831f10dd0f5603685e11ee90dae0d58f79099601b47ba8071002e01bc7b4833f00ce3accb7280cb03fe0dac7b583d51ee600f4276831f26be1f1c047800b259e3ddc1568563076e53643f48f7087ab01b47ba847500da3dd49ed84cb00da3dd400b806f1ed25b942b18f77011e0f5426c86ad09a6184c7b843d5802e01bc7b4833f2dca019c7598063099601b47ba85631eee023c958831301ce0dac7b58e310bba179cb04436b83563de4265806d1eea005c0378f69067e019c75996e500c6023442294a725ea1ab44629317063e3dcc23a94a920da3ddc38e8f7c863f00f427696aa8357132c0368f7500e2005c0378f69067e019c75996e500c607fc2ae81ab0bc62494074835d1ed6023418f92f5108a4c5c356945724163dca18fc1ab00da3dd4038855d03fe178c49280e906c63dc4104884b1ec506ae0368f750aba01c40338eb3002e01bc7b496e503fe0dac1ea94d91ed606ac356920b1ee600f418f889b262e20d403c817727010c7e0368f750aba06ac35684d708ce40742678f771efa07fc038836b07aa53647b587090996142428f93dd0be21994a9d430784063d920d5c4cf1eee3df40368f750aba07fc038836b07aa53647b5870900de3da412b84cb002e0cfc065872710664c0444c83070b12147c285860703560c7a1b5c4cf1eee023c0368f750aba132c038801700de3da419f96e503fe0dac42284d327e10dae00b806f1ed20cfcb7284cf1eee023c0338eb300c6132c7be946d108601b47ba81ff0d5a482c80e8f73007a17a496a8f6103320dac7b244d38996005c0378f69067e5b9406581ff0ffe4b721eacf71040a0f52267c06d2409132eb6c8f7d08a63d84063806d1eea005cb7280670f7e17847b984cb1ef202fcb4695048997019c759803d018e01b47ba801700de3da42a784ed2d563ddc3e3871b2bc5114e03684531ee905de1db80cb03fe05dcb6542b1819607fc2e6817905610f569d48f64846b1aec35985e31ef901b60368f211ef101b625c801700de3da419f80671d665b940ff96930f6a139c2a88f7d0a7e1ab411a8f6b012a0d74074806d1ec21e6c436835980c6233c97a935f26ea1f1c41a8005010205ec156423580de3da40338eb3002e5a4c7be970100de3da412b808d0aa2019c75984e7002e0cfcb728063019607fc11a92f526ea20d42e682ad07760ac60c68f60846b15440338eb309ce005c0378f69067e032c0ff820b1ec208d4156883b259e1f1cadc8007031a1734a10423584163d841db968680df005c1b280671d660ac41b08f7d046a3de403789671ee901beb4482b1002e08d47bc83591ed65b940338eb31ef613c41ea82bd1ece52a403743d5807601f43e78849099508d615883591ed60d847be80172dca019c75996891ef65a2c7b3943709961c244238f77262e4404a2b8f7280df097400b80671d660ac41ac8f6b06c23df407380d900de032c7bb8709046a515c7b9805d006611d47ba84e90d5e0af46d242b180de07fc1588f7925c23ddc26783d51ee9133e1588f7900de07fc2ae80e9005624947bd86d1282d0f561588f7900de07fc2af95bf01d23dac49285e31efa1c2449285e31efa3dec2af801700ce3acc2c696c10d7a5bd21b5c343261a4bb2158c06f002e07fcb448f7b124a03a42b48f750a2e5b42133c3130289005e00b8f6c81bf139cb554017802e1432011d6cd1ec9005e3698017124a07fc35886b31efa3dd41ab927c802f019c759802300da01bc0388f6107aa3da47ba84e901be099c4ff83bb1ee23dbc16c8f67007601f43e380172d9d099e01180671d6601c47ba84e900de3da41ea83b704ce3d9c16c8f6e81bf019c759802300e23dd4274806f1ed201b41ea86ed0c9e037c1db876f07c20b647b38267856200ec13340df9ede008c1b580df03fe50121b5c0671d6601bc7b480711eea01b41ea8f610dda032c0ff8f712b220d2c105883d2a921544b668f6f1ef20dac7b240238fce3df449286ed00ce3acc0ff888d00463da4372834d107203a428383551ee2133c2298f6104160eecb6c880e899f019c75984ef2dbd008e44687e71efa24940338eb303fe) (q (ReplayFast.packedGroup 6 0x3acc0cc800b002e0454036800100123dd407580790046000c7b9920b02fa1ab42e6944f24622392037d6c90fbe3d840338eb30332002c7b6806d002e03ac06981ff26921f3c424806f1ed6173c9d88f7080df1f3c424800b1eda005c075826706d1002e00080c70fbe3d8400b80eb01a6019c75981ff0226043c95e8f791eca3df400581991ed21e74aa48f7080db000406387df1ec2005c07580671d660edc0368f6909ba00041db806d1ed201bc2b780091eea005c0678067022a02fe2f096b880df1f7c7b0801700ce3acc7bc94f102263d944718f6c80db005c0338eb300163de4a7881131eca2d3c2f6400b80123dd42a98f7d0dba5312004c7df1ec2005c03385510ab23de4a788005817e3df2000c0051ed201bc3ef8f61002e034c0338eb303fe00040cc8f6f1eca0f1c49340018fbe3d840048307001201bc0028f69000206ac00583cf00da3dd400b94f100ce3acc4b396ce80db005c3ef8f61040e3d8c71894c50c321b5a005c01700121f7c7b082071ec601bc0028f69000206ac7b680eb01a6019c75980cb03fe002c7b593b12d91002ea87823d2979002603780051ed200040d58f6d0fbe3d8400b80eb00ce3acc03192d5006a000c01e803b25b63dcc7b383b704b900063ef8f61002e03ac06980671d66032c0ff8e31011a023c04580c1000200247b58f771ec601e4132950f0f8e0c9442f87f50c2a05fc989843f2785001603787df1ec2019c75980cb000a3d9c03687cd10463dbc005843108863d941018c2d0cce2412005c0671d6607fc0028f6704a6005c07580d300de01b43e392cf055a0edc00582351eda4ec47b582af0fbe3d8412f94bd2a66081c7b1400b8fbe3d840028f6704a601b43e392cf055a3dbc037801701d6019c7598063033205dc7b288cf0886002a036c0051ece094c0338eb3007601bc3ef8f61002e03ac06a807900fa06647b78f6529e2043c18f80df1eda3dcc7ba835928ca48242e686ad2302539c4ef40058fbe3d8400b80cf00ce3acc06582b303323d94a7881dd0f8e0c7c7b98005107620d4447806d011a023c7b596371eed01b60338eb3002e1f7c7b081991eca53c418f8f7301d6018c97a82b10f7e3dd427393d701bd001600b87df1ec2019c75982b303323d94a7881dd0f8e0c7c7b9805d000a227c0878f6d00de3dbc07582af055a1ab40bb817b05c201b47bd8f75061a185c8368f7c800b019c759831f1ee6005c06780cd01960944002803301be11d47ba41dd80de019c75987df1ec20acc7b781991eca110c00b80eb00c6032c71892cf0016233c0bb820727023d8c7b5950f061207749e6400b811a022c0058f6b1ec6123415642b3802e03ac11a8f6d06d610c43e5801701d6019c7598079064e0004159436b846a3db403787df1ec2005c0338eb304be0acc1018f6529e20c9c3e387d1259e22941b58f752d265b3a1b5c0170fbe3d841018f6529e2081c7b180d5019e03340338eb3019638c430c835906d619ac7b9436b80ba11d4019825104c20abc2f786ad278d0d6600b87df1ec2080c7b294f100ce5b847594327802e1f7c7b082031eca53c407580671d66561c0408f732d421efc7ba42b3846a3db43ef8f61002e03ac06a80671d66018c46792f525aa24443e38835000a173404082af09865b6a12fc7df1ec2005c07580671d66023404580c11ed63d8c24692c0846b01bc3ef8f61002e03ac0338eb3021e3d9410192c11ede0edc22081ab011a022cb4a41ab8fbe3d8400b810f1eca080c0898f7901d603540338eb300c6233c96a87c7000600f404088891ee6139cb78406f8fbe3d8400b80eb00ce3acc7b8820b00de3db40878f6503320accb69806f802e03ac0338eb300c61f7c7b08f71041606ac97a88350ff2233c40e87c700de03540118f73046a3da41dd954925ba262c0c183590d5a01d400780df1ff23dd42e693c6846b01bc3ef8f611ee2082c0338eb300c6005c07581ab119e1f1c0118f73046a00d401d8f6704bb097400b80d3019e03340338eb301960b0c3568033297211d47bb82cb1eea241c7bd423580de1f7c7b08f710416019c7598063002e03ac0d588cf0f8e008c7b980cb03fe4b54b668f651ede53c416382351ecd008e0338eb3007a008a0d5c06f1ee21f7c7b08017019e032c046808f0002002c7b58f7703563d9c12f95cb1ee6008c3e392cf03065a2c7b44023802e03ac0338eb3019607fc18f807929e2008a0d5c08f1eee00243ef8f611ee2005c0d58f6506d63da41dd8327106e4b3c91887c71ff25abc2e6969686d7005c7b8806f03563d94a7880671d6602347b5800d000203ac8f086ad1ede0b547bd84f100fa1f1c44288972dda1c7c7be41ab80ce3acc0458f6300021f7c7b080cb03fe0664b5f944080df1f7c7b08f710416005c07580cf00ce3acc06583b700de3da40d5808d011e00247b58f7704ca0dac7b995cb1ece114ca788f6503320f52229c0cb011a3dac132808f1eee005c06795cb1ece022c7b1800900020edc3ef8f6100ce15bc79e8115046a1f1c3fa8ff90b9a108633088e0846b019c759801701d6035403e96af04690f560bf92bf26910dae0d5800900020edc3ef8f610416005c07580671d660dac7b68113021e3de47b284ed0332546c03d436b8356022c7b1808f1eee02347b58009076e1f7c7b0801700ce3acc06581ff06d6) (ReplayFast.packedGroup 6 0x2f127dfcfbf1782051c55d4fbf829605045874fb39a361c2c6904f9d96da1c2c5bb4f95823224da608c2d1169e0cca1a3c34b068e456a5b2cac10fca152a54cca991af230441128b649f0f2d9c594822b15a1280e7018a0318493e1655f8bcb045a2f827c1c48901bd3df660d8cd91bae3d6c70547398e7e1ce43a2958c9e033c0460d41938262064a7bdc7430e7e1d141358b4f203e1b8a7bcd5fd0c3903be10080ee83070d2c0c14f7789ca44827bac74d1f6516b628985ac9ee7084c9754f718aa657127b7cf9f226132e60718cb89dff155477f4f6d8a425ad27b5c4f12d593da60898560891b18a42464f678aa24d32186c76d0619030620580c09ecb18b498c4f6387da58aa131c2632bf13d8607696009e7b00dcb0e4f398eda574a26ec1e509b93ca6380940e9e0f041cb1e4eb38e9a4c22718c40d291136961c8949c997f154c9714cb9884e496a657c74f1f29312e1c79092985b11d423f85ca97b348ac0be8546979f3e0c17a4ba98206518a154c1030551077630d81dc969b016494540ef81de59aa593c2072c1d2bee19f96a28893015c23b8537096110f621e84490f292b761ae94788f5f1ebc8dd4aa982be05640fa4a999532089c1168bd8953332bc593458f8b1e4a9253dc7010959284620a898a93ff1294a9886a30e821a14b128ef51e0d277e1f686d2864f05ec193499b88120de411e8464932b1d848a782c726850b068958785222d09be160826e93170e1c4f5496785760afc39249398c523c0a498d22b0a85249e34094949223122493c4907857e3bc2482c7610d021becaf690f921c924060378c2e842f085c0de48f1828629ea229c28708a523be215902e91cf029c9da48e3880e0dcc79c48e18df626fa46fc745071e06e4a9648d98296073a463c4ad0966015c91148c5a3163f9c18b919e913f188c28984a10a9115862b0858c913b04d4ae34835906a211c97c48978e16312a446c76b23f921be2e4866690db016cb3446658cca2b747c2486b87d205a2425c68120e52116087824c907b519ca114839844e133e0bd84ce906f016c2e4925102d5207638089be901f43d484381991e551ffe17687e986be0b0a3f3c1a9044a105494f947d08010fae20683ea8fc715442bd47df8086125caf7809c833f0194031819e8f9754540f947b58bca535a36dc2bf0db6549495583928f3700c4872471f86f211921bbc55106ed1c7610182328e37066479447098bca57ea370c141028e2f3236bc2650d16498400e81648da71e9422f845d0d7b559c3cf429b8aca0a6a038c071295519ae2068ed88ccf016c76f84b28ccb026456e907d06364232327c099062e25b230cd42309a9185e00e802d02cd18561af93f68c27034ca0045ef805a00c48be8c61096517b61d494ea8bc71bfc6e045cfa50a16f62de814302962bea2decb4d028232fa05bc103016d15fe2a586230a3a1512286c4e30a1914fe0fc805303ed145e02c805503f51436a22844a8a17033406b824a8a13521c14e86a88a0f102c14e943e89bb040c269c0530165133e0a0819d253249da265c651118e182a002c00509961bd43798e0489974dc4705448d8e6a3e3a242c031061d114ea4386a6888310541128ba88777102ca2d83b2873f129c1f1436b8f16152a1acc4052b9a0164948434d881e07da193c77b033a201447e430d8d0e13443704309a35e46241fe90dc860f102ca4f430388160a3ca0642b3880a0e24ae683e726521172158c54b0a8e0a6e23b851c84cf23046f64265805e007c0b2425f84be050c0a38baa84bf2fec0a08cc284bb09745f88141197109760a18147174108d604b85652a11008e0118fdb1f7e0c547e84215984a050466f41ffa136412c0cb8f4883e30834b1341dd84324a020e0c21910bd06ae39e874507bd05de3d584092925055e10a81c081c3044c90840df82964a742de40cf88160e340ab949e81971d3cabb40c9881a5202062c37f2bb24a5a060c29b02c60eca05fc03323d2127cb1240bd820e02c2040c79312e20ed4095805303e202cc316816680df0a4c548406d81f60c0a033c40908c1008e011918306324502011c31b062e44e200bc78b2265002e10b94f8801310149484005873e24e46d6400380ae52e2000c00100123da40018f7106825b4a001c0091ed23cf400583b700123da43ef8f6100ce3acc0028f6503320004064801701d63db408a8343067a000c7be8f6b1eea178c8f080bd0d5a3ddca289248801700247b487df1ec2019c75980051eca0664000801701d6032c0ff80231eda04541a1833d0682000c7be8f6b1ee23dd42f1826509d2020400587c727663d8a011c0091ed200043ef8f61002e008c7b580e12dd1008e0118f7100123da43ef8f6100ce3acc0028f650332005c07580cb03fe09940058f632dd64daa011c01702263de40048f690fbe3d840338eb3000a3d940cc80010192031407596eb00f21f1cb778a988017543c192885f0c4a4c4a004c00106963dc41a696ce800b000400b810f1eda0d047b883432d9d000e00083411ee20cf47b583431efa0cfc7b4969923e1000600b80cf000200247ba8003017e53c2001c00100ce002c00b8115000a3ddc7b280091eea1f7c7b08eb300de3da400187c70fea4b3c91594a90b9a1ab4b6288e4800b1f7c7b080670aae0012001cf6500de3da43ef8f6100ce))) (q (ReplayFast.packedGroup 6 0x102c64c825d0c76190c20584070e0e32842fa8aed044e4332383c40b0c76097413a878d0bc617d43838af72b0232ea383c1a90456194c57492731909194e20a87c51ab509d63c6825d0c76190c207840b080e178c37f806f049217d40b490f904ea194464a8ccb1956321c57a822b082a409421b8fdb10ed19463288d3d1a562c44671822b1ff119461c0923f109e21cc239865101be2cc46cb83bf19ed19466f58b5b1a221054438447387022d1c6e48d03077f105495142758816101c6928c9f1aaa1ca406f8d5e84bb054c31d8643081e102c203878d04ea2f0c6058bd1180e2e841c085e317662b1c2fa841504ba4a8a13ac40f02a630943c685e30816103c5d584070816103c31d8153077e09d42398bc9177a2b4c1c08415042a4a8a239c4070816103c31d8153077e09d42fa865308e62ebc9348bc088e70e04a9b8bb1082a097c95143bf978a2e8c60a8ac90bea2fcc0a3909484eb2efc5cd8bdd07022e6c55e95370bea2f320a9c3bf04ea1ff4239815309fa1bcc37a86510e0d1ca60378d6e8e0f101c6c24651880e01bc6c045bd88ea167632384d6877f190c0a987fd08e616741df923f109a4c3c936863b14621ca413381a928f618443838e008b3b1ff40a98473247e215c47f82750c76103c2de859d0ef516f63fe815308e648fc42b88ff109e09d4207877b254216f44208acc8b7b103c2de42758ffa11cc0a9863b081e101c5758275077e48fc42a88cd1f0a19421dfc3bf247d09d63218407081e2bac23981531796355413a8b1a95d71ff4239838102a6190c5758be103522e925f0c63b081e2f82575caeb0ffa054c23983810c862e96133892a95d71ff40a98473247e2134987947b24da18ec30787071b3127d64a692e525f111ce31d84731a892776586872b844e06840ce81cf03aa195c07c803b203214b48464473880e34a4207863b0ffa054c239872b1fa22aea395c72b205d270e28288548e571cac84444738ffa054c115847308723b54439872b13e911ce1e08473077e0e72239c22b0d2611cc3bc872b11a30e641dfc3bf10a911ce47a88fd102a213c46681d508e6195c29684c487830f043bd47fd8b1618ec321840b080e054c3fe8aeb15ea2bdc57681a9146e22f640d88d125111ff63fe863b0816334c2c5815304ea102c3218ccc84eb089c94f881b11a24a920a9c27502a6102c57f41538816103c0a9825e8b17103c2058baa82a718ec321840b081e09d445e815302761dcc20387930b16270c6448c8119162e5c63f822b0dea41424e1c793080e102c20786430c761dcc09d8153117a09d42c58c83167e32b42cf839f0f26172c24f89c30f2233743858ba513ba3344a269051127a1bcc8be90689907101c20588bd04ea18ec3b98643081e1e4c09d81530b16335a607c70d19652fde8628fb7038a3e8a4b5c0192c21162e12489c30b3e172c8bd89e30956162c4b58bf68b1709246448c81190e320c1fd8b9718fe08ac2ba81a92176445c2c581bc97ef513449e948722fa2cfe10c81bc8dc31b8458f4275880e103c13a840b060925167e58dda908323249434653881e01bcb3c460b8d021aa22dec06f1e01167637a86f3181a01bc60744038702205c409926324da4c3c992860d0c1e100c2ce870704aa21022bbc22b10e621dc40a8861119a51cc307865301e642e22b9d5bd086d09d62078ff304ea15cc2bb860b1e021dea2bbc573028e3fcc13a8577045a1d4c8444577881e04ec2bb89e300de2fa43868c1c8aef103c0378bf68ae709d42078ad084eb05047ce813b117a3fcc0a581410626190c13a85730456102cacf806f027616f44f18b3f0e1a2dc22b9cb33165e278c596870d166909d659b822b07021bd43bd8e9f1fe223d447e88ff04ea1c2c20b8419102a218c466887928ea195c21c85730aee4c1c958947b035225127f9c63b16ce103c31d81411825325e3c9859f0b961e44255917b289a3cbc09c9486917b103c3fe8b1702822f1a3fec40b1931100633a86a882a7101c205840f02a60d1431d8401178a2aec8f5860b845a22f2282c8cd0ca11006203840b081e054c1a2863b0a0a100464b4505880e102c2078153068a18ec0a08b13080347ac1e0c8fd077f23349444345977e32440a08b0c82a7101c205840f02a60c165ed8ca702822ca20a9c3870eae1734189841523d653d41e088f511e623fc0ca81192b12218c430885910f21fdc3fe91e308020efc21a93012576212404681c51fe60d1412b80fb097e0c14282860b0b2a5a7c79b8152a3e30244199519f854e0cca8c5c70d196d460e0138164a3031c346974d5184e2453a6a5cd4b0e1635428bec7430e8245060c38138a27306a4954923ea2670a4c238512180ba1a849c7510185060a4401950f984ba2d1c0a58af4a19b327c57692731939324e6498fbf15d5324e0a08143192542e6296854f25d123de21b887310ea213c47b9484a12b4a745344cc5835216540a585b924a6229a5a2d23f044a56c2580cb01168a050c0a08cc496032d4c569814b1601424e09c81f4842b08545bd508da8b2027a502c0f51409356e20a84009aaf356c2478d56a0f34094acd907881bf124c06f507d8ee618125d2ccd1174a08ac65150738e16353a817d4a30ca135e60a58abc97f32fe46bc4ff9a4ee40947f6c8551fb7201446681a109e2195a7e8c22d044a) (q (ReplayFast.packedGroup 6 0x5499e4657a506195a229c01508a50f5607b83d4967300540ae945c9663049c0c64a47a4e2063200ac015148d2c7e3159362963711a424b4b13853a523a588c29d06712c3e3d5840925fd2c360a38a3095d32ba41d94af782c203243a2962495eb138c8914aed8c42528228ac6070a292bae88e860495d31d142e54ac986fe3e32561c41529c6478a25bc40f096d02ee05d807a957f058420696250e8a0eba55ec5a123d92aeeab286d2883b10747af95a123b129e61ad8738883b10747bb8f5894e734b42ba8d2e947312943168ecc946f1d349fc85c3169900860178021068a263ca06495f8c62152a17dc95f05f5287e50f81c9038e408a50fc001038a3ed24eed41d054d270e5a78330933b42a47084961812629ca4afcec1039607147c8495d92ba3f8c07f8fd492bb03c4079919a92a73f940e5911891b30c547dc48d1827e0ce2006d357001a254a465c50124d523268f485ca90ef21dc32548a78f4655ea444c741212521de3d1879e90e729e4610480784163e9a401c10f088e0dea3fed12d224a1aec87e44f389e605b435447c58e0237021e6c3cd0e8d1f0678186028eb719742c2472b881626722d7c5af02711ca67b3945f2871194604a87c08b770344072858c8b1744dc7de8317227d15de3a693f480d701ac026962e899f314456c8c351852133c5c24505a39257248b5450398f631d2265c25f15a2052c57f44739f4a000210dc21b031510660f981fd0c4a530220bc03901ea066c03c4403822616321f3c42507ce1b4a1a2c3e9297d0ac63a285a30b4a4c0c06442ab815e3be212ed2ef1c1106963c6957b0b020ac4074414d885655ea0a4c59724e904fe0a6840f02a6309431d81530c8605341a2858b027e351c394814116d104fe09f8153029a190c6fb413f827e054c0a681a91aa504fe2c5813f02960d1411581530c86053446c881724c622ac53495791a8504fe1a281530c8605342c5813f1b9a34e43288153029a2d4a09fc1a50b3e0d14115863b02a6103c321814d0b1609742e684070f260c4c1248b3f05562d7c4ae8b7512c22ce40d487c50276052409f85cb0ae6106420b85bd0bca42fc201857720c613040e8843901e22222155c1410ffa48fa0d2c643029a054c6a183450b1617341898b1905561cc41bf8383070a050411589c3073a06942398876834b050411589c3073a287c510887108720d0494488c91196205440181cf03aa06740d280f10082406498887f70996140c3d84473900a2064466872a85570504468414d868a162c31d840f0816101c2fa85bb08e60534115824902d20aac0a0901b07e214143288ce10ffa49da328c1410f8914168c888a910810aae5a8814b0b2a16e4458881b201e2c5a0a6c4730b7618ec207840b04ba17d41a2858b080e0c4c12481690ca214145618abb159a2afc2ca875b212a053440388a7116221649878dd510ae56548f186770cf231c4155935a900f165433d90210912293c565450586fe08b4a9b8bc1082a21c428288768ca32fec568953707022ebc55d8fbf07e208b480d4473868a16ec321863b081e102c2fa858b080e11cc5e1838117e209240b48ac7045a051c951901b082a0fc45d944738b76102c20785f5068a162c31d8643080e08ac3288d31049205a487c847307e2406a328c40b081e17d40b4858b029616ec1a2822b080e18ec124864320360fc43c28651100e35022ddc6430c76103c20585f5068a162c20385bb180e372469e8d9701be201c6f545bb8bea16ec5e28d33029609240b48b13044a406c1f88ce5109b194c1cc45bb8b762fcc53090948b7706a466285bb02822d222ddcb4516910d162c581530c76190c20784070f260d146938d6d17a635f40d485f51ac255e40a58595109a21549368819115e51c4a3f85bb09f6026424485491aad0d163218407081e162c0a983451ae62f4469285f51abe21cc6b780df1aa921ce1a28643080e103c0a98d730bea357c6928bd10b16201e7c18a4e868b054c2038d89080e0d142fa8d64868b0c4c203840b081e162c1a28d7521290d162e6834514d222c4454880711922c3493488731162206c42b8d75247e0e744ee8bbe90e746446bc8a688ca75054534458b8c76190c207840b080e194c2fa858b193a327c5cd8ca119222bb4383c22724e5162e20586530bea18ec321858b1932334c6668cc3045649cc57f46538816054c66f42b1814e09d63c982b084bb102c0a9827519be101c0a982751b1218ec0a982750ca609746a3870719de49dc3fe8b188e0f09d40a9825d0e0e2c642cf863b1a8e194c3fe839906fa20fc6a547fd909e210212ec1530c8609d46fb825d0c8618ec0a982750ca61ca43e2d56f201d1ca63fe8dee8e0f194c31d81530c8609d412e8d53247e213442a926d10321c1c0d48df68e0f28dc6f78dd30c19194e0a9827504ba052c6ee825d0282190c0a9827502762d7c58c81a912c6257c31d8b690456103c3298b0b167e28e42f28c9684eb1ca4383825d04ea18ec20387c5157a052c0a08872957b2af42fa90951ac12af684a923f10aa206494f822710e717d458f47c584ea097439481a90e0e18ec3e287fd2ade28da3fed23f10aa206494f822516cd1f16383825d0282052c2fa8b508e531c1c12e82750c76101c6948729029605042fa8b0e8e5335142fa8d3714d222a446492888e0f) (ReplayFast.packedGroup 6 0xf1c17848eb80423ce47be88eb1967129451cca3918ef36f470648eb80423df41ca8c7705263f3c3768ab10c5a23aca98864324524ddc77c4c7798ee00821e4c3c907a632ca7c8c63b20f92c366258fc709462c3279ccf39004136a61f48297292e172414b8c7693a3008437689d094731bcc6d448eb8c5e1bb451c86ab02b223aa6d4cf911b513e9e66d86f319613e963878c309f47357438a8c4c9f1718ac7c54f918e1a36327c5c7ab24b93e2614b940c9efb00847c48f391f161bcc6d48cb106063df27c5ccdb060629f27c4c0211f12008479c86ed0d5612247c586f30ea62cdc3bc88f5115254e46c84f8b9bb23fec5b94f89852645d47fd8f8596ee1c3c5724f7d8e1e315279cc74b0dda1a0415f8f3928663df27c1c299050e00ca7bec9250dda2a44841829900653ddea7594fb0d4d04b609694fa98ef1bb4355490b8d061a14428457f8afe242c0584a7d9c1a1c3c63b44458d0229f221dc43b08892c3634084ab16193cce42885069e03006c2558e1111d71bb4a98874b124a1a8c3a0873b11d53b4e27484e51dc13b360ac96249d8332243514eb397ae08941158b629c8b16fc3a34e319e9e0cd2708c9250dda1aac3528e09895632226f7cad50e1e2bf26e9c4a10d452f4635584a117a1092e06a80e5049536ee93093f89b57089476a4d3fa1aa23222c9c5932b2d31be3878c6e998f1c3459e461f8c3e1e5229fc6d72c1902d629f80b52c1532465968746983301342e54b0d8e9a2cb46484a31885603a24c7c13f066d21460b1885091e3426c0cc8f488dc71b9437185692b0523ae5a685ca912f01748bb45f1912e30622d7c21f01d115ce3858dda8043008437a8eec87cf15b435b41a58e16379a010c773000a06942b980210ee617cc6d58f7c804306942b980210be633646eb8b6d028e0f9a21bcb0d1a910f9e4608a311a9106962f88de30b5e306c2b9892516da06941f38cd90c6e05046f98597227235220d2cde316da16bc60d8573124a36048f788f1044a23fc6eb88790e9a10dc209863d0c7e18dc703870d1b76428c0d2893890a3056c019472384860fb41bc845a8b5f1dcc00285730c7a378c3aa862b0dda0afc0108cd90e4637cc2cb8b6d23de16bc6a48a3111ea375c1c0813b11d619d4a8f8c2d09a91c8e31b85728b5f16bc3aa8ffb198d16be4d58b0d1da634fa2b9cdfd1b5615ca1a2c1b70b5d00863b7840d07122494376834500420fa4a0682bf131e0f741f08f3910a115ce2b985f18ee600122b9ccd90be2249467782bf0ede17c43b989250dda36045b6822d2b5e3ce47fd8dd70e9a167c2388ef519222aa42b98d488e431c8c39080e89b9b3bd46e4c159006535fe0ac88c8983335fc62445f18be226f460c45f18ee600142f88d491bfa36041158dab19b20e046d08b6d02823fb41cc4dab8606428a2f8c3ed0be1366609383e08be30afc3b789250dda10944ef8f33120e50a42f88793247a511c915861c9b2f36948fe4ba184861c7a1c3c38702f627ac9b4885b02762e82158cf9f0561364e2078d7d815e18c40fc4d7990f233126b9c3731adf1eac12080669adb0fcc3954d618c52032a6afc4b308ee488a6add5f7119122ee45d861098a328448f18c5105fe364a6abc22d1dd535563d28b529a9742f43cf4d478b3e32726a1ca4707b534f609c8d39873e00ca699c36d06ea03a2698c0d306c23c22695c20f032134a606a80e50489349e32380e89a4b3e248408319211d33de67b8d250a4614847ee4d25a36614ac7f04cf79fc6470429291b499df10244ef4ce5a2a61e7a671c85f2c1508fe213823e99c3143c2014cd182763312665d0e120093186afa84b0914f10ac453498b882a08b48ac898a877f0e041df45738c0638542cf8f39094e2fcc630818702720f940d184130ae533165128f8b096d2d7e2078b5e99770bcc65682ee99670bcc1778051195b042c0424caba9ae57aa30cd4670c3132860728724990f2bbc7e44a3786f2321a00ac015146d232600a88c88ca300543284961802a258255dc0151575222600a8888969b00545a642b1802a0ac235ec0150d79069600a81a4993f00548804aa9802a2aa246fc01511bd1b4e00a86d293ff00544ff4507802a141a1ddc0150775142600a8508846b005411a45ef802a17ba0fac01503e9327600a9320992f00549704003802a000a64ac015299d0ad600a82b4817f005405f4c91802a52d2644c015290d321e00a938c990b0054b0d4c83802a587a1b7c01506dd320600a956498ff0054ab64c7b802a559a630c0151d65316600a8e3098870054a5c4c35802a36aa614c01528b5305600a94488b0300542c04c07802a50fa5f9c015289908fe00a823e97c300549814bd3802a43425e8c01518c1093e00a824e979b00547224bcb802a5362491c01512452f1600a946a9787005497b498f802a263a5e0c01524492efe00a939681d300540744033802a00ca596c01523d12bbe0a5814315dd125624a8b2c976331543878da8975f1e844854ba58812568a4efc76b13bd2e8643195b303ed2e161388a9296eb1d4c62c4b698622407c1ad879e93bf005421289de96a70fcc2028373051e2d4a5afc0af066d0f9e20280150ed60f9a5a9c72b05ee4c1423245b1805a16c25a4c40708c92d1e6c687111b4102e605c8a0f00a6172a267cc4315b2133c1128b84968b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe844db46eb8eda1d0c3758c28936f26dc57bc28f08161caca57838b17a64fbc056833786722bdc19b4bd396be12dc57bc36d062126de181828f08160b9c25b89b687433c0461d87c3051e102c53a8c910b3e2f4c57b8ab102c607d455d83a10b3216b426884870a1e269c1ba836d0c924b5a4d3c28f27422d3c4d34c9198763c043b9840b0e9e24e430145d58baa306a33fc745074219fa4d3d4af051e0bb43f28085134e034c39c45ff927217fa25ac05b09691e6e3cd8f011876102c3a7877312721812248c49309222cea3cdcf0108160a3c03787731dda1d3c0628c3b0f861e6c39594af02c63dec6148cbb2742127c1678c910c0613441868f690839324631685f30cb6150c915841c8f371f0c316840b051e29d43a78f930ece2f4c5748163074207d455d879b19212f4e2058a750e9e127c2538c2917a6170c1dd4f93851e2d3c16693a09e471f9419c4c918ece324261dcc3b1e0327848514be18e8a16942d18be107610bbea6d82ee9dd737d46b88d131a820bfc6344c9183ea3242766c40d28791bae26886ea8edf0e243b783e9057e0f843a7818725fa2f824f5c29500b60ed23ddc7450cff3d942cc465590a22f841da4599871621441cf8c28878719543238c80855f090431594530252582a09ec13d10b205ec4f583c304a60d2c15788330f6219fc2cc87ba942b428c23880af0eae1de479b908b11fe09c409d88791526331450a4e4586e63f3a718c78d06610a863868d5c851b058457b962505420a32708c7a51add38161f984050e9e0a3c1b994af1ef60cc26b7c57708e110de3b3863d086d26de7ce8a1513f608947d987571aaa050c4db8dda9aab1de476a88f506ca20547cb83389a1336d43868df499cf01bc7e74cb389fe2b2a63fc7550eae3422627c37f19d930ee037847098734c946388ce69387270c1784b6f803a0a0cac94b1388162c4a5a9d0031f263c8c85a4b398ea632ca51cc7411d9a3222183c15d052a0a14183415d881a507c1da815d18510c1e2068b3918520eba12cc25918721c2c61d42598e1e1c4c68c40c58ee6249437680c51472001412c8b530eae31fca898a45241a1d0c3418489060e04ec4288b6f1b2109660628773000a28e401089250dda1bcc68f8c4f2a26291490687430d06122418391eb0276214447a82591bb1342e62c86a50e86479a659c7550eae342a51cc0c50dda28e46aa8eed1ade0a4c65986aa9adf2ec46aac0c50de61bd47028a390dda313c14986ab094a31da51cc0c50dda31fc6b78eed1f4e364414986ab091238445f28d5506ca0dcc6ac80c51dda0a4c37686ab091238445f28b530eae3b5412d82210276289451c4d55881e3552708cb5306fe362a6d4ce31066135be63f80c50dda1bd43798e0519b60a4c35584891add362e0a58fee9adf008468f87571bb21de447a88a92a722dca6aac4b7067202a4a954c7f9762313e37980c514f92d4e0108cfa818b31fc03780c4870f040c19a40c5818a3bb2146c28d165908be1178c4f0e1a314a117c70f0e2a362a062cc7f00de31fc062822f0dea008468d83871b022db42f98de323d623cc42c8a111a91175668d91eb11ea218c42787a3019633646a48f1f1dd607142ea43878042346c46086270dda101c3d5837316da2d4c66c95a7183609046b784130be6378c1c38d489a8f33746188ca705fe3262698ce071a3631cc6a482ff1b01331e38a8ae498ff3f3c37680c5214627663409550845f08bc03786ed045e031421ac6812aa23f3a180c4a307162142117c6f50d5a00847038d1b1bfa428c1898c7f1b0235248f588ff10f223cc42c8757082a27647759595086a0c04393822f248531fe37a80211a361d5c37680c51aaa33643d28b6d2b4e509460d4abb8e9a351a4f9c7e505e1251e4f989471ea213ac7ab49d1a9223d2427491ba933b041c7a741538eae569c66340c5818a01bc0a9492babea12ba227c1690001054e0a98271018a00848f284459e6e439c6904153888a031601087731dda1bd44ce8dd71a3603146c091eb11ea23fc43188792146113c66c840b051e24aa062ceed0dea008468d8dd702a6378c37690a31aaa031221bc6d3157631fc38f40c599b203145b642ff85fe27620a9ceed0dea008437690a302a6375c68d8437051e35548f588f511fe218c43c8d811a3624ae7a18d48886f346c3ab8cd9086e2db2227c37f0eae47ac7ad8f37125623fc60d8271027621e4662844e9197051c46549418eae0dfc4a048eb85920b7c1f043c9824e5aca010cfb900421bb44e8806f052629143558e110e821d0c47587a30c7e34c431b9425037a0f242e4813893a33c0447589d1084a36a24e8c8eb0f462744780876b0dda352c3cf80d305760d5c9b983ed1b5300847dc8da90c4e0a1c4928299165a1dac3a586ed2a623c0c7c18bf30822056472285ca9e0300847dc84451b521bb44758d31084a104c46086271f4e1d2c49290830d4a1aac7088f031e022cb43a183c90822056409c81a30ef223d443195a51a9a1bcc69648eb91d656ba722c74b0d3e39127dec40f29053ee64758f7d8ee61802698c7a30ed61e7c6a58357057634c444b86aa9e7318f407449d180421bb43b582bf11d62c344e84e0da7f2059a586c681268611d487248eb80423df458688eb1b523e9a586c59f0e9624943408b0c9b7b462c66e43c785ee) (ReplayFast.packedGroup 6 0x23fc43c870b16960af488e8dce857b08b421c83650bad03260a990a30eae04f4062877511fe21e44f8870b019217cc1d087730e060a3c2058a3f08720d949d0833923c227ca064c28f1d9a3e7c19380c882a7054c62f8153027a17c406287570eea23fc43c88f510c61c2c2f982ff057a1c3c61f42ff95c224b458a42bd85fe10544388c6a82a703143ab877511fe21e447a884f02a6358c3858cbd18e249dc138813b15f233146d74153827a03143ab877511fe21e447a884f0ee60fec4f88a8f0e16054c4d5859f0e9a04fc062877318e249dc138813b134e0e7c2f98085049228fc88c84390e060d943b682bd2b1a0cc20a9cc0f02a62f9a547c9f1018a1d5c3ba88ff10f223d4427870b08e2336493b813b15f928d63248d2690b32b04361c4e31e9519e64178d0a8c272bbc6438b9c827b04f47be45d98c262f122ebc4b71b5d0d4e1a982c2886b08946aa43e3937a30ba12ccf5d146904f609e83e304b23ecc873862f0ee6103c2ea948287c704f4690425b852608be31786a92b1e45bc341815f1b9104f609e8d59086a09642eb813d04b62ce40628775045e34b4479885911ea218c17f8c5115b108be59c80c50eea23d44278c5319ba1c4c79b92771b3e09c409d8ecb045d096e1468eec827b175c12c8435167203143ba88f3027a1b0c12d8a8f07c61dd426188f3116617621f1c70f1889096e14689f0827b1dcc1f1825b027a19e42eb8435167203143ba88f3159e3e946ea85970c0618dc7754acf967203143ba88f510c6319c4968d3a87c7096c2eb8259051a1c2c698413d84b6175c12c843516720f8c55180c50eea23cc6f28cdb027a2dca1f1c28d0e1631ba12dc5d704b210d43b98acf07f6337412d8c79027629f43178e0722f613646f384c307c657ec84c4acfa1460a3614b828c951f2a8c5478ca48bb32ca40bd85d8951f2c9409e8d668d872ce4062877511e622cc9c98d6915a2360a2ebc77304b2103c317874d0f8117563d18602899f0cc419c91e12bb50f8e0bd8b76864f19fc2384259886a2ce406287750baa2d041938bbb11ea0f8c42788f3191e347c33c8259186e18b425290e12b2e33b21f1c77307f62ce4062877511fa201447d88d711ea213c66e8d1d160e33cc6868cf9028255a411284c3073a2ee40d0872f0d8609c41b280732cb50c9e2ea8b41086a2ce4062877511ea213c5678ae30e1a2a3c19383e30e1e309a1f1cf3704b62e4c138813b1d962c72193c7730c0610d459c80c50eea23d442785d516822b8c193870f099d0c9e3138a8f159e17545a08435167203143ba88f5109e2b8c06287750e1a0c9c53e867915fe2f1c5db43278eea23cc45988f5109e0bf41128ae9094a336c66484c302f60c9c09d85d70b220f8a574c8f5109e0bf465b4ae399ba2b8c5b58f3704b609c409d8ecb0e2a2ba2567c7730c06189c5ab8435167203143ba88f316822b3c5d3867916e212945d58bb791ea213c47990e11ba92e9e5518ba718022b3409ecf37027a096a5b8c5d51f9d2d5e21a8b39018a1dd44798acf0baa3ec2567cacf17c5242ea4a952912152d062ea8a8f052e2c164da8fcf292a242e4858eca959f22cc5678c1d180605ec568c4c30bb12a3e85185d58ee6175430149cb97b608b460945d59396175421a8b39018a1dd447988b316822a3c5688cfb191e2eec6878b0909864954ab44ad1991a2c145db956b19d12a3e31380c50eea23cc42c88f5109e2d5c1bf8b71151e2b4417e870d21c22f1e2528b4295a330145ed8ad114222f1a5b8cb731726307a5abcca717562bfc2208c98968333746908b7717263082574cb4117262faa4e5c5d50ee6272c30140c1881629d428486a90e8603024e5c2930c4e272c283c4a30956172428349cb881629d4284816315d11a4641795312a261aac2558f328bab1dcc30186270baa1dcc21a870313960fec7768b391f6603143ba88f5109e1c2c3b980c50c06189c66e825b16ae1a448db937f16e2130c8de4b71983a05045b846919e6e12243488cca96af300c0a08b5693971dcc301840b0e9a189c78145d58baa36022ccc7450b3116f62de937e8bdf00a42f7437781ea0dda146c9cb1f3e0a32096c5c30259200e1aa8802986b04447b943d18d06374a0c9c3d1032530362d18f6497f307a42e3816897ab0cfc41a48df8722237a0d6c2090359265637d89948a1b00f42864507905e141a5c9c7572b4d193e1b2864e8bdf00742f74a1581f65af24ffc4f12c9526f6a9489fe8a1320bc284415d986a057221ac9bd1f661bf40378434937b0e845ea89bd172628525eac9ab19ba462c5d1c6fd13b12e4e37e8d511e6d2bf66628271187104f6022885906fe577409e49bd937a3df2565caf90e162bf254cca990e1628fe5658f0f147e2fe2565cbd5159608b46064a35946a2e8a5b5c0c516d61dea4dec9bd21461bf421a4ae395c62e4a4dec0c500de1dec47a884f19d632443858f1f1f3a05044de4c91874232447ce814113f533ae1d0806f135532460628ceb19b930ee8db91bd09be47125dcccdd04b633cc5838dab1771305602d93ee936f0dcc1f9872b051e381460889b727dd272e7cf8c14857b0af41b682ec934f029c4e5479b803e02b402d8ef887433c04147879b07420fcc6b68373134e3046029804d18220bb24dbc3731ada0fcc0b189a687431e6c780806f1876)) (q (ReplayFast.packedGroup 6 0xe2c1614655937628e438143ad93760fcc0928405075a1344302838d8d0e3dd41c6838b0ca90eb62c283ad13d627842568b5693d716141f986fd0c1712b45db43ad93760c341f98125080a1a1c7ba838d0716195400f83ad058a0b7464143ad880a0fcc2c283b50b92182c5db430d8c0a0fcc0928405075a0ed446e8285061a27aa1d7c7a508c90c3620283b5052a26ec1d78c290e7e2fac165830d0f3a1b4a5f5c405075e1cfc375c6eb0da50eb61f983ad07160e941768beb0fd22ed41614beb875a0fcc1d2816305ee26ec61481250b0a1bf42688eed0b921eba1d6c15b02c626ec1f98125080a0eb49238abb050a27ae381894680e327ac0384be78b9256125f1d12b09ce44925edc5371dd20cd25ced079033606647ff4827973a3bf22c5d67729ee414a13ecaad0b1613b427391a3231a09f48a6458b955a3d04413827d0b152f3e2a194a908392f1e01784b28dd71e743754b45a23e3d540cc90a68cd759745a24125824a2f1c3358125178e1ea42fe862f29312f1e092874f1f16180a5ddc62f0c6212b25dcd59b1df92e7685884ed214d251e17a8947179e1fa43d58bb496d72e745b3494196d63caa313c1972131049609289410c4e4d8a5dbc7af1dd90496301812512812ed6581845a974f48ac20e4ba193a23bb2428cc2910a12e762ba8b4296f3141c7764b718c5a1522359c6271f1d1ac65b886b10d6646fa5b8d1650d5e45b2575c7a9255e2baa5b5d16509ce45a21aec35d06152d5e20e8eec87eb10141fa87a908c92d1698283b49683016c7064b1d80b612ca58ac0ed01ea3eaa588d12f1f860c648ad494192821802584cf2921452c1e017801f02cd2c169f783b49607034c071824695fb034cac64aef807200dc000494785ea1fa422e441d928e1072575c7ff08b92ba62b4946495b30b1c87245078a0e2b6427884eb1e892b667a584ed236d2afe3d58ba093a3274456c471fa55a1c7c05847af8f5e2afca138f48864f172424f83269473101446e82971472506a571c4a50b092b861298bd52c8d2b667a591c509ce46f2343c7430d0e1a24428c851075d2b3e3d2855f159d2b462ba8dc2959f100c75b8464957f550c26f8f44951f0eb41d78059242d29d61ab872494731a84180897093e7016c436802f02cd25061fa9545128204961fa87a9080a04924a0c3f5128127c691b8eb68a0f47147a484ef236904966b781250aee3f3a092c50702490a76092829d182a0ed24a0cf29214610141b98d6d051e30449f7492d8ec20fdc86b49119ca63c72438c625290520be6448bf312791b86a9484a5147101567659529094a18b48bd8ef900aa2324b3080b101aa041c28e92588d2312dc5af867986a256321afc35f0c670d843cf45d79d961294b30829f119116d65348ccc8a13591407444cb81f201ea1ddc6750b6a4012144c289077511062528aec886b3e0c54843278b320eba182c70b19f90bfe1138c46857b1a047ba42a1844a272a12dcabf1f3e128c0ae42599aea1b8209ececb292a03260af8159191103064868c43285502a60548d210152439c0608259015204f409f80c9051e0a8467a870d16122eec4608d01044a242c6aa81431a090326060813d027e0a841498259015233d46478b09177623040a084348183030405490e6818302a412c813d027e096c1d0828f054233d40608bbb1612345c68f8d05045a1d4c06440c1905e0a3c09f8a750d22030425584a318522d14b1183ba84b702a412d806f1f65096e0628259027a04fc054877b11ea213c12d8cf5191e2c245dd8d171a3e050411687531aa9096e13882930e162ed464590c71605096609e863b015209643b984411f65096605490e7015209646478b091ff6341212cc2590be604f212cc7730c0a04f409f9131018a02a412c877b11fa2334150825b094a33ec5848d012886345a150c0a91f65096667a80a984b202a409e863b16ee353c6ab8e0084b302a46c340cf9b76059a064c1431aa902a609e80a904b203243ab870f22ea3e145ca8b790c8643a2064c0c9019e0a5c5828259827a3e4406480cf0f8604f409f8297018212ac25185c9180d033e05480c9027a096406287570eea23d442780cf018a1d5c3ba88f5109e1c3c38682bd1861096615080c50eae1dd447a884f0152032409e8293027e09643ab825f24ee2eac21a8afe84bf132c12f8b5084b3031406480a9054204f414985f3027e1d5c3ba88f5109e1c3415e8bab04b2462c6aa813b13c50af693b813b13c62fb40a08b42854303143ab877511ea213c0548ca7060a49da054c0c901521dcc19340cf8e1e45d47c292c9186102a605480c50eae1dd447a884f019e45d47c292c91a8d033e05480c9027a0af47e740a981520314064813d0ee604fc14987570eea23fc43c88f510c63d0c3a5911d0c0a0af48c040a9818a032409e82a105fe0a3414b840d0eae1dd447a88a90ee619e42208d6501520b9ca0d8911076902a6067840d162202a428484890cf618cc6b84441851a1812193c28d081a1d2c57542a185420bfe3878c4c857b167c3a5952913c63bd4252815922de32241c98f2e85430a846b28b291282329a150c0c905265094800825b094a0a82064c0c90b663e4409e41538c761812064c0c918be03240628153057a1c2c5a58bf5088234d215ec0c91ac5054e0a9828f081603243a78d6323d6) (q (ReplayFast.packedGroup 6 0x34ba146c26b16d10a163d284272af509a63a1888882c71c446d841538e6646a202ac44100a9033e534917480d701ac06789f300d6054c0378a8c819f1e84496407180ae0cda035c06b00e22ebc52d407180d6058c2fa82690c2e033c1818a5b1e5217dc2fa874f07120a5c03840cf80d6058c2fa82691e521d8c3a78285052a033a142c06b02c60fdc2fa82690f422c1c79486eb0bee3bb4aa282850816032c26783e905d23da40aa87ae850b01ac0b183f70bea09a430b87a10ec63ca4004874f06b2033a134c06b07ee1cac584416394b6058c5d7806a82c7058c2fe806b1e52296c3d08d612145058e035875f156a0a1403583f70b823ca4375816314b61e8431680cb0bf21d7c004874f0aee0fd41d583a30b861d1c4b8826907420bb406980e701c215fa142ca5b0c5a01ac1fb8f290f762f8414242898bf212ca0b0c581244501ae146816114b601ac318874f0ed2054c14783f30f8612dc348801d00620a2457b82e70b4e316458e82aa851b0584035840d14b61d3c2ff416193e6296c035828d1f3e0584158839f081a303432a8c06850b0ec414289a683d3130c84c406b83d2054c3a7840b14b624e42d6806b295e0e2c395828f06060a74582804d0e060d4a035c64300d516b600483030b590a76205890b05390fa630b876900121e2c3c982c30c921e7c582842f06aa013417643b3a37a46dc42c8c3a83d32664321874f02a6102c52d893913e607a400481530816296c3e1828f07d227cc33f83b30276258a4ccc0090e9e054c2058a5b12720fa42d6c9f313310a5e2d685a70d163cba0a9c9f302a60a5c12e415382a627cc12e47e7803a02c20a9c7e714b6242c0a947e793d6296a180c0cd010901ae395813b295e102c147830313e600242fa81630fce0c040354359809a1da4161835905da191c53a94e10f3d296e23889f31e52558a035c38907161c0c03547e99f36402c0004633aa7a296a161c2c30fd218ca542c0011d72065c7c04a3ba7b24db43454a23885e352a503caeb165526666a98b7b1b12348c6f4898b1c05258e6128d5316f62bd46c447e79332258c5118a0714761f9c5424af59a461f9c6fb4aeb9632105458549f3801227cc18180a88f8317143e04acf96d62cda550c127267d2a3e3b98a8782a6180251ccef900a602f4058854301aa3b424f9d0a30ee63f3c14b890b02a60a5c4f5c90b0c01278638a8bec9377331c5a145c38e9e058c0ad85c2936f043417643dd8ed610ac15d83dc934f58842e5847b0d15170e3c989710d1600cc3a385c32abd237611688dc92e3127c2418b71017a51a24acc8090361251e6a487131881245611281ce91bb08945c64851ac0e3b8a3b7ca87122a13b457a476d845a195a38fc2e5233d1bae2e489f28d0f1db4300466b9a660bc2332c665032e2ab232ac28f04b916665ce8bb91dc5143e5ff84c3182d125659784951665140e621922287430e841fa82ec89a31e4c2a585490b76043464b424b84963ada202cf270a910fd696c8ac10a950e86848837b0226152a035c35319760e8403543f3851e2f4a1dad66506610d4e17b835305e50ebe0928ae486b3038c0688358875b2d0c3888b6c86031d0c18086a88743034c161439582160ce21c6c0e301a20dea1b8ceb316490d661bd963a864f16143d74071864e01c4092432795ca2e546208c6318da1c1c634430d86e22ed2183c1e50a910ace6e187111c15096e2a58c5683d330946ee8df71aa62dec3838e02824b1c4c5b640718e26306c6fe8d491bae1c1c6f9406ba9fa021402683b480130fcc03589bb060e007c00484050cd602141bc83ae80d701c4004874f1376491c14b88dd0e7e1d0c1c5806b009a383425186a880e3428c0048405051e0dcc7914009880a1d3c03880090c561eac3ca400984b604943b8807107e657443a780092b9a18143d489bf05660b741fa81e9087d09f607b850c84b701c458f89bb04b601c41f98405060e0a3c1b980311d9a09f212dd0a31e5201c41f990a304b6181213ecaeb0c0901c6092863b00e102062f0841c80e309f479483f304fa01c485184051dde0a3c54989a7010109f613e830306190c3e048809712b10c3613e84051f12428a13ec60504fa01c4092859f07e610143a789bb064e179c70a815b061a0c3c5a683a528450c3e1f9840512e2242c1c58703128e0dc44f5430d89a20e3213ec07107e610144dd832704fa0c3414b82850e06251c1bc921116ad0c3620283f313760c9c092859f12e2242c3a1838b0b323bb43818487128e338420e427d80e20fcc4dd8405064e38540ad8163024a167c3a7839513c232741c686871dda0e2c1d284870a1e26dc1d0830f061a09f420182d1083909f67768acf08621e9438f827d0a050c363b689bb080a1baa038c3f3024a101403895cd07121dc418685f5137e2a3c998430d80e20eb41c481250ee21d3ca11835900125734142830d216e056c30243ad80e210147c4830d0e0601c400484051f12161451c8eec861b10147c495cd024a1dbc1d08aa080e301c42f0812480e30fcc03881250bea1614794860a80e3181418689bb0caa10141f98071050a0a544288475052e0b742c28b7880e30eb432a830d06e226ec1f9840512e227ac3a180710d521c0a32ac6550c0928e65f3841c8cab0fcc1868371075a19544f582970b0a2e824f5c97105e6) (ReplayFast.packedGroup 6 0x2bdc5b741498bfa0f5430188d50b962cfc0d5824929863bb427f89f30b0a57dc4ed888d147e2f5c1be867702924cfc5364149958e052456249f38ed623543a4899907f92576132816517e636621fecaf713e50f5615f82bb0356180c85187a11dda530caa282d705a20b2c1fe85850f5e57dc437933f07aa40fc124840f06720d4c5e243fd857e180c2fe87a10eca1d2415d82b716ee2bdc1fe85c112b90ff615f86030bfa551416582d70f421d943a482bb056e0ff42df895c87fb18b41fe49f3913a34e21fec9f307f92dbe44e803295ab316c2ba8c6c87ab161448983b713b629b45678f492336451c84d811904060f524aecd4b0d1658ca44ec39124cd1d16624927b18d50bbea6882ee8e471dac21283fe83570fb40d5881d0e46180a117c22f0e7b129435546659d9608ba1fec05f11910fce5ea894287bf1cf43a243d98f165472159c6b305650ee61db91af231241348d390dc83570fb43b587230d6e10941f38eed07fe195426d81ab05a20b3c7b489d083570fb43b58f63084a0ffc0a282bb0caa0f9c26d83b90f261e444cc8eed16de1c8c218845b243e084c5e18bc52c4e25743d789d12c0a0f640d583df113a237c01a805b07fa199456a839f07e519961db8aad12da3494332936b12950fce5da83f3170d2ed63888c72960b00b400d82a287b30f645824bafa096411426f9046974302140618c1887fb410c81b900907fa42ca162c2c506692e7637d8786943f287c8618a1f1f424042223c407088e0e1e1c38da8970b08344224b79993e0cca583c771160d2dde3a487a123f528c61c88a3096e31e9c3e2430d861a2dbe20483b896d71bf434083d12a952d3618c917e819338240644b4b8d36032259ec7650df6397c8a786810e920afc9a18da508ea3e0a599c7650bea266446a82a32baa4192595cc430a8d2c7e93281d4822b029c08a4b19880e0ee2202c4050b092c2e1328c2c961306a46674b0787225562582ca4724c2063257bc26518192bd61f3864a95d70dcc12e4adba80645c246ac7650e921d163a087451b2d1a6646a869895a348ac5ec85489527380c5688dac94eb09ac1da472387721e441ddc7ab0c7610941f3863f0e460eec0744a5b80b20a8a518c5ab228127ce05688c893d7006401584b32abd18d6314955d0c6a03a24d3c09523e12666016838f056e47f2205c40b066125c602884b292c72224054494585060a446bf8c9e925b3d2c1f48fe4911301ac3e1c0c50ef623d4496870b10c61d5c3e086310f861d3463c80af0812337444481fb0346114452f82f928f6353a444c13b111124b63e0875718f21dec47a8a2502761c2c444c0af19ba2e1483548598e062f3a403c80701091f0e3b987c30c09201e08690388f871d5c3e0863118f202bc12084092a1a2a4a3e0c68d08e1000e9ec95f700051d5e054806b0e161f043ab87c30c5a1d3491d47c399ba1a344fd8f5b1bb51d5e3e187131f8a1d7461e87572ad22b923e1c71318611f06346806b19ae1c4435982711e6e34023ddc05927a605923aec381189d1d4e9ec95d48e5704fc20846e9857e1a2a36dc14b073a1a5c79d46b386ca11c233fc37318ad125659e8b4b091e2cca248c49109290eee212876b0caa0fb415d83bb1a8519561f682bf120e4fa4b59461f810a030c0268aec88a70074229426f8d1209ba30bc74d229517fe6068d3c8b8701ac36d44378f4a10da2dac06b278116b62188eb288a700a422945a78386324a2bfc5cb00be34fa2a6c1fd0252530228bc36308c10fdea33848287471024a91436599ce08be3b983a307ba0fdc28b85851f9e15fc2078f6f045e12ac2518bf30ed618bc0e183b7018a1d2c2e485bf0e8e1a1434d8c89066e045c8d280a30f821f941268187138616641b295111a662b3c2a691571ebe42c4895905f232a011438d80f5100e1ba22bfc7730c0a145e1fb862b0f463ef47e743f798ee1d4c0358dbd0a2e1c341fb451790e63f4cab58b42899f165cacb40c98e820324b1244418956128c41740b5848218ac20480b487bb39141ee426f871e09ba1eec3a307ba10247e7833106720fb43f2840b969e0bb21ffd3e92d660f6a1eec3a31f9e101c1988339169e0a9c1f682ec861b109435b830d21790abe120862b055e338a1ddc3ed0e761d0c21283dd1a950ee6212876b0da50e8e1d18fd71a410e8e1d1874b1f9e02a41dc862f24750ee6205875700d603143bb88f5115236f41dc806b1b7a25141ff848907761aa2205cfcf074602a43a5862524750ffe4a2867b1a110fd60a58f7f1d8a1dd21d5cc632b522e521d3c48923b50e8e3b983a70c0a0e9c0548fcf080e01ac062874b0746097c460877511ea213c45483ab24ee0e6475e8d04875716d466143a781523f3c549806b018a0fd41d383ab0ef50fde6108d4f2ad62dda1d5c8e30e9648ec3108cb90f4a23ec44988f510c60be41b9806f080e1ce4188868516de45bc8a5810309120eac230841307fd0e9e5d58cb719a632c457f877b0aea089c1d343f58e961aca1f9cadb028230aa1f4d33527fd0ec66da871518d10eae6978d451a7635348ee8d2c87471eac30f428f851e31021d0d36d05550e2e2d892aa86b300a4015868a86a71dac071842d1a950c0e2168a308563034489342ab84c250b214ec46f29e63bfa14bc5172309054e3ae8152852b04140f9428f8e2a)))) (q (q (ReplayFast.packedGroup 6 0x15642ab91650e32459a066c7bf22ca1564089915d068604347958063020e3f0c01b8089022243d407580d1019a17ac4bc9317268a105c4078b31206117ae08890f5074b080410190cf0f6a421a066c11121ea033410183678bca421a066c7bf22ca1564089915d068604347958063020e3f0c01b8089022243d407580d1019a39e44bc87e1119e4c5c3ea8843268a105c4078b3706ce40c42ef85eb030e44bc2e48261192a0e94a7d4b55896221b428f890f20612cde87a8f2b101e066c9619030965f1e843af93f70f3d21de72787948d0f1d2c8fc42f9a59a11720fdc1fb05f23b92309c3810ef613f474f8b3711fd16b61498364896f0f447c18bd087ab1d8434343518c262cbc5ef8141195106d63a5806f05260d44a898a450d561cec25484b70b5a21dc0da87c507aa0b0c069836d1e1106d639e81b490ef0a4c1a885ad027e1cf42fe45ad8e960a4c1a886ab2a261e542a0833685430a847c343718b5a0dc225bc40706e612da1a8c3510d361a0c43b86290c6e1974b2c48778e0221dc09f860290ef1c042bb86048ce31c04302429d80d2023c14e45d79796194443b4511821a163225bc7950a820ce21a8c293292a1c043a5860523e606d609f860081831d2c8fd80c1081e35f404993c5052612dc1a885d7036a19c42888d328ce32efca1545d7a78a103c0608d7d144a04a442f80d101ca3b24a15866d16a90306060874b081e19c48fc40c19db618c44a8903f16de2ddc060851d0bae1812060c0af0c6200c4017801f094203048b9840496df50ac0888b558b1a50aa59bc27110f2334258fc14105fa089c58f4b3387da52c2590c5310b0a17e42564b1181ea4b1256ccaf912c62c0256ac6a10959146e30d851a958f157c2d74ac58e821d0c09c4a498b9253ea4f9c5bf0965231600e96128d5f1dcc010888907f512e604693fc85b7231416d84e909ca3c6a16dd12309e23c5a167c4b90d5e0ba416782db0d6245248b592f123911abe7a686af0d763d2c1688f2a8f87348c3e18d1a92bb071c7f2494b8e06001482643dd88121d2c3d291f8827b04f44ae80c51b5904f64ae8dad00d632c469683811d6a257403583dd1ab232c4776894b17ca36b45248365176204f46c88ec70ef604ec6bc88fe88730c7421c43dd9dda1d2c4ae806b1962252c5f28dad0f4a10248fc83dd04e227cc4a58be5149233ba4a5c94b12ba36b456286b31b1a1c4438a8da105263152562d5ff1b42070c4ae8dad018a2b1402a813b09fa34b2562c95d1b5a03141fa8d9093e74c2c67d49db8ec22e724e5c6810df61d8456c495d92ba34b24ccce5f0f7e26524c2c1471082237e42788a911bd25764ae8d9b00d632c41c0875f0f423bb43e2870119f62a0459b8d59131610546ca92a30bea051c6c8495d8bee36544ae85f91b2125760358cb124de2cda4a5c06b19611b6e454884f0db523e60a082272ae1237e1cc8731204d229e3d087c4860318f431f88a701d10a7e00c830085170a7c145803291ab2bbc03d48c597c63c7244fcaef00f1040e0818f4e86cf03ec18d939b044a0d9a44ec1fd03f204a4af445ad97ae16b41138d768543272c11382a11af501c602e807091332aa4b12447388e613842778f16911b48ac80e937f0a85175e057889f0b42175cb308dcc8c33186426a480381a6034421747e38d9654123ecc54f0a42240a3c9c4df0fc5192e2d882608c2b2c845aa44878c2a20b2239d11b09d23c5220cc1fd170a07ea1fec01b178d0fce81f8eb687c3034c9fd435586aa20b21eac7a10ebe18fc5114327a0463c6c0cb90768563136c26c80d526c10a5638180052231057e58584d88293018c0348f4681730cfc1f940038006180c022c7a10bc5000e77683d50006011430181c30ed6266477683d5076e23543d094c32a8a0ac42fe886f085a057c0ac8b3100665664243856501721f9456082e905c60524325860716d20ccc14a81dd15aa2c44692896d2702252c41982070242585214ac3b722d2466c8da8fe3230e010c4c241498066144c32540b99dda1ebc2c2840316ee296c17640458ed6180c4ae94c300b2013402d82ed0f5e3da464240038ed6266477683d503560edc30185fd0e922354a619545056210b42158003038618bcb1280b90fca0ba417195e71742014490181f303fa035498994d72cfa56641f08da529a602fc62186070e4a01145678ad516223494462896d270211cc41981951132444c47c9114808b0edc8b4919b2096451c7f19187008a261205cc3d50c0623542fe80032c4a18bc158842b085a530c3d087490ed6266477681ab017257dc0c68149052a078c3ca42958b0a25043178295284a2cca14ac585076e0bb4422841914da103cb3e8acf06f63d248a3918701d6504a0a4c62f2212103c59982ed06f6200c14a40b991aa1d243b58999073e227405f400387aa180c158842d11aa1d242fe876b1332000c05c8aed0c420ff402895f711be223205cc6032a8a000c17182e90fca0f5446a876b133202e40a487930672315a158c76b07fd05262fe82b1174102e630188d50e9217f43b583fc80070f540d582490c06530c46a87490bfa1dac4cc8eed0292172c05c864507fa57dc7bc81b9031a29b43ec800309fd052631685c5064d02e630187a107aa23543a485fd0ed626642e5814900ae276cb3180b9065e0bb24edc0570ed6) (q (ReplayFast.packedGroup 6 0x1f243fa887f1636125c8b284670022157426a85cd0bd2239484340b78c5a172475b855b060e48da030c0cd2421012603581ab0321004e0099169022243d406692128027004c140811121ea03340248669048d004e0668281022243d4024801304890126088821321e9004e144864d050201248b28551002615bc08890f5019a39e411d83491e56250407c8061255a02dc7fb90310a3e006c02b81970af2458c84388a308d2063497985cd098d018673c80cd022243d41408289047601821a4c06125b10a26140811121ea03341098246850301248b28551002615bc08890f5019a07940ec81ed2062433c1448f2b1282065c01c9087041e0a0412682f5022243d4066820f049a08248b084250e110bd6795808b1cf210fc228916122ba0d041a442818026044487a81eb03da0a02144c7e50025012600987e50026044487a80cd009240c40f2939e80933cac0249163022243d40cb9087041e17a42928909005e39e40c883df09da136441f8eec8093004c08890f5019a39e40249031032e421c10785e90a4a06441ef937f0d8e45ac085c4f10279012623a84dd03ca4ab42a0806101ca51942e48559163a17740b4922f1625004e08890f50426004c8b180490216421c08890f5019a39e40618f2b032e40c41448245286a2112144c0cd022243d400991630092042c144908701863cac0cb90312a02172417a81770e7d0bd6024811121ea116408590871cf2033400991630512030c795819720625404a5b82468513421c0668e792b3201ac3b58da5018629242ab8f2a850339e49dd410b8092004c8b1811121ea39e42f2810b050219843014281841e0634017801b03221df456d8da512ae1a6c144410b8026458c02485e508f63cac1b4856f1282044487a8fc3041e06340138281019a45ac085916705ea1ac43728da688f704449d390f48217148c085436980264f848b142f586ae159c9ca41559e5600dc02d85cd0ade11e423d847708ea32bc8b391651282550492240498026458c08890f5274e0122027c0f319820272024c01322c60bd417686a100ba3cac027806b1f86044487a80cd1cf221bc8188197210e083c02491650aa2042c28f8523093212c2085c0372d561f243ea80f3013a26a40e1864d048d012623a85250bd227cc024404f8ade044487a80cd1cf24dcc0618f2b12820bb423a91210b7e17248188197210e14942f4804880273f0c07980cd0a56004c26f84ed09d64594795916b05c60214174912f003e457418d894d02aa1f6c8b6884906860da2009cfc30a56010c244856f0026013c0858571012e459c2a2846b092e01ac2d98027003227240b58147206115c6795852b01e6044487a828129be0c7a085c0131e563f0c4418570809f004c795915d1f86042c29587d7114622e44a68f7106260c5c897916d15ba456a024c6c709b1004e7e188430032007c027804d225e40c43ee916b0d2a14ac021811121ea03349b9828111d220ac440804900261272474c52b01e6044487a87d7114624cc2bc81c3039219340f890ce8fbb14ac02180f305d245744a687d70fba4bcc44088a51ee245b40aa91650aa22c6c7b385790b66173432685fc9087033404242818aa631ec8b640138026051c1404111819a04447958843210e0654abe90308fbf14ac3ef4729819a030c8b194d70b9a23a417182e922ca1f94897915d1f860c6c394484382223cac407c0cd2bca4cfa39fc06b02d11c6628f86b2822301cc11081108bd748ac8b345718fa23cf22acc7430e7e17245a04557832e40c2292c1310bd2242224cc47722cd064e102820322c2064c84343c98bc245920abd0f50bc2055c8b24377abfe1262118d0cf206a459a0abc5cd0bca0ddc8434111a1ea0f2479540cd819a04f2085d3171e79033606691690222042c8b584eb0f7e458a085c111021617843f1410ba2da03348b48553022203ac06a80d10f7e58c42f0916322ce1354276808f0a4200bc00f8f2b2432042c080937b21ea45747e1908702ae0d0c032820325f50446066916901d625048b2810b02020424034855109be13948ae8fc321ea458c8b5808902221f54118916d06860e943f042318216457403480cd22d2154408490f502023f0c04481110aae1f4a088c05102ae147c291916708ee044425785c92061055e4a682e3225d04465aa809b0d4244ba066c107021a3f0c795815727fe03348b6810d022243d40898525046217843f182f48a4b08142924231a2ca1f3441187c70fea055c066916d021a3cac031811121ea041c7e1811322ba03ac2ac855522ce08c42e685e5210e2c9c0c090cf022e15c43ce81c327124582118c65d0f3a07748b090cf086608c22acc7c70112155e50a85258f3a45820abc10d1e56044487a80d1101e066c81885e5166103360868f2b020e3f0c01b811121ea03ac06685251402055c03d83c9901e066c2f283c92061055e29291650ab2044c8ae8343021a3cac03181071f86022408890f501d61f1c0ab88cf0402433a292c0cd22c6044c8ae8343021a3cac03181071f8600dc08890f50bc217ac91591670aae1494aab90cf02ae4ffa2f5c10d0222035406893c9101d055e3e487d50f8e03348b1811322ba0d0c0868f2b00c6041c7e180370112044487a80eb0bd6285446791610406421c09787190a4a459c30d81568e3302740e1950e8bd7) (ReplayFast.packedGroup 6 0x17340079163000e40c40099165140223543e388850fea4fb406394ad06cd077e2f081ad819a001c8188421219e07240aed2130021055e9159164801f001c818800f1f86055c0ae80110396072487a8421219d04460978908801f015c066853701661cb423b84af284a003c8b4855b0cda161a007c0cd0a6e1cb402b80b308ee12bc224868d0b66001c81882891e5600e40e181112456459418980970026139c07c807b0f924aec4148151022e003c145827f225d06063378eb682db4e1403d416781da4c8a008d16901e6001c818803f002605b4795801122ce5374a76401182da3cac0089169000e40c401f801302ae48ac4a0816682db0a24008416b8aea04f2027c065000e40c401f8013019a0274aab81ad067616bc8b04011a2d2458c49987d310f6004426f84eb22ca45ac2f087e3245645b48b387051ed900468b491630026001c818803f002216cc02791650bc201842fe401192661f5c3f780f3007e1f7c0088150809f154429584df009d059e296816a822314dc02b8477002652ecb01811082af58c40ab916902bb14c4077415782ae0a24795415781e6055c8b28007206200fc23b85cd002601ec3e888a506ce004c4bf92310aa22c9c86793830a35055e2b780cd018625020aac007206215bc009908704060554a25851f121e0ca43e9864d10f63b9c77f93ab22c9055600390312b121fdc3ea8527121d048606693ce81df156c06685888197243c7e14061819a0184061916900c211d4915916701963cac07c8007206200e43268013243a4e6445140cb8a3e148c25780571f8502de0039031002608741098219210e43d486781c50e39018633091630c9a45a400990f500c23cac01b85ea80c348ac030880f210d01868b1916922ce14842a780fd0c9a001c818801304060ca47e189dd03861c741118824806f58e49aa87d8800f00dc0038e7900c2032c05b916300b6172423a816d271e55d4095862915a256d43408da2816f001c05b80ee8197001c06580ef8cba45a2065c007019a00dc269862900c215bc06585f30b9224c2065c007019a00dc26986292142197c065816880c30334003957d1e5619348b280ef22d225042a880f900c2458c2e481210a3e15e40ab88a2824301848b180f9006e001c3268013019a518caba8fc308ee3d848b387d10a465a92077c65d000d018601b80070c9a004c030963926aa240a01bc0070c9a004c06681c3006e3f0c0f281df21ea433c10080ef22c604848b480fd0466208498b96390501048601b8fc303de0552077c0371f8607bc00380ef006e3f0c0f290f503be433c10081c3000e1934009916901fa08cc410931702420a24795894126950486066812101863caa090c0371f86079487a81df219e0804003864d0026070c8b480fd0466208498b934b006e3f0c0f290f503be433c10080070c9a004c0e1916901fa08cc41184f122d617248908368806f001c0e1864d0462458c1778f2b024243d401b90cf012604a40c0916902ce250423a886d02ba29220c0c037219e07840aac00701df39e432d4037824243d41778f2b006e03b411891630132001c31581c30c9a004c0d180ef03f2207c20687d5013a147c41b412185de3cac01b823122c6016c0e180070026075c11c8241219e048484393a52b1619bc8b48155030205ac28f94ba830317a44a041218cde04841038f2b01da018c044801322d20c1c3fa82f3030215442a785cd0bd64592183d1691e5600dc07680130fa61f1ca76809d1ec2459c28f894108ee52ec91542f3840e004c3fa8809119e4b44a72833b083e0edc217916085df08c48b18289819a030a118c28901e603b411891688513001c0668aa1210e55f402184890386193400980cd1e5624748b4866f21ea1c74410881f262e1f547b0809d1402147ca81423195823caa0b5cf6101da501a0b3c0fd002600dc7b087c90f9a1f54411809d29da03bc28f823080db0334036834122da2f048b041579e56004c9d74061819a147c29584d31f85001e003916300c245a405bc2890279001e05b85fd019a030c00380130b0a04465679168800f1734177816b22ca02dc0098f2b000e45a429e85311f86459c08884e922d6181402d878113ce53ea003c157002605ac8b285cd12fe48c407c84e70aa20bbc02d80b7000e059c44781e50fa23d847e140078a3e0bbc0b5916500b602dc00980cd0896131c8b38467000e52946218b1d00f63f0c34287c9060e1f54867809d164e070c90b908685df0bcc05b83fd0c0a033473c87632afa0bba179c0b70bf90bbe9fc869b0d3e0bca0b5c05b016e39e49c7816b02da04ac2de86811b464fe43b085fa82db01ac0b6416b816e016c23a84af0c62254405b805b271e11d425780c10026033473c816b2afa3cac1ef91210d3e45ac9fc92350aba158c2b5916905de13c44fc8b3487bf0334abe80b700b64e3c1ef869b05e50f7e02d938f08ea39e49fc86a50d9e179c26c416b816e016c9c7847502ba05aa1b4c7cd01ea004c9a4912e860f04a40eb89d5001213ca122cb6d0dde2dea05bc0b722d2091405b91690b92458c14485b300260334abe8f2b007a58e43e4887f2bfe1272144c0cd09da0a06abe8f2a848b17242949162816f02dc2c24111a70a3d8205bc51f016e43d42d980cd1582172479591630222481c500411181ea00f4009807b0f8e))) (q (ReplayFast.packedGroup 6 0x112c44787d1006e3cac01c84ca806f00dc0e1801101d9011e01b800f21ea070c0088fc303d607b40ec89410f7a486201bc04b008e459400790f5001a459c0039031002601848b4803724363cac4a0803901f205b201bc06122d2012c00790f5008e083c8b2800d22ce001c81880cd1cf2193401b806d1f86004407985230ce6072427290cf0e5245aa036c2a7069215044ee403780c245a4006916722ca15547958941006d018600790f50cde003c87a8047041e03341234037801e43d40069167000e40c4009803901f200dc03d91630fa222942bc851f0a462ea47e1404b8b9a003c87a8047041e0644330800f21ea0334391824c808f003c87a80cd008e4e7c0e187e5001e43d4066815d1f85011e8439165001a459c003903100263cac01c8047009601b4225404b809e2502023c0471e56012c00790f50b9a01849d4894080c3001c8188039001a459c8b28555002601848b480f929be01ea030d165001e43d400691670026488403086070a7a3bfc7e1889b262e3d82023c00720623cac01c804b210e00348b391650aaa003c87a801322c6280402385cd016e45a491086071dfe226c98b807e816f00348b380132c7203e43e888a52bad011e02393ed00db222c44792310fa202eca56404ba10e012c8b4851f00c3003ca0c90f48097147c0069167001e43d429185211f86458c02b8ba90552070c0f690cf009603e49d38f2a8097081c2b78007206200348b391650aaa01a400790f5011e004c10993a71e56250401c807b05ea0bcc3e3400f801e012c02780b701da2502027c0cd1e41012e00390310026033402780611e5600e407a807b0f921f54025855f0cba161c28f853d0195012e009800720620184795803901ea01ec3e888a50f8e20243fa9317009e00348b3800f22ca1554034808f22d202dc7e180570096421c08c820302fe233c0368219043e433c8b0841f2745012e02780b71f86015c0489169009636540079165001a459c2aa846f0026001c81880611e5600e407a807b0f8e221426487590fa2229498b8069011e033473c821d00da08040c98205219e458409794c717820f5c8b6936d0d6a00cc12887ad023a047c399859a80db024400691670aaa01a404780cd119e0cec03680e922ba15b48b684b922b607c42bd40b7800e40c40e5801080c30334061804f801a459c007916508de15548b180b70992031c077804f01ea03ec8ae8f69059d013e077855f001a459c00791650aaa11bc0259163018e018440f87f7000e40c4034808f002603341d287e1067603f4843811902fe013c04880e9158e08648b090cf08364c52027c0cd009603bc2af8013000e40c48b18047001a459c00791650aaa11bc06380610f9201ec7958069011e0e943f0833b01fa421c2c3851f1f8615240e581550c6225dc02740fd843a3f02077c00d22ce003c8b2846f22c6031c03088a122d203f4aeb40c7a2c600348b3800f22ca155400390310026193432e916901fa148401b85791e5622843ea890f01d902de0069167001e45942378555110e4bcc45180610c9a19748b480fd0a4215e2030c87f000e40c4023800d22ce033403091690abe161c28f837680c321fc29083768097003c8b2800d22ce001c81885cd0bca112c05b9086801f0334003800f0bc21efc2b484d508fe012cb6e80608097531435c85e10c05003e2b493ce801b00347e180c721ea001c81881cb0022156c090400d809614cc8b4800f22c6004c00681ad0f8e58e43f28f2a801b055c06390f5009614cc8b4851f001e458c00690cf0116080407781110aca025c066833b01d2087c8b083470682457419187e70615044606390f5001a433c100808b0aca012c29991690a3e003c8b18097019a2434077833b01d2087c8b0834f068e47dc8b640ef89be154403480fd26c900362b2804b0a6645a4007916309be154406390f501fa14e404b8013019a39e410c80e9067603bc0f187950cbe07742e685e5210e080c00640ef8c362cfa025c56501de45a406390f5001e458c0039031009617342f085e522ca421c2a884df27da02de91995888097055c0638007016e3cac153804b022219641a6861b22bd044605b8f2b00960a9c063800703ba0d343128518816f03bc8b48551001e458c23480690222031c87a80fd000e40c402384fb002658e4a2887c7110a20247b38759016e19340ee90cf0116046c10081c5029e06bc9d187ad23be165c1c0867d11d902de00980ef22d2003c8b196390f9a208c2a88069018e43d407e8097000e40c406680b701d20cec0c090cf0c3614620c0c08b040207145884111801e458c26f8156818f03340638fc30222156c299848a822345a40ef81570026003c8b181811e5658e43e888a5262e03e403181df018e3f0c06681e1210e2424088820f0322006c867808b044608248b0842b0469088e2a8800f22c6025c06692f5067603a42b3916d09720d0c8ad879322ba07c628f951083c315440ef8013001e458c0c08f2b2c724c5c07c8063019a19840ee8235219e0cec045820725e9077e0079163002606b43e3963903023caa0d6c5cd001e458c4428f670791060606380ed8fca3f0a063c00f22c6001c81881ad0b9a031c0ef916501da45a400880f30a563d9c2a884df0386072497990cf1146202c0f840ed8ab60602063c1ad01323cac07685e11e56) (q (ReplayFast.packedGroup 6 0x704b128eed127a0554051801f07c256341da41c180a601c43b8874d147624f2051c03100a601c43b8813f0b3e1d3449e8a3b2c4a028ca118154814701c449e803100a61dc409f859f0e9a589420e834f003e0552018c05300e21dc42cf874d127a00c405192ab0dd1028e2f2877100e20f9409f874d0b8e4f32018c5e5027e1d342e3879500621dc4038879707c900c6018806b014609920c4c0f50a19028e09f82bb2a5e0cdc0518a3482df24f45548348819309ac4c740c78c5a1e6a029c071027e24f4341816f052654bc0e08187105e110435580c700a60b9c46840c780e224f4149813f2a5e07040c384410d0620bc2f980c903121a142cf80c70bea278c33285cb0bd21e2c19b813d0fca02841238b33140616143b741c180e2167c0638293038219944f185f52ac5070603885f3027e0a4c0b785f50ee2167c3a685c726ba520c35582d505ce0f94718842b2b1905be038893d0d0a04fc2cf829302de12ac0e085cb00a60cda0e0c5f50f1618b40ee956282df01c42cf80c7127a1a0c09f82932a5e20bc2f98187160e0d3c2fa816f05a21aac117873d0b922a4c2c281ff16f505be149840a82ab1a2c155801d14e901c63a1807114ba055207cc1c701f1059617883c505ed05560aa8389071e0e4403884710c5a557c1088ab10066059423e93de82ab11c4038815507220e3c1c487430c5a557c1088ab10066059493f8d930a260702038c071071e0e440b780910066127c220847082df17cc03885c90b8a05bc606895117e505be1c7839102aa04fc2e485c503fa17d4afe8337052616140b78a93143e21ca0b7c38906fa0d42038c38f027e01c20aac38f02aa05bc108c13f0b3e02b41cf8059066d05be0aa874314ee11c20aac13f0e9a05540b7821102aa50941244211827e05542bb83ed284a2c0c39c844728ed05562f9813f02aa2fcca9a845906d105563c58389027e1d340aa845104222bdc5818739070d08463c5874d02aa10fc22885f508620d9c09f81c3042230348bd85e507b62d3c71883350552241c1658005077108461b3874d0f160554228843f027e079419a8b4f0bca0f6a0aac367027e09240aa830903ca0934071818904221ce416283da86131e2c124813f181a4f8c10982a9049b093442280d3061105563c5838f04921dc409f859f0e9a05521b3c78b07220e3c3b8813f0b3e1d3422b836900660d9c1248155866e1a4426e815527c50da67b7850a86cf115c3c58771027e167c3a6824906ce0da460693e305b2084c154833515fa09321b4c5c90f1650eca908743249649fa1b3c38f05be0e44621847d27520a4c1708b5686ab1a5c84b435180421acc3bd8271264e335a0e0c39103810d3e3f28395010902fe2cf85cb0be604fc05789a3144a02fc8d292ed108a2f6c2a3434d869228c410c864103790d262e4873e868f29f45ba90de867746648d6843322250ca632194c086131ce419a4095924a024404a80930612264c4d04307884a0fb4b3342ff951a558c0608cb485eb08dc03342f388c600441ec42ef8426589a167cb6906690a9e91591ff0a890a2e0699340851312cc02b833885032c2c26a425992461af2128c6f102790916203878d284a4cea0a9caf71471048e85781230c12054a121c24516e508ee1ab83548473084caf34235846a2adc56b822b15bd08d646e82ff170508ce02e85b483b3115c124415582aa0764694423180d60fea111c3f100d608762fa8002835f1a040d7420d8c563ef2104c17b20e904be239812e82ab08340aa420588f227ca100c02d08a507ee0278cde83e30b7c38f41ed8282427a0f5c0210ef50786992923f03bf09c409d8a910cc9077614981b506c907261f78b18838b10947f441af8ec21bec58686a6835b0fc459e4193904e065c82f84ed20ad06063c2904a82ff1d347c5415d983e1bc460d41578042004c0ab815d1c1d05b65738c33028e31920aec1470489055e0108ddc82ab07642ec414f84b22e6a097d125223e138c78e4123a15a46a2090d49506c9047eafa9084823b1aac35186831f0504461a885cf09862bca07ecf1701f7065477b40f99846302c2808bee81df254c82640eda1ba257488c40cd8d061aa2065c6b10a09031e3a5884a8177090c11d82851e7102de0358c8e80ff2c04227406d8fca2272027c0c519ba32640308cc300da33342ca918b009e2eac0d4807f0eee23d4430860c80ff32640368ccd00c2330c4608cd30e0e2bfa03dc0c10b5901b64d5807b00da0d9203dc0c519ba188c4d5874b009e2eac7d2863719a648ec1e08ca680db0a4c61740619b7a013c0368cdd0c5a1d347d28f8f00c101b60628bab19a6163c57f4061994e018466985f3199223045d5877911ea218431b8ccd0b2e18340d48c9880c32eac65883c10dea1bcc3768cd913b2336a027ccdd135603047d2404b80ba12c2023c631081e02bc0fd8b5e806f00c400f82a280274e2c66f40118422589a007c5c900d619c4333400d81ae08645628032800f001c0279168800f00348b3800f22c611ac0038f2b002603e427685212bfe48e2007c7bf006d001e023800f21ea00340039031002603349d392190fca006c7e18cf70a8a01ac0088af1038607240a590cf1676083455e81231741011e01b800f21ea19bc9d54037801e43d40669213009645940069167000e40c40099169008e) (ReplayFast.packedGroup 6 0x40e07c881724c622ac081814b1361040e57f897d13a503e6045808928fe074c0a18afe810f03e40438ab300d6040c0ac89e5011e022c30788bf118622dc43487f3255e2a8c0b78a130bea28320b7c5972526282a0acd48d02b22bfc0a18969081205bc4e381878c622c8a0b7c08f0116367424789c482b3023c0459471118621a445f88ab23221fcc497410393ae25240818a6b0bea29640a38a17026321943f941039292275c3d4808b0206296450b87f310ce20640f695bb1305040e9378a1681f3021c54a8a7f01f229bc2cb808b011e01ac3088cd3118621a43f98d4481f300242fa8cd31ba2253c046c1472919021e045808900d603e404389e914421fcc4338819011a265ca3f81d314ce04ec57681030e9a188491d89b882071c4c54f8715094a2952046c08d153e1c2c555408d88121e94438408780d62794035810306262e94098815902de021c0b4806b011a27b42d3864307de1c8c0a29036810f01ac04385f5035627b20b7c103174a04c40ac808701161fcc43388190e2607b44aa892911c20fbc186415982621d7c0448b1f0e2646844aa41318ebe1c4c8d0898882071d243d283a31322022c08186211dde247c4cf8f3503d9040e04580890262074c08188168263052c53141039156498c043927707321cc42dc89f70392269207cc06b010e022c0448a9519a62e944c380f9135a07244fe8783129d03e60358cd30ebe03e40358cd30116023454e8d4481f309e48d08a88819728bc31b8a3281931d3430240c78032460a05fc62d1ddd028e0578470814333dc52540818c660c9a038c4190671014e2fa800d027e014c05487a50aee1acc149800d00a602a409f8e1080a70bfc2cf876900e21e94029874d051a04fc3d28577010202841b98da88103167c1b983332a8e419a029c071001a014c1b9813f0f4a15dc3b4806b0b3e1d3414681f111c604f463083b5066a2674170808080a704fc03887a50aee17cc3b4859f0e9a0a343218b3f22be028c549858508ca598c86d91c100a603e47f140a3827e192496f838680e301c43218b3e80e317cc5018249001a08c43218071014617cc0638052814701c42f98a0304920034118859f073e014a038c76900d61d3403887432c1a01ac2f9800d046201c43218a03049242ec80d80a30fca02fc0658141140e0322065cb0919350326006910f100602cc4f18a8c817f08c45698bbd17ba2f2453684150262086c88740a386fa13fc5d68bbd17ba2f2420a8397221e09c453c898e80e3190c2f98a0304920034118806b00e2028c57b82950c5a17cc2528ef9014e48a4323858d24b1028e50182490462014a038c2bd1519014e2c28a93222d00360298071027e028c006893d06b2277a006c0a3001a014c03887710b3e1d341d080310c5e1dc40388053001a02fc17080c9027e01ac864894505be1d34241942327be032c018874d0c5e1dc4038800d017e0b84064813f00d643244a2848327be17cc2c240c98146003402980710ee2167c3a683a1017e00c4317800d00a601c43b8813f0e9a17cc7b7903f128a120ca1182df27be040a05fc0310146003402980710ee2167c3a6893d04c20aac1d08f3f090217ccb1293df019202fc982903f02074d44065c41d168d032602980a30bea1c0a05fc031001a014c2cf862f0e9a1dc4038826101460e8449e8f3f27be0aac24085f5027e173405f80c90042383c70586f11b1d02fe3f288eb0f6a07e2018c0a3001a014c2fa80710ee2167c3a68031127a098415583a11e7e12042f98249017e01ac36b8af715da040ca7e87e505c623ac16480d301aa04340dd8cf70e4a13fc0658be8820717343818249000a032688c8f4b237a470c0c491b6817f00c43a6859f0ee201c4029800d014617d41d085f3127a0aac24082611e7e0b7c12485cd05b20b840028a9922523c7488f912504fa4432018c0a30012003402980710ee2167c3a6893d07421b5c006813f0b3e172c558878b0061028e0068291057e01c405180c9004e02fc0b7874d0ee201c40c383e50b3e009ca66862d0c8610ac77c80a7146902fe038893d0e9a1dc4006859f04c2028c06482bf030e0f943168b07087602fc01382690c86085a05fc1870c5a01c40ac8345017d0326051862d00e22aec2f989508147014c238403196660fb41b9810305f10036018800d0bea2ac43599562801b04fc064800d06721f944e1400d827e54bc0e080a3064609bc0298057020a032403880310ee2167c3a6893d299a093c2588187015e07641a6800d0bc24de437241d98ee21b54aa641c18b3e1dc43a68679131d0326051813f0062014c2fa952f01920cc41598071127a1b243b8859f0e9a2ac41cf824f05ce2c1a064c13f2a5e028c038893d0d92167c3a68c4b00a617d401880c915760e7c15940c98ee2061c99683e48147014c2fa870300a63bb4051813f0b3e1d343b88031181a014c038893d0d1609ac5af839f069e17d42f980c909ae17a491b800502ab16647ce40c9814600c4558859f0e9a1dc4606805300e224f4345826b131e14f45af813f0aee0e7c1a785f3019207644e840c9814600c45588c0d027e167c1cf834f144a032403885f300a61dc43a6893d0aee1a2c135898f066214f44e884551531032602980710ee2167c3a682db127a3c1c064868a814704fc03880310be6014c3b8859f0e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c059403780520dcc01b93a900523d8c05d806b011654142b594a920da48243b485430f1e20f2045c029006e02ec3b980050142022c3d284070aee01ac06980e3048e2b640b4862910ed022e05d872501ca035401487a5080e15dc01b8773000a028404587a51a961234123408b880e3bb4035879908863a6c0458c3a806f02ec01484070f4a00dc85e408babea401c144403786ae145a014c06b005222243b9804f0f86306c5c98b6c805310940c58029012a00dc0469016806f025421283e7004202ec0508eed0f4a01ac01b8285003e06ac23e920901161512142c0a101760f9c04a802109ae06ae2128eed07da116c4e893a7187500de01086b3006e1d4c1f684d71875025635b8357084a1dac05d87a51a9500a60c586b7084a02840358029003200ac048809705461acc04a8f690a8a40a4259409587da02520c5c4250ed602ec3d2818b01b2352a0c5c63b019301ac0d540bba146032431e82850ece028419b87a5080e0c1431d863f0dc62a6c05d818b01d2119416386b3069a239a182ca9b080e032431e87a50176062c3ce8460831718fc1b740c9a14601ac3d280c91112101c83e8577060903260508337084a241c91e830681430d243b380a1084a1adc3668ef10bca1952050c06b11120284376877b009e23d442780b30ee6032478f8ad90c5a0d42059c88900d60c12050c88900d60d2419b83590d66028417182e105ba36e458281bf136a02ec22d842903161eec5368cb28143101c31e87a505c20a44a588437157e02cc969809712d602821acc7730c5218ec300874d06a348ec851434d850a18fc2c043498ee61c0a1a2c06b07ee1472182c6b304e20c1219bc7730c860cd631b860284531024033845f045228da182ccd71e6e0c1468c428f851e30ba193c06b06310be63b98b390eea23d4479884f064e122418c917503f629f419a827108020be219ac70f0756439a17ccd4f05f2379a193c77511ea22a4191c77322ea07ec191959d0e1e3082191c77322ea07ecace8b9486331dcc22281fa862340fc9ca430da0b23b74278905a861326544ed42f98eb2164a16dc3f10bf2000a117c22f16960482164c2d3035d0b165618c7081f702042cc82db09e2139407d8edc856b2dac15a42bd8e1e353a15ac2b503d623d442782bd06ca09c49928d2e857b0ad40f588f5109e0d941389325057a22a469b8d3b232604f215fc62908990af615a8681024201bc15f862d05790afe0f588f5109e09c4147d325051d0af615a81eb11ea213c340812104e20e7409d868122f61bf4aa542b580d62dac48042b3927626ba130c26108d90aa639b874b2cad021e0438cbe852b021c83d427d810e12fa0b9c08702e509be04387b884d7021ca8c4261810e1ec2127c0870f59093604387b28437021c958421794e63512108c603001a18120fcd1b70d8646f20f8c63d0bad07b60a58653073507663c287ae83a756342d8831083a30ad464241c1a3422d6a0ddc1bb0382344c5ae806b199a17dc2fc8ddf1592372a0e0c1bb1a2601ac5ae8ccd031237cc3d08ded038235c44c288411b96213c17e927718e2302409d8271284a3b2c1d841c183121afc6f941bb8312229c6f9418980d6333409e81891b96124c5ae925f070235020c4c68d150617e411185f51bbe2d7468985f900d633346f6883918121e84a1290e882df3d6c6e5416598d21c4c6f941598e1637d2055c36501561b840904131828e237a081c317063644d207cc0f906320c6c74240f99cce0c5c73440cb92da193c18c913a817b17b41d492c6807b00f4a2a40b185ee05941e6408fa64a2c5a023c13b008d02365818bc281173fdc05e80b128d2041423040878116021c3bd80c5010d022e50d806b11ea218c3f9804f010d02260a08a26810f2acc081808f019601ac04685f5010e260c4b4898123be230c43487f312dd021e559808d0bea03e403580cb010e05640448a7f145e51d4409930f02dd022604380f9156602342fa808b011204c45198a2d0b2e3ea41138934826303e4559808d0bea022c0478089031229bc2cb81308313022c0479475102649b430741598116023c04489d71382334c4e9822b0b2e22ea046c0f900d6032c08180870116023c044808d13ae27044b48cd30312165411588ba811b03e40658087011a056452c8dd1127e23e450641599e6229fc0ac8a2e811b032c081808d130503e655985f91566022c04780f9102649b498781bb28e218442cb85f714ad06ee03580cb13ae05be3f98a1681f301ac0658103011602240b780f91306275ca3f8a5882df040c043808b011225cc4e0947f145103e60358103011602240b781d101f2089449f416f80d625a4046c97b011a2462098c8bb044a253a065c0cb0c6e351409880cb010e2824a3a881510822c5a098c0cb020625ba065c103019604c403589690fe6218c31b898710822462098c16f00d618dc66981310c6e01ac6698141129d05be0b780ca831301ac4e6416f917a51d2065c6070206021c04580cb12e601ac4e087f310ce20640f689348207040c5594159930a25220a1c1471ba1040e08189b30e1e2a9a081cb7714a21c345534087810e2acc00485f90206273449f814312f605040988a0c820700242fb8749020605647c5896882b317dc004810302b2050c48c41598bee00240818147026225bc0a1c4091db1) (ReplayFast.packedGroup 6 0x147c71b8e6505f23a0a057c4e709da02bc4ff82e11d2a1d348908e96815f01f42768013055e08a43a5874905e21c0c05783230f7e39ba057c6ad09ce08a4b2787490e9a592441992cf0faa1f1c9a480af050a234a057c74b0e921d343a784ad0cce147c4a680af1c96065c30085e51ca902be3a6874f0e96199c256878f17fa2b4400085e9032e38ca03ec013055e08a43a587490e9a3a3c70f8e772c9e01f43e392cf027a13b427384f11d163a3474891210a6a1c0c7348e932be1021e3a6874f02d101f6114874b0e9a1d3c18f8e8b010e1b6479e807d1cd238ec01c8e471d1202f476f8169015e12d2043c229063e3a2c3c7874b0e9a139c2568e8d08ea2ff458e8ad11c8e227c2f481971ca1004e15781df0e961d240098087000a3ab20abc16903ca3982043c2d51d31004e10d823700260c4c0a2831305aa1d2c3a48087018a0972043c2291d2239d418a8e86802708dc16a821b04520abc009964f03be1e44043843107da478419882791d2239d4743803b067a5934423931700fa0c7cb2985bd1d45021e11b82d5043608a400981df0e961e443a4874d0e9e0ad48f083c70796021c062827902ae090c19c82bd03ee36247218e6d086621ac0f28e5a857b08a43a68e471ca221ac0f281991cb907de3a587490d26382a043c229055e018c7488e9d1cb2082c04381f71d610ad611b82d5043608a415780132c9e077c3c8833104f23a4473a8e87056a594c0fb94a91d6253bc75542b5846e0b54114879104360cc413c8e911d0e0cf40098e7500764f9a13cc749018a31f211bc2290436077c11b82f68437004c16589ff0279004e00982c71c41004e0ef82b51c5a03143a4874b0452387c1578e2b1c162abc3a7801301fe1e4417b8e1b05ea4ccc13c8339066258fc8f08e29078e0f2c2a78e231c2e0d04105821a83bf0c3418282af057a077c36886dd1d5a3ac418c8e75058e3a6a18cc3430e961d3418c84ed1d4612b45fe851f13ea390218cc03b06860c749f341df855e0af418281df063109fe385827e83bf0b540ef43239ce239ca0efc1df02790af618282bc8633594c09e430d860a0abc1148e911d1e387c3688e8d060f139c09e4305860e08a418282c71d110c1e11483051c3e0abc74784f10dda1ab47348f6b0f9e0bdc46d830c860b0c141578306861b1be437b874f0d5d0c1e3a5874d027a090427484f11d4a3a849c786dd095a2ff402e8eaf0a3e38fc17c8e72860b0abc3a5874d1c5604f412084e51c4a389c2568bfd271e1b7428f8e1300ba38bc70d82f9868627d217ace1b0d2a389207cc22901f238ec71a83151c710af671682b585aa3882159c7490e9a59ba157c7490e9a197430242a38e921d342f48600851f13a409e428989de04f2142c5e10c01091e271813c848313bc2758e2a847f04f43c7874b0e9a3ab471684df1d4612b41fe85ef00a22caa114c2292ca908f628f890e846f1d243a5870284531d2c3a4820d15d618ec3a4874d041a1d3c6ee81fb1c0636244c28b7a841b1d3454741f79d5a38b409e9653277a13b475141df9d32139c74b41d9a7a2334a0d5d30b03be0ef20c5c7ab041905864288ed30619013e0f588f5109e013c992894682a70b7c17586a4829b0af4620412184e20a3a067c62913d5032e31e87a3029a18fc31b83010b02029ca30816081771e8c0da40b3805202a2051c06b009d02561c582c2811b076420e408b8ebe46842384067937e1b3435b405592da032c46c8fd4806f01ac495402980521e940ee8067006e0f9c21286b712ce1794778403780ce18ec02a80291f9e0cdc01b874b011603541a2808c81173f3c0148055066e1d2c01b89b500ce0f0c045808da4b241f2045c5670689015601b80291f9e0f743b9808b00aa1812045c0290d0215bc1a3406780523f3c1ee833700ce022c1388326811701ac046809480cf00dc014874b0f4a109415a8067011501563a5806b0242015414393f90b82502204ac0c500d60be49df832681170cdc3d2808a811b249c090862d0cca12940a9408b86a62bd2033cd4b01b20eea01bc06b066e1dac06287510eea23d4454873b00520c64874803704e204ec09080ce806f23d4454876b0e7600a403583191f9e09c41ee8ecb0d52122419140298052019c11b808d0c62102410c81f7027601ac04588890c9231fc01b8778811b1e940148067085219fc17a4067a1460234045888900520cdc3d2806b012a03140338221047a02cc92b80a319ca19440299051151602ec35e8a5e8177334c6f58db716c237ec4658dd081470cdc045806b018a22243b980a28167022c04a806b018a222419b87730f4a0284051c7690ef623cc45987c316da37cc8d48de280cf025401487a506e6019a050c56d0f3d025604a808b2a0200a411e8427081201ac0518bcd19022f14aa380a12671028e04680a10c8e56aa050c0290812384204ac029014600a419b809506e6109c204954725960ce204ac4090a9a582a046c02908120cdc3d2891b0482023404a863d06de08fc2304095885235ca046c63f18ae00a412083370f4a023431e8228811b246c21382af014a3ce2045c1eb11fa2334014842508121e947b183ed13be117c0bb94b3056500de47a8f2d009d00a6035802901161e942038577006e1adc44480bb0ee6001460d804f07ea375a045c0370d6e02ca01bc029006e)) (q (ReplayFast.packedGroup 6 0x4f4067808d095a01741fe8502819f0a4c04ac09506ea025431e813d0bee17e43d381d3003200ac14f84d5019e12bc2c4808c819f06d406741d3847618fc074415d82ba04f204ac0950ebe0ccc2fb81d30c6e18fc0f841d3812a17dc19985f901a618dc3af81d2812b196404a85f90bee1f9411987a70cba18f411542338c6e1d7c3d3870116e201bc00982f0845704f43f284ad011a08a63af806b2986178c0fe4095934e029c0c287e50bf217dc31b875f0f4e02543c286ff05da004c31f82bb1e7102562fc87e50bee18dc3af87a705e2370400984870c7e1c82023d325247e09c402340138026025201bc013006d02c600980b083a7004c0e9421d802608ca10dc0130a7d0836009883c823f004c08f420b80262862103c0130c9507f6009861883ef004c14641e980260aaa0f2c0130905077e00985b483ab004c52341cf802624e20e6c0132b190706009843c8377004c2e141b1802657d20d5c0132c1106a600991fa8343004ca17419f80264fe20cec0130cb5066600992aa8327004c197418980264db20c2c013247505e6009922e82eb004c3ca417180261d1a0b7cb31031a16942e5416d841e07ca0b2c13d0a0e07e42ae828082b3188c01241318026419c2da40ff80263e2a07cc1a92cfd014e3b9860500a6180a062c0130f5647ea060c7d5047902be3d7813c813f1ea42048686810f178c1f8900d043900960ac8df3004a021c63480c11a11021e18990e880ff124c09e402596ba04f403f80251bed01fe604808702820314326826700fe02bc1128dbf11ee3b543bc8b932ad655a413888f511e623f41c183850e3220544598805033e06840ce84c500ea082c0e681b1101a1fe412681850976495203fc0c50c9a099c6048087028201fc3ab86f503d64a6c47a88fd102a213c389906b100a597c138827b0e32027c1128d70813f06840ce807703aa073c04f820712b21f4a012c025015e089460440af80fe35c2012c087018a17e4057806b02d217dc03f80250f0a03e46e28131100206740d0817100e60fc4683837f1fde12242779025273a064a07cc07f00d603142fb85f902d2021c057802501fe018c03a83f101f2200445a819d02f605d40bc8cf11a062ecc937919d1f1a3dfc4588383103624540d8880d049a12ec2e940ff80fe01ac06285f70bf205a404380af004a1e143d381a11002370407cc0af109e49dc454919d1a05009680d8d29273a03e476b93a7243200945d740f980e6541ca32891281bf105432b40c580fe01ac6f68d71199a30246a0822b037637dc7ad8dcb01be09c435980c502ca37cc3ab800d2b6e377a062c0c52c5a3b2a06fc381264a0e5c42b841511fe07ac689407f80fe00a46fb407f80fe1ea404380f90f8a04f46a08c091b96037c6f940f980fe01ac3d487c50bea2ad416d40af8282051c5f8407f80fe02bc6fb87571be502be03f8df7010e344c60480c5035605ba043c06b199901fe03f85f50ec601ac5ae8ccd010e46846f94087827a344c6e5837f0926497a03fcddf0e1206243af81c103121d7c03f91a11a2101fe0c4875f027a05ec95783f9234237c4a6181e88027004c3a5874900fe1c0c17582d705c61ab4057407f810e01fc00980730f1e1d2c3c887890e921d343a787e50c0217a47fa80051d4e3a6c16f823f15820acc43b81fd04bd021e00980f9010e042403f8ff504521e24009878f0e961e443a4874d0e9e04f40028eb11cb23a447568ea70686154c03280ff09be3a8c25683fd274e147c5248e6310ee0654101811904de59c413e4109821a3c82043c08701f31d243a68284815f004c11487e51cd63a240038ae11c79021e03f80130e6a1d2416b82a880ff03e410680af002608a43c787910e921d343a782df0fca01b419c8b01010e01fc7218e47063631f207cc20d015e004c11487910e921d343a7810905be4c1404287e5003a01441758339033205b41ae80f8833308a43c883390f1e1d2c3c4874910ee390c7238e4900021a5418d8c74832f0cfc4fa41579ba2298466940bd821a1582057c0130e961d340578e99027a02f427584e51d2a58d474b40bd84523a24009874b0e9202f474d40af802608a4744874b0e9202bc05ec2e30e0639ac16b86ad000e2b843f28e3c815f004c05792031d2902be3a4874b1d360014009810d027a08a42708e970dba4dca03ec02103d6225427b4013827a01f400982af04521d2c3a4874d015e38ac70e80bd1c4a055c1788e1b0e06094c356964715c220ec709888f17fa58fc7138e290aa211bc0ef41578e961d3405780bd1c4a0abc715900708ea389c2729642817b0abc0578e2b09d638b4b2082af015e38ac26f8e2709d638b43a587490e061b2c71785530d5a01f407f80131c3a08a43a682ed1c360a8c14a8e17040638643309226815f01f400982af04521d2c3a4874d0e9e593c0578e7f017a3a8427182411d4a3ab438186ad1d320b841518e731cae592457092cf1c7e1f1c9a481970332055c72640bd855e02bc05e8ea509d23ab40f282e11d3107963a58749055e3ab438186ad017a3a940098e7f00fa1d34739964915c220ec71f888f2c7e3aa4237855503bf18042e684cc817b1d2c3a684ad055e004c73f807d0f1e11d45fe90072b6a38fc73986ad15c102be03e80130e961d3427684e709e202bc7408e7b1cfa12b45fe91210a6a) (q (ReplayFast.packedGroup 6 0x41c47898fad02f60fa2044c1f915c6082c10283b7164201ac2c2862d0b7615bc49286ed082610543af81d10f4202842df85f5240602cc33181d3004a2ddc0d1815d1a8a2c5c0448c98841736141288d80840f37941288de2840b07e41028ae31a36094468f820583f224942c284a5044507e62fc8005094a011a0f8c307238907ae30087a70c020f543c341e98426198a09ec4f90279078625e813c83bb130409e41cf89be04f20e3c4e5027906fe276813c80ef01dc09e407580ea04f20dec4eb027906de270813c834f130c09e41a58c0e06f20cec60710bd064e30381be804b187401241658c8a00920b0c621004904be55c8310816b004c11c4095812a02d2090c62d29d1040e3468490815b02b40818fcd062a3f62081c103169904563c2911281f704bc09e40efaafa172c2fe40cb80d6032a076c68b02e1033e10684d6819b166478e83e91f6d032e0d884b28167066416140b1841a41b2056d1351f760c5c89e40ab836e0092010c02116f502a60108a028147008410a407d8042309203dc0211c0501860108d2280bf008402382bf1519014e0108c5c809f008465a40478042558a01ac021151900c601082fe805312840664021805202a401881eb11ea213c01080fa806300a4051803103d623fc43c8047004201ac20885f1009e073c51f843918e500c60f588f5109e0484010c02122661aca010ca8f008e02cc01895af0cbe2a3c0598035052201ac0238af70c5a014c80a8bf305062cb40108031052656bc16c82df0aee091408a876b060207a2010ca8f008e02cc0188021006a0a4cad782910c5a147c189802900d61dcc030805f0cda4e742c1819d03264464042832b02ca24b47a58aa50b92066c4a5405f80c200d41498a8f016600840238031027a18b4051805f111a30ec8de89d10b92143cb2e87e501dd017e54780b3008e18b402f406180f600d4149834880bf405401880cb2b5d014e5478047016600c432e95ae806b2a3c3168061016607ac47d889311ea21840108047006204f428f8313005216cc051877300f622340558053003600d425380ad0422152c2a4856f0b064e7427d87030162017c039957d0c3e01f41cf8025037e143c234859105f603b424d861105a621f40d3826b16a5017e54784a70166017c09d81608163011c05191d309f2447c7f5850f00e60fa40e38b4529ae438a055d55f14e240541d38a9680a72a3c05980610c5a014c3b98211015602c4067836d06ea32b42bb8321065a15fc10281a50cba0a6c2a341a58c7218d2067c77300c201ec38180ab016608441788085069e1f9406a85830c6e09d2058c77300f601843818047151e0184375862d16ca2a3c02380610dd602cc3b9821100f618b409e865d179d02ae54780b30ee60844023862d006201ec4468061004204f405880ab0dd60ecc169865d10b102c6030834881572a3c05982b7019e122403d806103d623ec4498021008e00c409e80a3015601cc90c87e505a613d488c8fe5209a072c28740ab815601ac0238a8f15ee02cc15b8b2d00f6018434580b081572a3c3168047016600c403d888d00a60184010813d0052028c3b98cad05a20b344e891bd03f2082c9ce850f0b92254c4a5407b80c22a6c059877301960842029c65f00a5018654780b3008e00c43b985d503b9011e0d2870f015601ec05981eb11ea218c427802900d6028c0f080611946011c624406181560784851807b151e02cc010806b0c2601820f0c0ab014635220d2c0ab0146381a0c5c5a1004902ae03d8a8f0166008403580ab094a09c41438299019e04ec782806082c3028c0108a8f00d6352427e806080f711c403d8fce81f72a3c035877301f5048603581210d650536035825e81f705340f081fa815702ac1b28927139e08ba074caed0049031644c817081471f04051896303d623d4431884f18f21c2c06280471a9d0316062868d13f5031638580a312c607ac47a8c79018a003436d8dda818b03143b98334818b028c4b181eb11ea213c479802520e64c94074868f018903a6074896318f200340d240e992c607ac47a8025115204f49538572819f18b4aaf88c8818b1d5426740a5891e04f204ac18b018a11c2016c02d1ab502363218024802702547e7865d012a02940698013011a0374911808d0c6e0a6a046c0130cba196409e85f7012a48542a192d924560232009c0130cba04f42fb967b242a48ac3f2808c80271d7c2fb80a501a617e432e898d0c7a01ac3d381cf019e015c0f78013096606c418188ef06c20fc41ff4013814a034c3d385f90cba198406187bf091217dc11d813d0c6e2dc4012875f00d61c2418480130e0203ec1788aff162e09c49928855115e19ec5a840cf8cba18dc9da40a58cba263431e863f0c6e03a406780a52769033e2fc865d131a18fc31e80e90cb217dc04a81f102c21e14067808300d605a409e907f1225058603585f903e219744c6863f0c7a03a42fb8659027a020c0b08ba70a8505860b487bf15960582041c7e50106357c2a541f18cba04f42fc80950c6e081c3df870103e21f949da41f180d605a40f842078cba04f404a92151cbe4b64a62808c83e337bc0b041d3912e0bc410281de819f1bfca614095812a033c16f82e32a89033e32e87a70bee033c31e8228819f02543d380cf0cb2064a067c0950c6e17dc3af85f9040e) (ReplayFast.packedGroup 6 0x11bc3e38273049d03ce53680f31dae3b0c7ca8ef281e72bbc58a80790f8e1f2443d87d501e6411c000904912ca3bfc0d2900881e7245c4878f991fbe3f840d28efe819303fca7f8f4b223242744a9871a80c300d4008800d13de01849bf80f2817f048400480bf024603245728c3102822e52091cae5006a048400485f9001a30f46338c6d186220e45ca40bf806a048400480bf103a03240af81230249032601a800d00224abc9bf85c92096411c0648307053e3b5a0afcfc5183502fe01a92af002217240908009001a02fc0af8701094a03fc617814113c1057e01a80bf0012003400892af26fe04842fc815f02de2eac05b8cdb1992089c0d3817b222634ac84c416f8e26346c60d88391bc5057e3898dfc824705043898cd8817f004405f84a50249031e5b6825116e502fe0458034802300d40908009030a1df437f80c702de0044074804d043500760b58c6c802300d40c2878502be17e4063829f001205bc0068003080e048417482f30dfe0b8c05f81ad0b96168c2d2819300220bbc22d40118fca004427f812300aa0d6c19284d1003a161404280d50a2a33dc5f64123971e2dfc5be8b8b17220dfc33b8122835b00d40c2815f018e05bc3c285f9080e048417482f30fca2b0412d416f8d7e00d20afc035030a031c1748785024217e43d4846500221172063c035030a1e1409085f9001a031c380815f13e216142dd862d02de29b405fc035075a02fc1d7415f806a061438086ff0f0a0484004800d015e057c3168470832b02cc17640c7806a00340c286ff0012048413284d90f0a17e406389f1015d031e0048121018e00340648035001204843d481850f0a52c438087bb001a1bfc13284d90b8e23142fc819506f2424420280ae832b1ffc22d4185aa7e00d20bfd15122ae073c8aa4177a20a16120adc289036e3d5a094c129021606f40e38f50825304a47aa81cf1eb105668ec82471ebd04a60df830723a5048601a87a92b75040e8dc91c7039e46fa079cf4700fb018403e91bc817701ac12482a102d2406a049c035002a397a03ec10b2375013e03e93b90cc5011e37f8035950e00343018035009e02ec02340838126020a078c1190fd902860b080a08153101ca97836f0a110286afe8024813305640c2407d8142198a03dc3070c4e411a030c061051e071c7a4406183e23d2a02cc0591e8a0c1c8d84059839e06fc7a3405382fe4112018c1590a8d00a613881ec801b17d4006803480433b8482f828f20b100362fa800d13c6011a006c05300f60f4425289d900520164a948ec102b617d401885f300420034030407b805200c4926869d0c2d014e2fa8053052600a601885f5001a03c448585f3124e00a401080618152048404c81fb00c201ec58f807c815300342fa84a50be6171caad80a92422041c521804e815308c412480a92222444c0e7824701e62b0478840f384620924054911681e317d402340318bea00c2006c5f5001a013a051d1b51e92091c8dd4083812e009202fc083009e020c02f409f81e603c4820409582061252041c5f70bf24abc1fc806b01461eac04191a10e021cec07f81691eee266c04f8129012903fe07f904c81070fe4041862b161e07040bb417f9dae091c82340838bee17e495783f900d6028c0b480ff209a020c822817f0cba06020bfc1cf037e411c1588ed6810717e4035816907f2028c95785f701fe4134256937f0c52411c32e8181060e3b5c04180c281ff03fc822937f208e0a3c0e38ed72406412a07fc1bd036e412c80e9046814703fc03580a304bd05b60b6912322560a3c78d416d82da0c1c0e38f1c82db3c5c0859124814705fc2fc806b014503f608581c701f903867f1919b0636451a056c0c305be12ac65687e501a609b419990ee8157426c0ca9116810f009409a95fc805b1e849478d4b01c6198a00ac925035a00542df86810ec2129425184ab00de283c2fa81710f4201bc3b086ed161a24940a282b9006604d4340819f255e276c4e582d3059a2ba41248205015a2e345c08b7f17162e0c4c58ab6802b01bc2df86810ec205c431786810ec2129425189250dda00b43c6914f086a005409a8296805b128c2fa8904800b07e42fc8ae30dda07e400285f901c200b44df83eb010d00b6055855f005902ae0e681f8805b07e40708207041618bc00285f9124a08343a1868903ea2aa42fa802d0a7a05b40c885ff0cc602aa0b6c1f5036605b4134420d83f20384103820b0dda00143b085f9124a1b9c0cc92af041902b6556828f01590836108820d02e1084624f8584841b18bc0198135033e30d4016853d03e5082e00281f90ec22494376859f165a05f48c740e183f217d42e285bf0abe1bb400287610bf216ec590866301c200920e6c5f502f9038654081f90bf216ec0d286ed03f200143b085f90b762af40be85850a3e092c5908f070ade484407080d3021a55143d085c90f6a15dc15081b9022e01ac0e68411066609c4163806b04162bfc5b39527162d082e542820b1d9e3c6478b8f0d1e1600fc12b829c84170a3c51e420783f217e42538584840b29041478eba83f300d4252800500de014a044c7410b3e4caa002c08903f22b8c00240898dda54fc0448205076e07e457185850a7a147c2dd89250dda1d7c0e887a1186a16fc2fa9203032202cc10381d306262ddc15092111006)))) (q (q (ReplayFast.packedGroup 6 0x9c825803900c200fc2fe85cd001e018c03e85e91456426a031c035222e3d2407a803f004e01ac3c08065228e018c0d48a7a80c700d43c0870100ae009c825803900c600fc0078bbb0966119c2428175230e01e40f182550f8e436c08d824e80cb2b543508a2521822042030c03f0bfa173488b8027209646d40308f49014617a484d958924621f3420b4061806a003c3f2801712be47543808094807f002401a80272096003c00685f9009253148dd803f015e1f9405a8fe3222e072c030962503e608643e5403f806a002402494c5237617e400685b3004e412c00785c500821e043be803f1e9200e403282210492070c03a81a716c62c9403490db023605443f587f10fea20243e6806d21364b4406f94e480db002412489a3157240fc007806b00d901d600482491346070c55c903f209600e400685b300d6003c03490db023605443f587f10fea1f34593909b00db083cb5d8cab03aa466c20782632c52451a034c1db02e9019601a8009009253148dd85f9001a003c88b8065038618540d3837080cb00fc7a4911701ea009c82580390b66003c03290db02361fb2032c00f001a445c01385b3007e3d2407a904b0072535c078909a80c3002430a81a7159900fe01a8041009253148dd80690bf20034013904b053e1f9417182e9274e3f8c38082d7228e466c88b803f0446001c04d818f04a62b843eb909b03c2046412640498d7200d2013c0352a8a00d401386ff2989010e01a957d0dfe035415884d7001a3b7a013c06b237601a40208025236a02bc3f2930501b655f417182e91fc60b5c88b909b01d6451c070919b0086001c101833f15c2077429792e8804b2924030886e801f01ac0078f49004e07fc02480252456028c524886f00fa018601a877d0d36067a012c061222e1984004804900d6018488b8027001e07fc5fc85fd049240fc2e081d703d20092024c03500d6018488b8027001e07fc5fc800d0bee01240f380650f0205d2032c00f1e92178403e4027806a00240309117041e009c2fb8ab9207e2f147f188452336003402481c30ec6003c7a4807500ee177c2f480a300fa1e0403284ad0a3e06a404e821d03561f5c3e9914701c2461c415931d04aa09fca654065806a003c01385e91e921c0403e4027801200d40309117041e003c7a4818d1a56009c017813307221d940b880650bf2092481f84d500fa2d2c111406580c2445c33085fc80c3003c7a4819b11e22a848254049801201ac0078f49049205a488b819b2095003e01a8013006a02ec02480ab20960134656919b0fca3f8cabe80eb001e426c2fe85c9236a010c02086ff05ae0b8c1588007228e46ec1298ae1067e2f5423481dd02e60ab2020d5450069003e01a806b01760124055904b001a17dc0b4800f23aa1e2c3c6806c801f00d403580bb009202ac825804d195a466c3f28fe32afa03ac06a800d2bd204ac2d581171dbe17dc84d806505ae0b8c0078179000e451c8da91bb04a62b8419f804108d207740b982608093002401a806b0176445c06d904b01f200343b185f700921f94113822d1fc6053c00b878705ae0b8c1748061000d03e601a80f900d6036c82594d701761f942fe818f03e62dc456540f9806a0024a6b806b01b602ec88b85f90fca07cc15040db824e57a40068b3101a255f205dc661001208e205bc03501f61bb43c281151222091c88840718012103c0384093801200d457f80db044a004c12480b7012602ec01a858503b20b02049c0350026024c4d540b7806a1e8457f8225001a530c6648cdb034e04546e080b72bf60822054c0352986069c05440db8012329a05dc03521b226aa054c1152249026601a8013013217342fe40999b8e00d404c80a907e23412054c0350bee01ac0484099801200d46b2809916a20bf442780131082374204cc06b1985025e1f880348123002412f80ba801300d41fc8008811706c44b84067839e411a02fd04b298a02fa018c7e91d7606dc5fb9012805345148a182471e49002601a95450e0200c4004802918bd00c601a805f024a5514376814b1efe00c4397873106fa0e043ae85b90d6e07144568717054a019c46b86c11a9900c601a805f024a052caa28d8b073201fc42a88af14d24a54380808d1bc500a601a80290a3e022a014c131024a002402f80990122025c06b80d901b629945298a1d006202a41c08028813300d409080350ebe101c36984130132017c0e4875d01fe213204cc0ff024a002402f8d371b6203e404c40ff801203fc0a64131806a004c2c28eef0a760c3c01a875f080e1b4c21480130f5207442af8eb71691049609180ff13f5048e86580348243026404540ff806a10240c3808a81e71c0401a40dd8bde0802064cedf0dbd017e064800900be17f2064c03500d61d8c8d089aa817f3b5c183904680c3451c9ac919a8093050c6694009806a0fe40044015802a00d2008c00513e21662004c035002216fc0048121017e037402b8ff7020a116c2e28a0f094a3c1c3f280610efa04c402487a9084a065205fc035002217147774009806a1ea400484070aee022a004c0090093434c01a4009806a004405f9203001a05f40a480050b8a17242df8121001217e42d9843115c627c42c285bb1642147c4a8804914da2bfc064877d026203cc488901b20de444c8758fab222a2bbc08c93ff07d2) (q (ReplayFast.packedGroup 6 0x401c95e905ae2c1a01cc0672089000602082e305d21f940358043000100a600985fd005217840294029802617f402085e101e601ac9468169002617f40608073003e02bc0d4828b14b60c2c0148647075e004c1458113044217f42c6810700aa04842f28354806b025403f80a52ce5000616b8001000d009619f87e50b9a002c1db894310661f549cd8fdf1fba073ca45800f017a3f9a000c00b076e40f400080b92055007600e8c5a803f02bc09880b680171c24091800a8037073c7ef9199228a14ac0cb400b8026002c0358025003601b4007401b801a33240068de11bc62d640b587131b66319c0938c050282016a005c013018202ac0248039002617f401e806100da003c03d806b008202ac024803505d2022c00f859d00ba002c097957c8017007c02082d7000e0a7c3f282e305d2003c009805d025e0214005836306b6006c071810300aa2de40ce86bb03e6050c889400b80ee002c0b3405d8676073c09b401f818202ac00f80850c920166069811c806b01b4007807b01560124035805d026602c402c803500f9017606080ab00d6039c0a5835f019e0bb402c805d019501f600780ab00d604cc0588059017e0ff40658057194206740f98aca80f7004c04685fc80e7161430540258b9a010437680c1015601840248013004a02a401cc14504260472012c0130b9a17f4039815b0a3e16cc03081a70092530c84c8221004a411c08c89371fbe1f947a38039082e1f2495d8151038603d2012c0130b9a17f4039815b0092530c03081a7008200f4035802500f601b4057407b8b82010431682e9174204bc19d407380921734a618061034e0104376803d002617f484c817b00e602a41168d1680e702ec9d48f47001e02bc2e4807a80c301245b9803d009201840098dff001a379468f898b1a99018601e80490026376403580611bf2261466a406180d601fc66d8147130a3fbc1bf8d14807b004c03080a3001a01f4060806b0e261c4401e80910352027a030c06100e501b6009828b0b76030405580490239018603085cd009205eca619099034e01b2089c11300f105be00985fc82cf01ac006809082b71614567800e826f46ac8cb8433222104d609b813502e10566609816b17d90376079828701b9053e2c68403136d016e0518d0f16b234ec1df8de0809f013c0ad8158809f3d4c8eb828f23a100d602d80ca80130024027402d805a00d2009c013006905361148034829708ec01a414985b600d20a2c0091571050e0048234827b266401a413380122cbc01a413180120fca097c0091005049e5bb8034824b00247d1412180121d1208ec0091445046e0048487006901160228034822f002439541158012268a088c0090719043e0048a9881ff002451f40f98012483a07bc7c5006903d600482a081e32ad401a40eb8d8a00d2070d28f0069037e527803481b720b401a40d580121042060c7a1006902d63b2803481571d7c01a40a3801235aa04fc0091ab902760048b9a813700245c1407d8012360203cc00906f501de004842e80eb0024124407380122ca2036c0091b0901860048cf4807f1e1401a403d8012313201dd179225642c450291ce8043003c01d9041007a417c01082d305be40cc816833f04a61f94000809f063620d49ea8afb2c92418482c86ad29524ef42c589f4807b060401a4021806a003c770878520be008414487bf20a900ee01a800f05ce00ec2fb85f905ca3b8482f806d00420a24915905508ea231a01dc00f05ce417c49282cd20660b64816825305ca01ac01d87c70fea4b3c3db9061007a1734010856b00e63ff40c1904f1246020457f8b272cfe2c5a01ec035001e0fc4afd800f059a40cc16c902d05ce417c01d87c7259e1edc83082531ffa060c13b403b806a002401f800f05ca3b8416c902d00760b9c82f83f1007a01e403a802120aa0034a3280e5207e0644040403f8012003c173905f124a0b3481982d9205a094c1728ee101d603d48118061207e2ae401f89611ffa413c808807712b501d6004800f059a40cc16c902d04a60b94770803b05ce417c01e8079004217f482a85e90b9a11d47fe8081021e40fc55c803f12c2135c82790110d5a0d2c3fd406d806a003c3c28021006a3b84007878500da410407b905f0efe0a24915905520ba4dfc586806f0dba0b1c0a29061205a53bc81d40738bd20082036c06d001e1a042e8406d801e0b9482f8ee100420a242de905480d300d416f82c880cb00d416682d9035d018e04c8bfa80c30024087812e807f0024a184027806a003c3c28f5e802f257c02883fd2182310c490400f801200d4007806b004e412c01f801700c6092469485f700c2136c08891ba80c700d403180650e02018c007803f236a025448683ae80cb00d48da8017007e003c8e28925036e0a248dd8f490fca486400d801f023a02541b582a70ec61e1a031c017007e009c82593a71e9200e401a93a71e92070c00780410f021c04256851f0342059c7f14017806a004c00b4061806a17dc37f81ea802f005c013904b007e053200bc035222e00fc013806b001e2bfc0e180610912018c03987e500a23f8c00b81f3195a47540d1919b0dda0b8c09e914711224b9cad68b1680c700d40309117007e009c825800f1e92018c7f1801723aa00d407a80390e0201e425680c10f91018e88b8f4901ea) (ReplayFast.packedGroup 6 0xa7c01f8bd101be3f3a007c001002617f4001803f03461aac00080130bfa02343f2806b001a165430688bf115616e42db803500fe005c57c400d8002375c3f2800d002e018a006c00102c5002600080130bfa000c021803f0fca010405587430d4e001437388d100120034046800f01b615f4008813500310046000803f0fca010405d801300d600c40f9815d004600ac5be8ab7013626145c6400f8002004c2fe8743000a000c00480410fca00fc035804301561b9c46886a7017625d43ce803103e605740bf8831021e1ff2006c001002617f400187e50a8a0104005c03f11a23f3a004c00100d602ac0cf95e8800b000400740038bc2000a000c011015601ac003800d001200140fe8013001601d400e800101d64d0c5d1806f009e47dc01e858519fe05b400a8a0f00a900760098011001601d400380ab00d60034004800503fa030401380d50aee161400e816d00920162013c007000a002405580c1148a0a4ca8980df005a1d0416185c50092020c0b2866a803b004400980f480230044002800700260304006942501e626f401d8047004e2b3c10b801d02d6012a00ec01d1a2e37840298a10808f001400380c1284a03cc4de8013001a011c61b8de102f62d9a023c03b000a03cc4de800d008e001c025cd2f1a022d0c4c58db2808f00ec00280070182509407989bd001a05ac61b89bb02f61db420a8d3a80770014060942501e626f40924027800a01ac00380f30026017400680ab2bf600240fe90ab216206dc14790a500923bea008c06b000a03040058011284a0f8a008c06b15fe004c6698007001a024c04e8b9f172e262c5cc400b81e60012004c00701ce039403b80e0800b0024055800500a203043f2803f195a16fc0fb8ebe800b001c004800b003e0034afd80470b92004400281548023003400395fb001600ec02380090b92007c0128f9c8013002c0038013015603040068047004e00ec5ab85bb001200440c580e9023606ec36a819e8023004c013800b00d6001c023803b16ae1614187801f01f602ac006801101120314087403b818200342b4814c804f002c0358007008e007c35680130156030400680410fca00fc14f80430022022406281f70076009c2af851080770ccc01181431f6e43f48868ae121e5009e05580c1001601ac0038047008602240fb829f001a0044062803f0fca010400f86ad002600ec07a81bd21f63ed488590f1004e440a01dc00d015601ac003800b008e010c008829f007e1f94020801f0d5a004c06080c503ee03d487b90ff21da441c7d780278e4e0cf441a40118e86519c872400b8072002c02c8013002216143178007001a1c24a61806b0156030408f81b10b7e012c25880b3112e014402b814b00e203e403c8025025e031c567803b004d004600380ab0182017c0d485bf094e019c0ef80b305e2052c088811c801701840038039001a1c24a61801300d602ac060807500ca147c316805f0b7e1724059806700d2157c2dd800500223c1c29884030012021c17881d302e209c4189867500160334429869901fd01a603a810f02d9019e00380ab0182030c06980d10239017e00694c300be000c3f295ce80cb01942e4805880cb001c01c806b01560304032818b01d202cc0d895f709624f6405088970726052c0b88a4d026501960098585007201d40308007001a1c24a6180ab01820024068821900ca030c01283ac80cb004c2c2807500061f943f4815902ba475a030c48900b30034a61805f0006001c00980ab018200b40b0818b02ca0164077402d815603040038013001a002410f802c80bf001c009855f05161c94099405d937a161202dc1e302e9009602d80250101016e0b6863301fa166202ac0230285014e42d885d109e218c43a82c4800301a4000404f80ca0002024c0ad000101160a9800080870b4c000404185ca000201fc2df000100f61638000807300fc000402b81322e22014c021004b00940e3810b1db90096771830720b5007e00f866100e9007e00f8127003611c200fd0a3003704f4000400b811e2bfa003c0970001000e000803f0252013a000c04101e6000c000800707fa4cfa001c01f0036000400180130182002c05a806b008a00942168303005621bc01c814f00520bb402f82591a660414b0c81f302bd00a600f8013005600e40a780290002002c00180250606001c2568101002e059a01cc0250002030400580b50052007c0018303000e4304256804100d6575416e813f014e0b3a015c007002617f40008007001602d401283cf0312011486085db01d900a6003816e804b002c00f80db12ce0f6a00fc0070026191c2fe401b8002001c1fe84ad018208640dc81a92145006610c819c800f000c005806b001a0522001c001003200ac09180f109650006000800d000603c4000400380260304005806b01ee000a000c0410026002c05a85fd000204ec003800f003e02bc110828b0c8e100c2c68107003600941e98a6d0bb6066416588d1064a015457240258082036c36687248037004c2fe800b160e006c99f83da8037004c2fe800b160e001c00780af0c8e1634083801f0442000409d806b065207cc12f400f802617842fe4007802617f42f0804105c60ba43f2800f05ae001a007c109001e006c00981672286465c0e180248003004c2fe8041001601ac0148109001e))) (q (ReplayFast.packedGroup 4 0xcc06b80d900360472006c0010006004c2fe8007018202ac006808d001e558406580dd0022191c32485e5002a005c343895107a2006c00e84b7027207bc08e86df0516248200ec0010006003400985fd001e558400a80170182001c05580cb00d63ef42f285e101ba1d0c1c98045025607cc29e8019804a3e1200bc001000e02ac01b40158002004c2fe85e50bc2001c0558003001a003cab080cb00d618c43ad88372a5600fc149802513750046009806b0b5216ac09681150065003e0098213028a007c00380c101560472006c001002617f40468001002617f4001800d000e01ac06080ab0022003c0d884228023000410c800324a20672007c63100b6151a006c0010432001c00980c101560a2c046801907fa04d4340811c8007000400985fd00061614323808d001a18c40078019005e108c0bb400f8002004c2fe80030b0a0034318808d0c8e163408393a900d607cc0648176801b000400985fd0006191c2c6810d2752178407a80fa8013000403140038002003c00985fd000600fc3f28041017600240f9804d11a2201c7e740098002002400985fd0bc20234323800f00061f9405d806b015605a40188011001a00542a281e50dbd0056000816902b2008401a91cd02ad004600080130bfa176c00780090bca01ac0b481390006) (q (ReplayFast.packedGroup 2 0x4c2fe81a3011a472c00440078002004c2fe806b001a05a4001800701821c2408b8015002206d40078ac5008a17840008013001a01d4035816900310046000806b000e02ac00181b1002617f44b885e100210056060853b02e90046000800d00d605a45658028801f00040358007015606c406080dd0952) (ReplayFast.packedGroup 1 0x7200340098003000e00042c28075000a03d40b640018002000c00380130bfa01043f2800a8007000400680030912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38174 : (runProg 6 (evenMask 217) (s38174,get4 s38174 0) p38174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h100 h108 h111 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,Z7054,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z4356 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5024,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3635,(R Z7205 u28 28),(R Z166 u20 20)⟩,⟨(R Z888 u20 20),(R Z4636 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5315 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6442,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3866,Z7427,(R u71 Z361 71)⟩,⟨Z1038,(R Z4797 u76 76),Z1038,Z1038⟩,⟨Z1879,(R (R Z5461 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u84 Z2707 84),(R Z6769 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z515,Z4087,Z7637,Z515⟩,⟨(R u57 Z1242 57),(R Z4923 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R (R Z5640 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u108 Z3114 108),Z6902,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,Z7076,(R u65 Z25 65)⟩,⟨Z758,(R Z4415 u93 93),Z758,Z758⟩,⟨Z1574,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z5990 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z285,Z3690,Z7260,Z285⟩,⟨Z910,Z4688,Z910,Z910⟩,⟨Z1744,Z5345,Z1744,Z1744⟩,⟨Z2602,Z6610,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z398 1),(R Z3984 u76 76),Z7468,(R u1 Z398 1)⟩,⟨Z1104,(R Z4829 u76 76),Z1104,Z1104⟩,⟨Z1925,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R u127 Z2868 127),Z6794,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4200 u93 93),Z7698,(R (R Z572 u28 28) u44 44)⟩,⟨Z1317,Z4944,Z1317,Z1317⟩,⟨(R u121 Z2115 121),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6927,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7123,(R u1 Z41 1)⟩,⟨Z800,(R Z4482 u100 100),Z800,Z800⟩,⟨Z1637,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1637,Z1637⟩,⟨(R u111 Z2438 111),Z6094,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u7 Z308 7),Z3739,Z7301,(R u7 Z308 7)⟩,⟨Z958,(R Z4740 u76 76),Z958,Z958⟩,⟨Z1771,(R Z5378 u117 117),Z1771,Z1771⟩,⟨Z2635,Z6720,Z2635,Z2635⟩⟩,⟨⟨Z452,(R Z4012 u76 76),Z7520,Z452⟩,⟨(R u7 Z1137 7),(R (R Z4855 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6834,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4263,(R Z7754 u28 28),(R Z651 u93 93)⟩,⟨(R Z1364 u28 28),(R Z4969 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2166 108),(R Z5748 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7166,Z88⟩,⟨(R u65 Z845 65),(R (R Z4578 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,(R Z5273 u117 117),Z1656,Z1656⟩,⟨(R u111 (R u108 Z2487 108) 111),Z6330,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩⟩,⟨⟨(R u71 Z329 71),Z3823,Z7372,(R u71 Z329 71)⟩,⟨(R u84 Z1011 84),(R Z4778 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1821,(R Z5421 u93 93),Z1821,Z1821⟩,⟨Z2660,Z6743,Z2660,Z2660⟩⟩,⟨⟨Z485,(R Z4043 u76 76),(R Z7588 u28 28),Z485⟩,⟨(R u71 Z1174 71),(R Z4883 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5610,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z684,(R Z4300 u117 117),Z684,Z684⟩,⟨Z1391,(R Z4995 u100 100),Z1391,Z1391⟩,⟨(R u111 (R u108 Z2220 108) 111),(R (R Z5799 u56 56) u120 120),(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,(R Z7058 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z4371 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),(R (R Z5033 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,(R Z5858 u117 117),Z2313,Z2313⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨Z895,Z4651,Z895,Z895⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6494 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3895 u76 76),Z7437,(R u71 Z365 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1894,Z5475,Z1894,Z1894⟩,⟨Z2735,Z6779,Z2735,Z2735⟩⟩,⟨⟨Z538,Z4099,(R Z7650 u28 28),Z538⟩,⟨(R u121 Z1265 121),Z4927,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5650 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3200 126),(R Z6907 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7084,(R u65 Z29 65)⟩,⟨Z773,Z4431,Z773,Z773⟩,⟨(R u127 Z1589 127),(R Z5196 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2388 126),Z6006,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z290,Z3708,Z7272,Z290⟩,⟨Z930,(R (R (R Z4712 u56 56) u117 117) u120 120),Z930,Z930⟩,⟨Z1757,(R Z5353 u100 100),Z1757,Z1757⟩,⟨(R Z2611 u118 118),Z6654,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3991 u76 76),Z7477,(R u65 Z418 65)⟩,⟨Z1110,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1110,Z1110⟩,⟨(R u54 Z1936 54),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2940 57),Z6801,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z609,Z4218,Z7716,Z609⟩,⟨Z1328,(R Z4948 u117 117),Z1328,Z1328⟩,⟨(R u121 Z2123 121),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z6934,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R Z7131 u28 28),(R u1 Z45 1)⟩,⟨(R Z807 u76 76),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1641,Z5241,Z1641,Z1641⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6138,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3759,Z7309,(R u7 Z316 7)⟩,⟨(R u84 Z999 84),(R Z4744 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R (R Z5387 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2643,Z6729,Z2643,Z2643⟩⟩,⟨⟨Z457,(R Z4019 u76 76),(R Z7529 u28 28),Z457⟩,⟨(R u7 Z1145 7),(R Z4861 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,Z4272,(R Z7768 u28 28),Z657⟩,⟨Z1373,(R Z4977 u93 93),Z1373,Z1373⟩,⟨(R u108 Z2177 108),Z5761,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,Z7183,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R (R Z5289 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2493 108),Z6358,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z333 71),Z3833,Z7381,(R u71 Z333 71)⟩,⟨(R u84 Z1015 84),(R Z4784 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1828,(R Z5426 u93 93),Z1828,Z1828⟩,⟨Z2664,Z6749,Z2664,Z2664⟩⟩,⟨⟨(R Z489 u76 76),Z4059,(R Z7592 u28 28),(R Z489 u76 76)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4887 u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5621 u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6888,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z691,Z4307,Z691,Z691⟩,⟨(R u84 Z1422 84),Z5007,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2224 108),(R (R Z5814 u56 56) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3390,Z7011,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,Z7063,(R u1 Z16 1)⟩,⟨(R u71 Z739 71),(R Z4386 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1547 u93 93),(R Z5038 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3653,Z7231,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z4662 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R Z5327 u93 93),Z1724,Z1724⟩,⟨Z2570,Z6526,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z369 71),Z3939,(R Z7445 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4818 u76 76) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1899,Z5482,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6783 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4111 u56 56) u120 120),Z7668,(R Z544 u76 76)⟩,⟨(R u121 Z1277 121),Z4932,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z6918,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R Z7097 u28 28),(R u65 Z33 65)⟩,⟨Z779,Z4442,Z779,Z779⟩,⟨Z1606,(R (R Z5205 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6030,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z294,Z3715,Z7285,Z294⟩,⟨(R Z941 u20 20),(R (R Z4722 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1761 u100 100),(R (R (R Z5360 u56 56) u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,Z6710,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3996 u76 76) u93 93),Z7494,(R u65 Z427 65)⟩,⟨(R Z1124 u118 118),(R (R Z4841 u76 76) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1951,(R Z5543 u93 93),Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6813,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,(R (R Z4242 u56 56) u120 120),(R Z7741 u28 28),Z625⟩,⟨Z1338,Z4956,Z1338,Z1338⟩,⟨Z2131,(R (R Z5714 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3319,Z6939,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7145,(R u65 Z65 65)⟩,⟨Z811,(R (R Z4543 u56 56) u120 120),Z811,Z811⟩,⟨Z1646,(R Z5249 u100 100),Z1646,Z1646⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6190,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3764,Z7325,(R u71 Z320 71)⟩,⟨(R u84 Z1003 84),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1805,Z5397,Z1805,Z1805⟩,⟨Z2649,Z6734,Z2649,Z2649⟩⟩,⟨⟨Z462,(R Z4024 u76 76),Z7544,Z462⟩,⟨(R u71 Z1158 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6856,Z3018,Z3018⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4278,Z7798,(R (R Z676 u30 30) u46 46)⟩,⟨Z1379,Z4983,Z1379,Z1379⟩,⟨Z2209,(R (R Z5771 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3614,Z7193,(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z4600,Z864,Z864⟩,⟨(R u1 Z1674 1),(R Z5299 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2499 108),Z6374,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u7 Z337 7),Z3854,Z7406,(R u7 Z337 7)⟩,⟨(R u84 Z1019 84),(R Z4788 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z5435,Z1837,Z1837⟩,⟨Z2669,Z6753,Z2669,Z2669⟩⟩,⟨⟨Z493,(R Z4068 u93 93),Z7607,Z493⟩,⟨(R u84 Z1213 84),(R (R Z4894 u76 76) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2031,(R (R Z5629 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u121 Z3060 121),Z6892,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z696,Z4318,Z696,Z696⟩,⟨(R u84 Z1429 84),Z5013,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u111 Z2233 111),Z5823,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3417,Z7037,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7070,(R u65 Z20 65)⟩,⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1556,(R Z5043 u117 117),Z1556,Z1556⟩,⟨(R u111 Z2334 111),Z5970,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨Z247,Z3663,(R Z7250 u28 28),Z247⟩,⟨(R u84 Z906 84),(R (R Z4682 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1735,Z1735⟩,⟨(R Z2584 u58 58),(R Z6550 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3975 u76 76),(R Z7451 u28 28),(R u1 Z389 1)⟩,⟨Z1082,(R (R Z4824 u76 76) u93 93),Z1082,Z1082⟩,⟨(R Z1921 u117 117),(R Z5495 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2847 u56 56) u63 63),Z6787,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z551,Z4116,(R Z7690 u28 28),Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4938 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),(R (R Z5689 u100 100) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3255 127),(R Z6922 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7109,(R u1 Z37 1)⟩,⟨Z788,Z4462,Z788,Z788⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5216,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2431 111),Z6054,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨Z298,Z3722,Z7296,Z298⟩,⟨(R u84 Z947 84),(R Z4735 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z5374,Z1765,Z1765⟩,⟨Z2629,Z6716,Z2629,Z2629⟩⟩,⟨⟨Z436,(R Z4006 u76 76),Z7510,Z436⟩,⟨(R Z1128 u118 118),(R (R Z4847 u76 76) u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,(R Z5549 u93 93),Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z6824,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4247,(R Z7747 u28 28),(R Z646 u93 93)⟩,⟨Z1355,(R Z4962 u117 117),Z1355,Z1355⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5739 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,(R Z6949 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7153,(R u65 Z69 65)⟩,⟨(R u1 Z825 1),Z4559,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1652,(R Z5264 u117 117),Z1652,Z1652⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6226,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨(R u71 Z325 71),Z3795,(R Z7355 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1007 84),(R (R Z4772 u76 76) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u100 100),(R (R Z5405 u56 56) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6739,Z2656,Z2656⟩⟩,⟨⟨Z473,(R (R Z4036 u76 76) u117 117),Z7567,Z473⟩,⟨(R u71 Z1167 71),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6867,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z4284,Z7825,Z680⟩,⟨Z1387,(R Z4987 u117 117),Z1387,Z1387⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5780 u56 56) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3376,Z6985,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,Z7200,(R Z162 u20 20)⟩,⟨Z882,(R (R Z4612 u56 56) u120 120),Z882,Z882⟩,⟨(R u65 Z1694 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3861,Z7416,(R u7 Z341 7)⟩,⟨Z1023,(R Z4793 u76 76),Z1023,Z1023⟩,⟨(R Z1844 u44 44),(R (R Z5450 u100 100) u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6758,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z500,Z4082,Z7625,Z500⟩,⟨(R u84 Z1225 84),(R (R Z4899 u76 76) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,(R Z5634 u117 117),Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6896,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z702,Z4340,Z702,Z702⟩,⟨(R u84 Z1438 84),(R Z5017 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2280 108),Z5838,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3425,Z7044,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7055,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R (R Z4358 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5025 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5850 u56 56) u120 120),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,Z7208,(R u84 Z179 84)⟩,⟨(R u84 Z891 84),(R (R Z4640 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z5316,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6446,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3868,Z7429,(R u71 Z362 71)⟩,⟨Z1044,(R Z4807 u76 76),Z1044,Z1044⟩,⟨Z1882,Z5465,Z1882,Z1882⟩,⟨(R (R Z2713 u100 100) u120 120),Z6771,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z518,Z4091,Z7641,Z518⟩,⟨(R u57 Z1244 57),Z4924,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R Z5643 u117 117),Z2071,Z2071⟩,⟨(R u108 Z3116 108),Z6903,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,Z7077,(R u65 Z26 65)⟩,⟨Z765,(R Z4416 u93 93),Z765,Z765⟩,⟨(R Z1578 u63 63),(R Z5052 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),Z5994,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z287,Z3691,Z7265,Z287⟩,⟨Z915,(R (R Z4699 u56 56) u120 120),Z915,Z915⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨(R Z2607 u118 118),Z6622,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3986 u76 76),Z7469,(R u1 Z401 1)⟩,⟨Z1105,(R Z4832 u76 76),Z1105,Z1105⟩,⟨Z1928,(R (R Z5506 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u127 Z2869 127),Z6795,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z599,Z4210,Z7705,Z599⟩,⟨Z1320,Z4945,Z1320,Z1320⟩,⟨(R u121 Z2117 121),(R Z5696 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6930,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R Z7128 u28 28),(R u1 Z42 1)⟩,⟨Z804,(R Z4486 u100 100),Z804,Z804⟩,⟨Z1638,(R Z5235 u100 100),Z1638,Z1638⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6114,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3741,Z7302,(R u7 Z310 7)⟩,⟨Z969,(R Z4741 u76 76),Z969,Z969⟩,⟨Z1773,(R (R Z5379 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2637,(R Z6721 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z453,(R Z4014 u76 76),(R Z7523 u28 28),Z453⟩,⟨(R u7 Z1139 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u118 118),(R Z5564 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),(R Z6839 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R Z4266 u100 100),(R Z7757 u28 28),Z652⟩,⟨(R Z1365 u28 28),(R Z4971 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,(R (R Z5750 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,Z7173,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z4579 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R (R Z5274 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u111 Z2488 111),Z6342,(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u71 Z330 71),Z3824,Z7375,(R u71 Z330 71)⟩,⟨(R u84 Z1012 84),(R (R Z4780 u76 76) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1822,(R Z5423 u93 93),Z1822,Z1822⟩,⟨Z2661,Z6746,Z2661,Z2661⟩⟩,⟨⟨Z486,(R Z4044 u76 76),(R Z7589 u28 28),Z486⟩,⟨(R u71 Z1175 71),(R Z4884 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5611,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),Z6885,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z686,(R (R Z4302 u56 56) u120 120),Z686,Z686⟩,⟨Z1392,(R (R Z4998 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u111 (R u108 Z2221 108) 111),(R (R Z5804 u56 56) u120 120),(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3385,(R Z6996 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,Z7060,(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R (R Z4375 u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5034,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5860 u56 56) u120 120),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3647,Z7222,(R u7 (R u1 Z205 1) 7)⟩,⟨Z897,Z4652,Z897,Z897⟩,⟨Z1713,Z5321,Z1713,Z1713⟩,⟨(R Z2556 u117 117),Z6502,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z3899,Z7439,(R u71 Z366 71)⟩,⟨(R Z1072 u117 117),(R Z4811 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1895,Z5476,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6780,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4102,(R Z7651 u28 28),(R Z540 u76 76)⟩,⟨(R u121 Z1270 121),Z4928,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u120 120),(R (R Z5659 u100 100) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),Z6910,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R Z7085 u28 28),(R u65 Z30 65)⟩,⟨Z774,Z4434,Z774,Z774⟩,⟨(R u127 Z1597 127),Z5197,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2390 126),Z6010,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z291,Z3710,Z7273,Z291⟩,⟨Z935,(R Z4715 u117 117),Z935,Z935⟩,⟨Z1758,(R Z5355 u100 100),Z1758,Z1758⟩,⟨(R Z2612 u118 118),Z6666,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3992 u76 76),Z7481,(R u65 Z421 65)⟩,⟨Z1113,(R Z4836 u76 76),Z1113,Z1113⟩,⟨Z1937,(R (R Z5524 u93 93) u100 100),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z615,Z4226,(R Z7733 u28 28),Z615⟩,⟨Z1331,(R (R Z4949 u56 56) u120 120),Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),(R Z6936 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R Z7132 u28 28),(R u65 Z62 65)⟩,⟨Z808,Z4532,Z808,Z808⟩,⟨Z1642,(R Z5243 u117 117),Z1642,Z1642⟩,⟨(R u111 Z2449 111),Z6142,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u7 Z317 7),Z3760,(R Z7310 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1000 84),(R Z4745 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1790,Z5390,Z1790,Z1790⟩,⟨Z2645,Z6731,Z2645,Z2645⟩⟩,⟨⟨Z459,(R Z4020 u76 76),Z7532,Z459⟩,⟨(R u7 Z1146 7),(R Z4862 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),(R Z5575 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,Z4274,Z7777,Z663⟩,⟨Z1375,(R Z4979 u100 100),Z1375,Z1375⟩,⟨Z2187,(R (R Z5765 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,Z7189,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z4591,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5292,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,(R Z6362 u28 28),Z2495,Z2495⟩⟩,⟨⟨Z334,Z3835,(R Z7401 u28 28),Z334⟩,⟨(R u84 Z1016 84),(R (R Z4785 u76 76) u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1830,(R (R Z5427 u93 93) u117 117),Z1830,Z1830⟩,⟨Z2665,Z6750,Z2665,Z2665⟩⟩,⟨⟨(R Z490 u76 76),Z4060,(R Z7595 u28 28),(R Z490 u76 76)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4890 u76 76) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2022 71),(R (R Z5622 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6889,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z692,Z4308,Z692,Z692⟩,⟨Z1424,(R Z5008 u117 117),Z1424,Z1424⟩,⟨(R u108 Z2225 108),Z5817,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3412,Z7014,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3451,Z7066,(R u1 Z17 1)⟩,⟨(R u111 (R u71 Z740 71) 111),(R Z4387 u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1553,(R (R Z5039 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u111 Z2323 111),Z5954,(R u111 Z2323 111),(R u111 Z2323 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3656,Z7241,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,(R Z5330 u93 93),Z1726,Z1726⟩,⟨(R u54 Z2573 54),Z6530,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z370 71),Z3947,(R Z7446 u28 28),(R u71 Z370 71)⟩,⟨Z1076,(R (R Z4819 u76 76) u93 93),Z1076,Z1076⟩,⟨Z1902,(R (R Z5485 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6784,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z545,(R (R Z4112 u56 56) u120 120),Z7671,Z545⟩,⟨(R Z1282 u93 93),(R Z4933 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2086 57),(R (R Z5676 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z6919,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7102,(R u65 Z34 65)⟩,⟨Z780,Z4443,Z780,Z780⟩,⟨Z1614,Z5206,Z1614,Z1614⟩,⟨(R u111 Z2428 111),Z6034,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z295,Z3716,Z7293,Z295⟩,⟨(R Z942 u20 20),(R (R Z4723 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u100 100),Z5367,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z6713,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),(R Z3998 u76 76),(R Z7502 u28 28),(R u65 Z428 65)⟩,⟨(R Z1125 u118 118),(R (R Z4843 u76 76) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,(R Z5544 u93 93),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6818,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z626,(R (R Z4243 u56 56) u120 120),(R Z7742 u28 28),Z626⟩,⟨Z1339,Z4958,Z1339,Z1339⟩,⟨Z2136,(R (R Z5722 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,Z7146,(R u65 Z66 65)⟩,⟨(R u1 Z814 1),(R (R Z4544 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,(R (R Z5254 u100 100) u117 117),Z1649,Z1649⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6202,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3775,Z7332,(R u71 Z321 71)⟩,⟨(R u84 Z1004 84),(R Z4749 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1808,(R (R Z5400 u56 56) u120 120),Z1808,Z1808⟩,⟨Z2651,Z6735,Z2651,Z2651⟩⟩,⟨⟨Z463,(R Z4026 u76 76),Z7547,Z463⟩,⟨(R u71 Z1161 71),(R Z4866 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6858,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4279,Z7801,(R (R Z677 u30 30) u46 46)⟩,⟨Z1384,Z4984,Z1384,Z1384⟩,⟨(R (R Z2210 u44 44) u47 47),Z5772,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3372,Z6981,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7194,Z141⟩,⟨Z869,Z4602,Z869,Z869⟩,⟨(R u1 Z1675 1),(R (R Z5300 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2500,Z6382,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z338 7),Z3858,Z7409,(R u7 Z338 7)⟩,⟨(R u84 Z1020 84),(R Z4790 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1839 u44 44),(R Z5439 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z496,Z4071,Z7612,Z496⟩,⟨(R u84 Z1219 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z5630,Z2035,Z2035⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨Z699,(R Z4322 u100 100),Z699,Z699⟩,⟨(R u84 Z1431 84),Z5014,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2269 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3418,Z7038,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7072 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z748 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R (R Z5044 u56 56) u120 120),Z1558,Z1558⟩,⟨(R u111 Z2336 111),Z5974,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨Z268,Z3665,(R Z7252 u28 28),Z268⟩,⟨Z907,(R (R Z4684 u56 56) u120 120),Z907,Z907⟩,⟨Z1737,(R Z5338 u93 93),Z1737,Z1737⟩,⟨Z2589,(R Z6562 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u76 76),Z7461,(R u1 Z392 1)⟩,⟨Z1088,(R (R Z4826 u76 76) u100 100),Z1088,Z1088⟩,⟨(R Z1922 u117 117),(R (R Z5496 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2848 u56 56),Z6788,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z557,Z4192,(R Z7692 u28 28),Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z4939,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2099 57),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6924,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7113,(R u1 Z38 1)⟩,⟨Z794,Z4464,Z794,Z794⟩,⟨Z1633,(R Z5218 u117 117),Z1633,Z1633⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6058,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3733,(R Z7297 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z948 84),(R (R Z4737 u76 76) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,Z5375,Z1767,Z1767⟩,⟨Z2632,Z6717,Z2632,Z2632⟩⟩,⟨⟨Z440,(R Z4008 u76 76),(R Z7512 u28 28),Z440⟩,⟨Z1129,(R Z4849 u76 76),Z1129,Z1129⟩,⟨Z1961,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,Z4248,(R Z7749 u28 28),Z647⟩,⟨Z1358,(R (R Z4963 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5740 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,Z6952,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7156,(R u65 Z70 65)⟩,⟨(R u1 Z827 1),Z4562,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1653,(R (R Z5265 u56 56) u120 120),Z1653,Z1653⟩,⟨(R u111 Z2482 111),Z6294,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u71 Z326 71),Z3799,(R Z7357 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1008 84),(R Z4773 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1816 u100 100),(R (R Z5409 u56 56) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2657,Z6740,Z2657,Z2657⟩⟩,⟨⟨Z476,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7568 u28 28),Z476⟩,⟨(R u71 Z1169 71),(R Z4877 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z5601,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z681,Z4286,Z681,Z681⟩,⟨Z1388,(R (R Z4988 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u111 (R u108 Z2216 108) 111),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3378,Z6990,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3620,Z7201,Z163⟩,⟨Z884,Z4614,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6418,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3862,Z7418,(R u7 Z342 7)⟩,⟨Z1025,(R Z4794 u76 76),Z1025,Z1025⟩,⟨Z1871,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1871,Z1871⟩,⟨Z2694,Z6759,Z2694,Z2694⟩⟩,⟨⟨Z503,Z4083,(R Z7633 u28 28),Z503⟩,⟨(R Z1232 u120 120),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2053 u56 56),(R (R Z5635 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6899,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z703,Z4342,Z703,Z703⟩,⟨(R Z1443 u76 76),(R (R Z5018 u56 56) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5839 u117 117),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3427,Z7046,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,Z7056,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z4362,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),(R (R Z5026 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5854 u56 56) u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3642,Z7210,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z892 84),Z4644,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z5317,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6450,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R Z7434 u28 28),(R u71 Z363 71)⟩,⟨Z1046,(R Z4808 u76 76),Z1046,Z1046⟩,⟨Z1885,(R (R Z5470 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u54 Z2722 54),Z6772,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z519,Z4094,Z7642,Z519⟩,⟨(R u57 Z1245 57),(R Z4925 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5644 u56 56) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3117 108),Z6905,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3475,Z7080,(R u65 Z27 65)⟩,⟨Z770,(R Z4422 u100 100),Z770,Z770⟩,⟨(R u127 Z1586 127),(R (R Z5054 u56 56) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2384 126),Z5998,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z288,Z3696,Z7267,Z288⟩,⟨Z917,(R (R Z4700 u56 56) u120 120),Z917,Z917⟩,⟨Z1755,Z5347,Z1755,Z1755⟩,⟨(R Z2608 u118 118),Z6634,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3988 u76 76),Z7472,(R u1 Z402 1)⟩,⟨Z1107,(R Z4833 u76 76),Z1107,Z1107⟩,⟨Z1931,(R Z5513 u93 93),Z1931,Z1931⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6796 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z603,Z4215,Z7707,Z603⟩,⟨Z1322,Z4946,Z1322,Z1322⟩,⟨(R u121 Z2119 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6932,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R Z7129 u28 28),(R u1 Z43 1)⟩,⟨(R Z805 u76 76),(R Z4494 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1639,Z5238,Z1639,Z1639⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6122,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3756,Z7305,(R u7 Z314 7)⟩,⟨(R u84 Z997 84),(R Z4742 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,Z5380,Z1779,Z1779⟩,⟨Z2640,Z6724,Z2640,Z2640⟩⟩,⟨⟨Z455,(R Z4017 u76 76),(R Z7524 u28 28),Z455⟩,⟨(R u7 Z1141 7),(R Z4859 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6840 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R Z4267 u100 100),(R Z7761 u28 28),Z653⟩,⟨Z1369,(R Z4972 u93 93),Z1369,Z1369⟩,⟨(R u108 Z2173 108),Z5753,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3341,Z6964,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,Z7176,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4580 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,Z5275,Z1658,Z1658⟩,⟨(R u111 Z2489 111),Z6350,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u71 Z331 71),Z3825,Z7377,(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1824,(R Z5424 u93 93),Z1824,Z1824⟩,⟨Z2662,Z6747,Z2662,Z2662⟩⟩,⟨⟨(R Z487 u76 76),Z4056,(R Z7590 u28 28),(R Z487 u76 76)⟩,⟨Z1182,(R (R Z4885 u76 76) u117 117),Z1182,Z1182⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5614 u56 56) u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,(R (R Z4303 u56 56) u120 120),Z689,Z689⟩,⟨Z1393,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1393,Z1393⟩,⟨(R u111 (R u108 Z2222 108) 111),(R (R Z5808 u56 56) u120 120),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3386,(R Z6999 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,Z7061,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4383 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),Z5036,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3649,Z7227,(R u7 (R u1 Z206 1) 7)⟩,⟨Z899,Z4654,Z899,Z899⟩,⟨Z1714,Z5322,Z1714,Z1714⟩,⟨Z2560,Z6506,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z367 71),Z3907,Z7442,(R u71 Z367 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4813 u76 76) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1897,(R Z5477 u117 117),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6781,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4108 u117 117),Z7660,(R Z541 u76 76)⟩,⟨(R u121 Z1271 121),Z4930,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),Z6912,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7090,(R u65 Z31 65)⟩,⟨Z777,Z4435,Z777,Z777⟩,⟨(R u127 Z1598 127),Z5198,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2391 126),Z6022,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z292,Z3712,Z7276,Z292⟩,⟨(R Z938 u20 20),(R Z4716 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5357 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6682,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3994 u76 76) u93 93),Z7488,(R u65 Z422 65)⟩,⟨Z1116,(R (R Z4838 u76 76) u100 100),Z1116,Z1116⟩,⟨(R u54 Z1940 54),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4227,(R Z7734 u28 28),Z620⟩,⟨Z1336,Z4950,Z1336,Z1336⟩,⟨(R u121 Z2126 121),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R Z7135 u28 28),(R u65 Z63 65)⟩,⟨(R Z809 u76 76),(R Z4540 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1643,(R (R Z5244 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2454,Z6150,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z318 71),Z3762,Z7320,(R u71 Z318 71)⟩,⟨(R u84 Z1001 84),(R Z4746 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R (R Z5394 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2646,Z6732,Z2646,Z2646⟩⟩,⟨⟨Z460,(R Z4022 u76 76),Z7539,Z460⟩,⟨(R u7 Z1148 7),(R Z4863 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4275,Z7780,(R Z673 u30 30)⟩,⟨Z1376,Z4981,Z1376,Z1376⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨Z3355,Z6975,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,Z7190,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z4594,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1668 1),(R (R Z5295 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2497 108),Z6366,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3837,Z7403,(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z4786 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1831,Z1831⟩,⟨Z2666,Z6751,Z2666,Z2666⟩⟩,⟨⟨Z491,Z4064,(R Z7596 u28 28),Z491⟩,⟨(R u84 Z1209 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5625,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3058 121),Z6890,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,(R Z4315 u93 93),Z693,Z693⟩,⟨(R u84 Z1425 84),(R (R Z5009 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u111 Z2226 111),(R (R Z5820 u56 56) u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3413,Z7017,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7068,(R u1 Z18 1)⟩,⟨(R u71 Z742 71),(R Z4390 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5040,Z1554,Z1554⟩,⟨Z2330,Z5958,Z2330,Z2330⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3658,Z7243,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z904 84),Z4667,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,(R Z5332 u93 93),Z1729,Z1729⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z386,(R (R Z3963 u56 56) u120 120),(R Z7447 u28 28),Z386⟩,⟨Z1077,(R (R Z4820 u76 76) u93 93),Z1077,Z1077⟩,⟨Z1919,Z5489,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6785,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z547,Z4114,Z7680,Z547⟩,⟨Z1288,(R (R Z4934 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6920,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7107,Z35⟩,⟨Z783,Z4450,Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5210 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2429 111),Z6046,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z296,Z3718,Z7294,Z296⟩,⟨Z943,(R (R Z4724 u56 56) u120 120),Z943,Z943⟩,⟨Z1763,(R Z5369 u117 117),Z1763,Z1763⟩,⟨Z2625,Z6714,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z430 65),(R Z3999 u76 76),Z7505,(R u65 Z430 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1955,(R Z5545 u93 93),Z1955,Z1955⟩,⟨(R u121 Z2949 121),Z6821,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z629,(R (R Z4244 u56 56) u120 120),(R Z7743 u28 28),Z629⟩,⟨Z1340,Z4960,Z1340,Z1340⟩,⟨Z2145,(R (R Z5729 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3322,Z6941,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,Z7147,(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z4547,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1650,Z1650⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),Z6206,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3780,Z7334,(R u71 Z322 71)⟩,⟨(R u84 Z1005 84),(R Z4768 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1813 u100 100),Z5403,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,Z6737,Z2652,Z2652⟩⟩,⟨⟨Z465,(R Z4027 u76 76),Z7550,Z465⟩,⟨(R u71 Z1163 71),(R Z4869 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z5590 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6861,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4282,Z7803,(R (R Z678 u30 30) u46 46)⟩,⟨Z1385,Z4985,Z1385,Z1385⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5775 u117 117),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3373,(R Z6982 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3616,Z7195,Z156⟩,⟨Z873,(R Z4608 u117 117),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6394,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z339 7),Z3859,(R Z7413 u28 28),(R u7 Z339 7)⟩,⟨(R u84 Z1021 84),(R Z4791 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1842 u44 44),(R (R Z5440 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2680,Z6756,Z2680,Z2680⟩⟩,⟨⟨Z497,(R Z4074 u100 100),Z7613,Z497⟩,⟨(R u84 Z1220 84),(R Z4896 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6894,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z700,Z4330,Z700,Z700⟩,⟨Z1433,Z5015,Z1433,Z1433⟩,⟨(R u108 Z2271 108),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3422,Z7041,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,Z7074,(R u65 Z22 65)⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1559,(R Z5047 u117 117),Z1559,Z1559⟩,⟨(R Z2346 u125 125),Z5978,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z269,Z3670,(R Z7255 u28 28),Z269⟩,⟨Z908,Z4686,Z908,Z908⟩,⟨Z1738,Z5342,Z1738,Z1738⟩,⟨Z2590,Z6594,Z2590,Z2590⟩⟩,⟨⟨(R u1 Z395 1),(R Z3982 u76 76),Z7463,(R u1 Z395 1)⟩,⟨(R u54 Z1089 54),(R Z4827 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1923 u117 117),(R Z5499 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6791,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4196,(R Z7695 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4940 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),(R Z5693 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6925,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R Z7118 u28 28),(R u1 Z39 1)⟩,⟨Z798,(R Z4474 u100 100),Z798,Z798⟩,⟨Z1634,(R (R Z5219 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6062 u28 28),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3735,Z7299,(R u7 Z305 7)⟩,⟨(R u84 Z950 84),(R Z4738 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,Z5376,Z1768,Z1768⟩,⟨Z2633,Z6718,Z2633,Z2633⟩⟩,⟨⟨Z443,(R Z4010 u76 76),Z7515,Z443⟩,⟨(R u7 Z1132 7),(R Z4853 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R Z5559 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4256,(R Z7752 u28 28),(R Z649 u93 93)⟩,⟨Z1361,Z4964,Z1361,Z1361⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5744 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3328,Z6954,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7158,(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4570,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,Z5266,Z1654,Z1654⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6306,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨(R u71 Z327 71),Z3818,(R Z7360 u28 28),(R u71 Z327 71)⟩,⟨(R u84 Z1009 84),(R Z4774 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1817,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1817,Z1817⟩,⟨Z2658,Z6741,Z2658,Z2658⟩⟩,⟨⟨Z483,(R Z4041 u76 76),(R Z7578 u28 28),Z483⟩,⟨(R u71 Z1171 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z6869,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,Z4292,Z682,Z682⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨(R u108 Z2217 108),(R (R Z5786 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3380,(R Z6993 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3632,Z7203,(R Z164 u20 20)⟩,⟨(R Z885 u20 20),Z4616,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6422,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3863,Z7421,(R u7 Z343 7)⟩,⟨Z1028,(R (R Z4795 u76 76) u117 117),Z1028,Z1028⟩,⟨Z1873,Z5458,Z1873,Z1873⟩,⟨(R u84 Z2696 84),Z6762,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z509,Z4084,Z7634,Z509⟩,⟨Z1235,Z4921,Z1235,Z1235⟩,⟨(R Z2054 u56 56),Z5636,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u108 Z3105 108),Z6900,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,Z4343,Z704,Z704⟩,⟨Z1461,Z5019,Z1461,Z1461⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z5840 u56 56) u120 120),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3428,Z7048,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3439,Z7057,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),Z4364,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5029,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2295,Z2295⟩⟩,⟨⟨Z194,Z3644,(R Z7217 u28 28),Z194⟩,⟨(R u84 Z894 84),Z4650,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z5319,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6486,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3881,Z7436,(R u71 Z364 71)⟩,⟨Z1049,(R (R Z4809 u76 76) u117 117),Z1049,Z1049⟩,⟨Z1893,Z5473,Z1893,Z1893⟩,⟨(R u54 Z2729 54),Z6774,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z535,Z4095,(R Z7647 u28 28),Z535⟩,⟨(R u57 Z1248 57),Z4926,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u100 100),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3119,Z6906,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7083,(R u65 Z28 65)⟩,⟨Z771,Z4430,Z771,Z771⟩,⟨(R u127 Z1588 127),Z5195,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2386 126),Z6002,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z289,Z3707,Z7270,Z289⟩,⟨Z928,(R (R (R Z4711 u56 56) u117 117) u120 120),Z928,Z928⟩,⟨Z1756,(R (R Z5349 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2610,Z6646,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z415 65),(R Z3990 u76 76),Z7474,(R u65 Z415 65)⟩,⟨Z1108,(R (R Z4834 u76 76) u117 117),Z1108,Z1108⟩,⟨(R u54 Z1934 54),(R Z5514 u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2939 57),Z6799,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z606,Z4216,Z7713,Z606⟩,⟨Z1326,Z4947,Z1326,Z1326⟩,⟨(R u121 Z2121 121),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6933,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R Z7130 u28 28),(R u1 Z44 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1640,Z5240,Z1640,Z1640⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6126,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3758,Z7308,(R u7 Z315 7)⟩,⟨(R u84 Z998 84),(R Z4743 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z5384,Z1787,Z1787⟩,⟨Z2642,Z6726,Z2642,Z2642⟩⟩,⟨⟨Z456,(R Z4018 u76 76),(R Z7526 u28 28),Z456⟩,⟨(R u7 Z1143 7),(R Z4860 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),(R Z5570 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6841 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,Z4271,(R Z7762 u28 28),Z654⟩,⟨Z1372,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1372,Z1372⟩,⟨(R u108 Z2175 108),(R (R Z5758 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3595,Z7181,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5282 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u108 Z2491 108),Z6354,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3830,Z7378,(R u71 Z332 71)⟩,⟨(R u84 Z1014 84),(R Z4782 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1825,(R Z5425 u93 93),Z1825,Z1825⟩,⟨Z2663,Z6748,Z2663,Z2663⟩⟩,⟨⟨(R Z488 u76 76),Z4058,(R Z7591 u28 28),(R Z488 u76 76)⟩,⟨(R Z1203 u20 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z5620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6887,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z690,Z4306,Z690,Z690⟩,⟨Z1421,Z5006,Z1421,Z1421⟩,⟨(R u108 Z2223 108),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3388,(R Z7000 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7062,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4384 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5037,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5866 u56 56) u120 120),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3651,(R Z7228 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),(R Z4658 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,(R (R Z5324 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u54 Z2567 54),Z6514,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3931,(R Z7444 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4816 u76 76) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1898,(R (R Z5478 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6782,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4110 u56 56) u120 120),Z7662,(R Z543 u76 76)⟩,⟨(R u121 Z1276 121),Z4931,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5661 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3205 126),Z6917,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7095,(R u65 Z32 65)⟩,⟨Z778,Z4439,Z778,Z778⟩,⟨(R Z1600 u93 93),(R Z5204 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2393 126),Z6026,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z293,Z3713,Z7278,Z293⟩,⟨(R Z940 u20 20),(R (R Z4721 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1760 u100 100),(R (R Z5359 u100 100) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,Z6686,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3995 u76 76) u93 93),(R Z7491 u28 28),(R u65 Z424 65)⟩,⟨Z1119,(R (R Z4839 u76 76) u100 100),Z1119,Z1119⟩,⟨(R u54 Z1943 54),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z2946 57),Z6811,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,Z4228,(R Z7739 u28 28),Z621⟩,⟨Z1337,(R Z4952 u93 93),Z1337,Z1337⟩,⟨(R u121 Z2128 121),Z5711,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z6938,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7140,(R u65 Z64 65)⟩,⟨(R Z810 u76 76),(R (R Z4542 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1644,(R Z5247 u100 100),Z1644,Z1644⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6162,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R Z7322 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1002 84),(R (R Z4747 u76 76) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,Z5395,Z1803,Z1803⟩,⟨Z2647,Z6733,Z2647,Z2647⟩⟩,⟨⟨Z461,(R Z4023 u76 76),Z7541,Z461⟩,⟨(R u7 Z1149 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6849,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4276,Z7789,(R (R Z675 u30 30) u46 46)⟩,⟨Z1378,Z4982,Z1378,Z1378⟩,⟨Z2204,Z5768,Z2204,Z2204⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R Z7192 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z4595,Z859,Z859⟩,⟨(R u1 Z1672 1),Z5298,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2498 108),Z6370,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z336 7),Z3840,Z7404,(R u7 Z336 7)⟩,⟨(R u84 Z1018 84),(R (R Z4787 u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,(R Z5429 u93 93),Z1834,Z1834⟩,⟨Z2668,Z6752,Z2668,Z2668⟩⟩,⟨⟨(R Z492 u76 76),(R Z4067 u93 93),Z7598,(R Z492 u76 76)⟩,⟨Z1210,(R Z4892 u76 76),Z1210,Z1210⟩,⟨Z2030,Z5626,Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z6891 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z695,(R Z4316 u93 93),Z695,Z695⟩,⟨Z1427,Z5010,Z1427,Z1427⟩,⟨(R u111 Z2232 111),Z5821,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3415,Z7020,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7069,(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z4391 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,Z5042,Z1555,Z1555⟩,⟨(R u111 Z2332 111),Z5962,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R Z7249 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z905 84),Z4676,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R Z5333 u93 93),Z1734,Z1734⟩,⟨(R u54 Z2579 54),(R Z6542 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z387,(R Z3974 u76 76),(R Z7448 u28 28),Z387⟩,⟨Z1079,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z1079,Z1079⟩,⟨(R Z1920 u117 117),(R (R Z5491 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6786,Z2825,Z2825⟩⟩,⟨⟨Z548,Z4115,(R Z7689 u28 28),Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4937,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5680 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z6921,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7108 u28 28),(R u1 Z36 1)⟩,⟨Z787,(R (R Z4458 u56 56) u120 120),Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5211,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6050,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨Z297,Z3719,Z7295,Z297⟩,⟨(R u84 Z945 84),(R Z4734 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1764 u100 100),(R (R Z5370 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2626,Z6715,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4002 u76 76) u100 100),Z7507,(R u65 Z431 65)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1957,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,Z4246,(R Z7746 u28 28),Z632⟩,⟨Z1341,Z4961,Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5732,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z6944,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,Z7150,(R u65 Z68 65)⟩,⟨(R u1 Z823 1),Z4555,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1651,Z5262,Z1651,Z1651⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6214,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3789,Z7346,(R u71 Z324 71)⟩,⟨(R u84 Z1006 84),(R Z4771 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1814 u100 100),(R Z5404 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z472,(R Z4030 u76 76),Z7559,Z472⟩,⟨(R u71 Z1165 71),(R (R Z4872 u76 76) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z5591 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6864,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,Z4283,Z7810,Z679⟩,⟨Z1386,Z4986,Z1386,Z1386⟩,⟨(R Z2213 u44 44),(R (R Z5776 u56 56) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,Z6983,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3618,Z7197,Z159⟩,⟨Z881,(R (R Z4610 u56 56) u120 120),Z881,Z881⟩,⟨(R u65 Z1692 65),(R (R Z5304 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6406,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3860,Z7415,(R u7 Z340 7)⟩,⟨(R u84 Z1022 84),(R Z4792 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1843 u44 44),(R Z5446 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6757,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z499,(R Z4076 u100 100),Z7616,Z499⟩,⟨Z1222,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z1222,Z1222⟩,⟨Z2048,Z5633,Z2048,Z2048⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6895,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z701,Z4331,Z701,Z701⟩,⟨(R u84 Z1435 84),Z5016,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2274 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3424,(R Z7043 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,Z7075,(R u65 Z23 65)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z4413 u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1564,(R (R Z5048 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u126 Z2377 126),Z5986,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z270,Z3689,Z7258,Z270⟩,⟨Z909,Z4687,Z909,Z909⟩,⟨Z1743,Z5344,Z1743,Z1743⟩,⟨Z2596,Z6602,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z396 1),(R Z3983 u76 76),Z7466,(R u1 Z396 1)⟩,⟨Z1103,(R Z4828 u76 76),Z1103,Z1103⟩,⟨Z1924,(R (R Z5500 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2850 u56 56) u63 63),Z6792,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4199 u93 93),(R Z7696 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1315,Z4943,Z1315,Z1315⟩,⟨(R u121 Z2112 121),(R (R Z5694 u100 100) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6926,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7119,(R u1 Z40 1)⟩,⟨Z799,(R Z4478 u100 100),Z799,Z799⟩,⟨Z1635,(R Z5229 u93 93),Z1635,Z1635⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6082,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3737,Z7300,(R u7 Z306 7)⟩,⟨(R u84 Z952 84),(R (R Z4739 u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,Z5377,Z1770,Z1770⟩,⟨Z2634,Z6719,Z2634,Z2634⟩⟩,⟨⟨Z446,(R Z4011 u76 76),Z7517,Z446⟩,⟨(R u7 Z1135 7),(R Z4854 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,(R Z5560 u93 93),Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4260 u93 93),(R Z7753 u28 28),(R Z650 u93 93)⟩,⟨(R Z1363 u28 28),(R Z4966 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2164 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z87,Z3579,Z7165,Z87⟩,⟨(R u65 Z843 65),(R Z4576 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,Z5271,Z1655,Z1655⟩,⟨(R u111 (R u108 Z2486 108) 111),Z6322,(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩⟩,⟨⟨(R u71 Z328 71),Z3821,Z7370,(R u71 Z328 71)⟩,⟨(R u84 Z1010 84),(R Z4777 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,(R (R Z5415 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨Z484,(R Z4042 u76 76),Z7581,Z484⟩,⟨(R u71 Z1172 71),(R Z4881 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5609,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6876,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z683,Z4294,Z683,Z683⟩,⟨Z1390,(R Z4992 u100 100),Z1390,Z1390⟩,⟨(R u108 Z2219 108),(R (R Z5793 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3382,(R Z6994 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3633,Z7204,(R Z165 u20 20)⟩,⟨(R Z887 u20 20),Z4623,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z5314,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z6430,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3864,Z7426,(R u7 Z344 7)⟩,⟨Z1032,(R (R (R Z4796 u56 56) u76 76) u120 120),Z1032,Z1032⟩,⟨Z1876,(R Z5460 u117 117),Z1876,Z1876⟩,⟨(R u84 Z2701 84),Z6764,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z514,Z4086,Z7636,Z514⟩,⟨(R u57 Z1239 57),Z4922,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),(R Z5639 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u108 Z3107 108),Z6901,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z705,Z4350,Z705,Z705⟩,⟨(R (R Z1469 u30 30) u61 61),Z5023,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5844 u56 56) u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3430,Z7051,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38174 ok38174)
