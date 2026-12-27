import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819211) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 105565330604086) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 16442982432) (lf 1613893) (lf 1613893)) (node (lf 2007221) (lf 7453205266386399789082) (lf 2007221) (lf 2007221))) (node (node (lf 221195) (lf 774702706844860440) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 139652339056726) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121510062301387) (lf 16443228222) (lf 121510062301387) (lf 121510062301387)) (node (lf 3260681) (lf 12349374500) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 12214255644) (lf 1812127763) (lf 1812127763)) (node (lf 1369129474381430800) (lf 9371927890719907987540) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098999269653364884) (lf 114358336749576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3522871) (lf 15973417070) (lf 3522871) (lf 3522871))) (node (node (lf 84122774184073) (lf 139649520484396) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1103490769752735756) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 7453223277486374420500) (lf 7181475939) (lf 7181475939)) (lf 3187075))) (node (node (node (lf 1597575) (lf 105559827677195) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 954863183272247350) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1130496976098770982) (lf 56629748359235) (lf 56629748359235)) (node (lf 25233924214) (lf 7453340374375221149722) (lf 25233924214) (lf 25233924214))) (node (node (lf 918813498284261508) (lf 10201366552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 983142) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130517869235929162) (lf 7449747535) (lf 7449747535)) (node (lf 3227927) (lf 7453340380972290916390) (lf 3227927) (lf 3227927))) (node (node (lf 29139004465171) (lf 105559827677212) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 1144031961552830550) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 7010456379322219577356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227975) (lf 13959413840) (lf 3227975) (lf 3227975))) (node (node (lf 50029859659795) (lf 981879283612598316) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115691372719) (lf 1103492969312894996) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181262891) (lf 8781442893991406600212) (lf 7181262891) (lf 7181262891)) (lf 810731504870522904))) (node (node (node (lf 2483200005) (lf 117656804851798) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 100063612059702) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 1130507971483648042) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826438225983) (lf 91270202834976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 954846691000483864) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 9371954901322555981888) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750363153) (lf 7453151213295266594824) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178785) (lf 108863060230186) (lf 3178785) (lf 3178785))) (node (node (lf 954846693886673028) (lf 1008923970718318620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 139646433427558) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804045) (lf 855785093665898508) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 1130512368188047382) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114718415) (lf 7305604289999667413014) (lf 17114718415) (lf 17114718415)) (lf 11543085063))) (node (node (node (lf 188423) (lf 7114375175) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 117661435084876) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 16443113520) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3162371) (lf 107762877497376) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 1143997876692402200) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 954875277900152908) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 882806691161735176) (lf 14430150867) (lf 14430150867)) (node (lf 3244331) (lf 11811930160) (lf 3244331) (lf 3244331))) (node (node (lf 118209782210711) (lf 98967589650476) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1130517864806744072) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 6272568606372032331796) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162479)) (node (node (lf 12819095703) (lf 8043699249423435006004) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 1103492969715548186) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 12349259798) (lf 2023669) (lf 2023669)) (lf 98965107179572)))) (node (node (node (node (lf 286731) (lf 868359) (lf 286731) (lf 286731)) (node (lf 864779649745617040) (lf 119858981978166) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042054213) (lf 1130494776941264932) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147479) (lf 7305658335394219212826) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269899) (lf 810731502521712664) (lf 1269899) (lf 1269899)) (node (lf 10994736874783114616842) (lf 14630600794) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114912724033677) (lf 1103490773510832196) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244301) (lf 7674755351953225105444) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 13690830876) (lf 5570256915) (lf 5570256915)) (node (lf 1450159) (lf 116555346919508) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 5903624713299868942348) (lf 1761367) (lf 1761367)) (node (lf 3277119) (lf 111063425695806) (lf 3277119) (lf 3277119))) (node (node (lf 101715094462601) (lf 94564711465004) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 16442818572) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 7305658332095684329492) (lf 6778560549) (lf 6778560549)) (lf 3383707))) (node (node (node (lf 1335443) (lf 105562176946240) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 963870382929657910) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 1130511269750145062) (lf 56630151012419) (lf 56630151012419)) (node (lf 2056411) (lf 107762474844186) (lf 2056411) (lf 2056411))) (node (node (lf 139271) (lf 7896071238244798824472) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 17046683768) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (node (lf 3424537) (lf 8781541983078813581350) (lf 3424537) (lf 3424537))) (node (node (lf 46731190542357) (lf 112155286896668) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 119853881786458) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 828750301761896460) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457353)) (node (node (lf 10404368998033136959498) (lf 94564845912108) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117023) (lf 137998642167828) (lf 140200686117023) (lf 140200686117023)) (node (lf 876621) (lf 104463537258516) (lf 876621) (lf 876621)) (lf 83571944226840))) (node (node (node (lf 10000343173) (lf 1144034161448697946) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 119859653066816) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1130514568553513002) (lf 44535120437257) (lf 44535120437257)) (node (lf 140204310388927) (lf 7453277327278972731424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433759) (lf 8265105198911463276568) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1144019866924957760) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 7453178234893030866952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293473) (lf 8781559999676346351658) (lf 3293473) (lf 3293473))) (node (node (lf 954862087250813060) (lf 119853881704476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 1130488177992351752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701915) (lf 12349177868) (lf 69825498701915) (lf 69825498701915)) (lf 3244383)) (node (node (lf 6375612447) (lf 119858847760436) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 16845553686) (lf 106115691389105) (lf 106115691389105)) (node (lf 1958097) (lf 7305631311597431685142) (lf 1958097) (lf 1958097)) (lf 94567328956460))) (node (node (node (lf 1237127) (lf 774702701744455704) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 13691076684) (lf 1515687) (lf 1515687)) (node (lf 8043708269824413548682) (lf 138001461477438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3227907) (lf 111061412429856) (lf 3227907) (lf 3227907))) (node (node (lf 10805715085) (lf 1008900880973791260) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 981896875664425036) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 12349145096) (lf 14698602707) (lf 14698602707)) (node (lf 3211569) (lf 891820490707484740) (lf 3211569) (lf 3211569))) (node (node (lf 7896026205551489900678) (lf 810742498040643628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 1130534357481406472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818464) (lf 8781325800401094754324) (lf 193520556818464) (lf 193520556818464)) (lf 3482023)) (node (node (lf 18143888220177) (lf 954862083760619572) (lf 18143888220177) (lf 18143888220177)) (node (lf 5033730115) (lf 137999044821018) (lf 5033730115) (lf 5033730115)) (node (lf 2056439) (lf 107762206408726) (lf 2056439) (lf 2056439)) (lf 100062269456391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 983047) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 12214796342) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289221) (lf 1130507971080994852) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523800631) (lf 93468823470106) (lf 8523800631) (lf 8523800631))) (node (node (lf 42334217805837) (lf 9371756720948718764056) (lf 42334217805837) (lf 42334217805837)) (node (lf 95669055742090) (lf 15033253984) (lf 95669055742090) (lf 95669055742090)) (node (lf 936861435992506508) (lf 138001863393348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211535) (lf 11006623780) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 819228) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 981902373625217110) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248573974) (lf 7231790286609372577804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3440961) (lf 114362363281476) (lf 3440961) (lf 3440961))) (node (node (lf 101715631349897) (lf 9371864818334892130348) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211759) (lf 1130488178797658132) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 6494019607249497178132) (lf 61029808136231) (lf 61029808136231)) (lf 100064618266635))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1008906378800791606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1130514568285077542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2105589) (lf 111061009776666) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 83569997840408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 954868680830386240) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 2007134) (lf 14027448519) (lf 14027448519)) (node (lf 3244315) (lf 130853024677926) (lf 3244315) (lf 3244315))) (node (node (lf 99516071190675) (lf 112156897542172) (lf 99516071190675) (lf 99516071190675)) (node (lf 819754100241744018) (lf 1144034160576086106) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020867820175514) (lf 7453223273088327909388) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3244363)) (node (node (lf 981871590588432522) (lf 1144008871808647212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287656622) (lf 1130493676490096662) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 630829) (lf 7453376399873705295892) (lf 630829) (lf 630829)) (lf 100064618266652))) (node (node (node (lf 11074117765) (lf 123154362876000) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 12885884992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130534359763107882) (lf 1663051) (lf 1663051)) (node (lf 1153061709118554302) (lf 891813892027105312) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1187857) (lf 9371927857734559154200) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1008923970718318664) (lf 3154468903) (lf 3154468903)) (node (lf 14027432081) (lf 7674566185375712411656) (lf 14027432081) (lf 14027432081)) (node (lf 3162407) (lf 7453340386469849055280) (lf 3162407) (lf 3162407))) (node (node (lf 47832447000599) (lf 123152416636956) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 1130496974085505032) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 7305793435686459179020) (lf 69825498701903) (lf 69825498701903)) (lf 3375457)) (node (node (lf 4228112407) (lf 12080463924) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 1130493676758532122) (lf 141300197744801) (lf 141300197744801)) (node (lf 2105521) (lf 7453232285785140805654) (lf 2105521) (lf 2105521)) (lf 819754097288069172))) (node (node (node (lf 40133852209157) (lf 83569729044504) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450149) (lf 14227898452) (lf 1450149) (lf 1450149)) (node (lf 981897982089117834) (lf 2007224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 1144008871808172060) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 9371954907919625748556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 104462731952136) (lf 1744981) (lf 1744981)) (node (lf 3375413) (lf 13289062470) (lf 3375413) (lf 3375413))) (node (node (lf 13745439023113) (lf 819749697295401004) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1130491476795719692) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345375905) (lf 6272613642368306118676) (lf 141302345375905) (lf 141302345375905)) (lf 3252619)) (node (node (lf 35736342700049) (lf 9371900851529957670964) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161584323) (lf 1130496975696117792) (lf 14161584323) (lf 14161584323)) (node (lf 2056419) (lf 909809594409762838) (lf 2056419) (lf 2056419)) (lf 100064618807350)))) (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 8043699250522946633782) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 1130517866685792292) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114783959) (lf 855785094605422618) (lf 17114783959) (lf 17114783959))) (node (node (lf 112709673787525) (lf 105563317338136) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 868452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 16443293766) (lf 1695823) (lf 1695823)) (node (lf 3195157) (lf 96768163708966) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 17046683676) (lf 14161240211) (lf 14161240211)) (node (lf 1581233) (lf 117654858530902) (lf 1581233) (lf 1581233)) (node (lf 118211594469526) (lf 7305586270103599759372) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178821) (lf 13288325190) (lf 3178821) (lf 3178821))) (node (node (lf 828750302635278472) (lf 963864884968865836) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732417495893667069982) (lf 1130500273425743892) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400238163494748198) (lf 7231916391796985692180) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9060679691))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 100063612010550) (lf 11611185315) (lf 11611185315)) (node (lf 963883583311200390) (lf 137999850127398) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007229) (lf 7453223284083444187168) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 918817893981454360) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 981890278997311552) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 138004682096734) (lf 16040714439) (lf 16040714439)) (node (lf 3391773) (lf 12349423658) (lf 3391773) (lf 3391773))) (node (node (lf 117108257235077) (lf 116555078336540) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347742228) (lf 1144037459110953056) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853205) (lf 828755799320117260) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 18143888187405) (lf 7896026217641687826484) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019320927797406) (lf 138001058545686) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69826438324303) (lf 114359142055956) (lf 69826438324303) (lf 69826438324303)) (lf 117656804573212))) (node (node (node (lf 13221798021) (lf 9060679780) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 819272) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1103490772168654896) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249067201) (lf 101165807943712) (lf 17249067201) (lf 17249067201))) (node (node (lf 5435957261) (lf 9371954879332323426328) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 119854821228616) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 7453232278088559411208) (lf 5839167571) (lf 5839167571)) (node (lf 3309863) (lf 108863462883376) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 139646433263644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 1130511267736879112) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 114358605185036) (lf 69825364418639) (lf 69825364418639)) (lf 3514795)) (node (node (lf 10805829783) (lf 864790091213045812) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 138001058578458) (lf 141300197630113) (lf 141300197630113)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899)) (lf 963869285364187188))) (node (node (node (lf 9740205143287027277830) (lf 6641602569237720039448) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 119861129461846) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1130511271360757822) (lf 44535388921869) (lf 44535388921869)) (node (lf 3383707) (lf 828759099465662500) (lf 3383707) (lf 3383707))) (node (node (lf 14027202705) (lf 98962892029980) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 1144026463994724428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 108860778528776) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522869) (lf 13960151120) (lf 3522869) (lf 3522869))) (node (node (lf 1261021641035644936) (lf 119858310889516) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719513) (lf 1130500272888872972) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214430625952) (lf 7453205263087864905748) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3449251)) (node (node (lf 87046201075363972919787536) (lf 98963160858676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 1130511269347491872) (lf 15235342531) (lf 15235342531)) (node (lf 1859763) (lf 130851950936086) (lf 1859763) (lf 1859763)) (lf 13690830855))))) (node (node (node (node (node (lf 286725) (lf 1138788) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 112162400469046) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734143692867) (lf 16845635616) (lf 46734143692867) (lf 46734143692867)) (node (lf 2023543) (lf 87971265249306) (lf 2023543) (lf 2023543))) (node (node (lf 352267) (lf 98966247473176) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 16845881406) (lf 114912724082829) (lf 114912724082829)) (node (lf 3293449) (lf 7305766427282834440228) (lf 3293449) (lf 3293449))) (node (node (lf 3422740499) (lf 100062269456412) (lf 3422740499) (lf 3422740499)) (node (lf 1369129474381414416) (lf 116555346903124) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1098995421161226388) (lf 9127575560) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162431) (lf 7305793463174249873470) (lf 3162431) (lf 3162431))) (node (node (lf 101715094462613) (lf 864785693166534700) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 1130512367516958732) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 6272640663966070390804) (lf 7181492323) (lf 7181492323)) (lf 3219847))) (node (node (node (lf 1204363) (lf 105562445217856) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 954863183674900534) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1130500274633703462) (lf 47834058006599) (lf 47834058006599)) (node (lf 25233924214) (lf 104463939911706) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 10201415704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 17046683750) (lf 3288703013) (lf 3288703013)) (node (lf 5302214727) (lf 16443326538) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 107763280150566) (lf 3277079) (lf 3277079))) (node (node (lf 46731190509587) (lf 105559961894940) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187619) (lf 117655798104150) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (node (lf 3293511) (lf 15972810846) (lf 3293511) (lf 3293511))) (node (node (lf 10404098780955983101962) (lf 981879283881033772) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 1130514567077117972) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 855785094202769428) (lf 61030076604459) (lf 61030076604459)) (lf 954846692946640920))) (node (node (node (lf 4630683653) (lf 119853881704455) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 1144014369366818870) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1130511270018580522) (lf 44535120453701) (lf 44535120453701)) (node (lf 1720444884563640414) (lf 7453250305681208459296) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 954846691940007960) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 105559962189888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 81372987424776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211553) (lf 7674755355251759988778) (lf 3211553) (lf 3211553))) (node (node (lf 954862087250813074) (lf 117654455762972) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 1130480481410842632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008927827197329612) (lf 891813890684928012) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359067)) (node (node (lf 2214846491) (lf 12080185396) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 1130514567211335702) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114718383) (lf 7453178242589612261398) (lf 17114718383) (lf 17114718383)) (lf 11543863340))) (node (node (node (lf 319495) (lf 9329000550) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 119860458373196) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 16845766704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3187075) (lf 7453376406470775062560) (lf 3187075) (lf 3187075))) (node (node (lf 5436088337) (lf 810742494416699420) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8043744298613848326220) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (node (lf 3260715) (lf 130853695766576) (lf 3260715) (lf 3260715))) (node (node (lf 6715326495144419672198) (lf 7527082324569524437036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 16442785800) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 7305586274501646270484) (lf 1843297) (lf 1843297)) (lf 3244399)) (node (node (lf 855771900802187414) (lf 8265060178308352278580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9445602263833815416992) (lf 1130514567479771162) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 104463671476246) (lf 2056437) (lf 2056437)) (lf 12214951990)))) (node (node (node (node (lf 286739) (lf 1106026) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 12214632502) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 1130496975964553252) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121147447) (lf 7453232287984164061210) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 810731502655930392) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 14630715482) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301325) (lf 1130512371275055172) (lf 121510062301325) (lf 121510062301325)) (node (lf 3260685) (lf 111061680865316) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 14227767324) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 116556286476372) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309887) (lf 114361960628286) (lf 3309887) (lf 3309887))) (node (node (lf 88520954912905) (lf 7822338316140471222316) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058221) (lf 137998105296908) (lf 12685058221) (lf 12685058221)) (node (lf 61029808365639) (lf 7453232284685629177876) (lf 61029808365639) (lf 61029808365639)) (lf 3441023))) (node (node (node (lf 1597587) (lf 1144019866924613643) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 9371909859828724056118) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1103490771497566246) (lf 56630687883331) (lf 56630687883331)) (node (lf 2105595) (lf 7453376403172240179226) (lf 2105595) (lf 2105595))) (node (node (lf 385041) (lf 864774698050256920) (lf 385041) (lf 385041)) (node (lf 103915728511147) (lf 105559827742784) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 16443375696) (lf 7449731143) (lf 7449731143)) (node (lf 3490073) (lf 111061815083046) (lf 3490073) (lf 3490073))) (node (node (lf 46732801155093) (lf 116553870278684) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 119854821310554) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 7305631306099873546252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490121)) (node (node (lf 86871821664394) (lf 94565114347564) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551833775) (lf 1130534358286712852) (lf 140200551833775) (lf 140200551833775)) (node (lf 876589) (lf 7453367392674450538516) (lf 876589) (lf 876589)) (lf 83571944243224))) (node (node (node (lf 11074084997) (lf 123154362826848) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 123158187999296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142154308) (lf 1130517867088445482) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1153061709118619886) (lf 96767761055776) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1695903) (lf 963853890255241240) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 112156897542216) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 84671522357256) (lf 14027448525) (lf 14027448525)) (node (lf 3195173) (lf 11409276970) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 1144034160575987740) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 1130491476527284232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690001999) (lf 7305766414088694906892) (lf 53332690001999) (lf 53332690001999)) (lf 3277151)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 137998776385558) (lf 106115691389089) (lf 106115691389089)) (node (lf 1958065) (lf 87970996813846) (lf 1958065) (lf 1958065)) (lf 94567060553772))) (node (node (node (lf 1368199) (lf 10200776728) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 13691191372) (lf 1368201) (lf 1368201)) (node (lf 927853687049044106) (lf 138001998348358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3252619) (lf 114359947362336) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 94564711235612) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 981896877006602316) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 101164197330952) (lf 14430134467) (lf 14430134467)) (node (lf 3244337) (lf 936856486981271620) (lf 3244337) (lf 3244337))) (node (node (lf 7896026205551422750854) (lf 9371756731943835041836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1130484879725854732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457250336) (lf 6493947549655459119124) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091)) (node (node (lf 35736342732825) (lf 954862083894837300) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 1130534358689366042) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 108861718052886) (lf 2023651) (lf 2023651)) (lf 100062269456395)))) (node (node (node (node (lf 1106053) (lf 1106040) (lf 1106053) (lf 1106053)) (node (lf 1008911880453030032) (lf 139650191573046) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 116561924366530) (lf 1130511269615927332) (lf 116561924366530) (lf 116561924366530)) (node (lf 7986798679) (lf 7305703371390492999706) (lf 7986798679) (lf 7986798679))) (node (node (lf 80999653353768227677749252) (lf 100065759117336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 15033368672) (lf 94569476931722) (lf 94569476931722)) (node (lf 990906280989769868) (lf 1130534361507938372) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 835612) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 9371927891819419615318) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 7453151215494289850380) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506497) (lf 13154107460) (lf 3506497) (lf 3506497))) (node (node (lf 6789122479188201341064) (lf 954857685714108460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356211743) (lf 1130491477332590612) (lf 35738356211743) (lf 35738356211743)) (node (lf 65427854647335) (lf 7231889370199221420052) (lf 65427854647335) (lf 65427854647335)) (lf 112159246352395))) (node (node (node (lf 872488965) (lf 116557561495636) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1008906379203444790) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1130517866820010022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2105565) (lf 10335535130) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 7822338305145354944536) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 963875880085143616) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 2056286) (lf 16040730831) (lf 16040730831)) (node (lf 3277083) (lf 828759099868315690) (lf 3277083) (lf 3277083))) (node (node (lf 117108257235091) (lf 112157300195356) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 1144034160576118874) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 7305658327697637818380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293515)) (node (node (lf 18143888236565) (lf 94566053920812) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656606) (lf 1130494776001740822) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999)) (lf 1105948))) (node (node (node (lf 13221601413) (lf 123154362990688) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 139650862661696) (lf 12282290339) (lf 12282290339)) (node (lf 50032947060803) (lf 138001058758704) (lf 50032947060803) (lf 50032947060803)) (node (lf 1148555360443678910) (lf 909828290536620064) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1140957193) (lf 1008889886126374936) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1144031961552699464) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 87970057289736) (lf 15101206673) (lf 15101206673)) (node (lf 3211559) (lf 7305793455477668479024) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 1144037459110920220) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 1130500272620437512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938767) (lf 7453376395475658784780) (lf 52232909938767) (lf 52232909938767)) (lf 3408225)) (node (node (lf 6375596055) (lf 12080578612) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 1130494776270176282) (lf 106115557171361) (lf 106115557171361)) (node (lf 1712305) (lf 91269531746326) (lf 1712305) (lf 1712305)) (lf 12080701492))) (node (node (node (lf 9739988966106397196292) (lf 83569997479960) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 14227947604) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 2056376) (lf 1679437) (lf 1679437)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251))) (node (node (lf 14026940553) (lf 12080021532) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 112157300392012) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 7453367386077380771848) (lf 186922681647172) (lf 186922681647172)) (node (lf 3391797) (lf 108863999950918) (lf 3391797) (lf 3391797))) (node (node (lf 18143619768329) (lf 105564659515436) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 1130493675819008012) (lf 12416639157) (lf 12416639157)) (node (lf 140752589652176) (lf 6493974571253223391252) (lf 140752589652176) (lf 140752589652176)) (lf 3375481)) (node (node (lf 53330676293657) (lf 981883681524891700) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1130500274231050272) (lf 15235326147) (lf 15235326147)) (node (lf 2056403) (lf 8781559988681230073878) (lf 2056403) (lf 2056403)) (lf 12885426187)))) (node (node (node (node (lf 1597573) (lf 17046790270) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 918834386253217846) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 16443015204) (lf 116561924366468) (lf 116561924366468)) (node (lf 17114783927) (lf 891813891624452122) (lf 17114783927) (lf 17114783927))) (node (node (lf 112711552868493) (lf 112160387203096) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 983140) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 16845946950) (lf 5436465227) (lf 5436465227)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 7748434236364146507923) (lf 918839882200645660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 117655798054998) (lf 1450129) (lf 1450129)) (node (lf 135254360342678) (lf 7453160222693544607756) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227973) (lf 130855172161606) (lf 3227973) (lf 3227973))) (node (node (lf 1269787) (lf 963864885103083564) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923834398) (lf 134702523645972) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7449960547) (lf 7305703368091958116372) (lf 7449960547) (lf 7449960547)) (lf 83564762955783))) (node (node (node (lf 1409392645) (lf 1008923970718318603) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 1144014369366769718) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 1130534359494672422) (lf 113263053914246) (lf 113263053914246)) (node (lf 1810621) (lf 90170691190816) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 9371864807339775852568) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 9371927879724791709760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 828739306377019400) (lf 1712209) (lf 1712209)) (node (lf 3440925) (lf 7453340383171314171946) (lf 3440925) (lf 3440925))) (node (node (lf 117110136316053) (lf 116555346771996) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 7114375268) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 7453250294686092181516) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 1279039888305635348) (lf 819754094939258932) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 1130507970141470742) (lf 1581121) (lf 1581121)) (node (lf 69826438324271) (lf 9932881940) (lf 69826438324271) (lf 69826438324271)) (lf 119856096296988))) (node (node (node (lf 7231862348606289805445) (lf 139646433263623) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 868424) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1130512369932877872) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105569) (lf 1071957877122252832) (lf 2105569) (lf 2105569))) (node (node (lf 2214731785) (lf 83569998069784) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1144034160575987784) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 91268592222216) (lf 6107603027) (lf 6107603027)) (node (lf 3326247) (lf 111062486171696) (lf 3326247) (lf 3326247))) (node (node (lf 100615582834835) (lf 7114375196) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 1130512367248523272) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 9396011020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539297)) (node (node (lf 12819112095) (lf 98962757976116) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 1130507970409906202) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 811059) (lf 7453277321781414592534) (lf 811059) (lf 811059)) (lf 981883684142137396))) (node (node (node (lf 10268778629) (lf 94568200896536) (lf 10268778629) (lf 10268778629)) (node (lf 1515697) (lf 123159664394326) (lf 1515697) (lf 1515697)) (node (lf 44535388872717) (lf 1130512370872401982) (lf 44535388872717) (lf 44535388872717)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 98963160465436) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 963886875201421396) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 7674755336560062316552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359031) (lf 114361558089808) (lf 3359031) (lf 3359031))) (node (node (lf 1261025489527685128) (lf 11543543852) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639129) (lf 138001058463756) (lf 12416639129) (lf 12416639129)) (node (lf 140752589553824) (lf 87970862596116) (lf 140752589553824) (lf 140752589553824)) (lf 3473785)) (node (node (lf 106113677910169) (lf 1144013269855141940) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161633475) (lf 1130512368859136032) (lf 14161633475) (lf 14161633475)) (node (lf 1728691) (lf 6125039693076896153626) (lf 1728691) (lf 1728691)) (lf 14630838362))))) (node (node (node (node (node (lf 548869) (lf 1106022) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 116560447045686) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 137999447474208) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523817079) (lf 7453223280784909303834) (lf 8523817079) (lf 8523817079))) (node (node (lf 614411) (lf 810731500642664472) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 14630551642) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 138001460740158) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178765) (lf 104464611000356) (lf 3178765) (lf 3178765))) (node (node (lf 5570224147) (lf 100062672109596) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 116556286427220) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211583) (lf 107764890763326) (lf 3211583) (lf 3211583))) (node (node (lf 88520954929289) (lf 864785693569187884) (lf 88520954929289) (lf 88520954929289)) (node (lf 864792845495992472) (lf 1130514566540247052) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15235301538) (lf 6494001592850987663380) (lf 15235301538) (lf 15235301538)) (lf 3416479))) (node (node (node (lf 1335435) (lf 105560230330375) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 963870382527004726) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 138001058676774) (lf 56630151028807) (lf 56630151028807)) (node (lf 3080313) (lf 855768597904474138) (lf 3080313) (lf 3080313))) (node (node (lf 918828891648401546) (lf 10201530392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288702989) (lf 983146) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 16845979722) (lf 6375989323) (lf 6375989323)) (node (lf 3293463) (lf 7453376409769309945894) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 105560230330396) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 1008926170010091610) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 1008900881242652716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 1130517865612050452) (lf 140200686117047) (lf 140200686117047)) (node (lf 58830516477995) (lf 909828289731313684) (lf 58830516477995) (lf 58830516477995)) (lf 963853892201398296))) (node (node (node (lf 4630814725) (lf 119856096428122) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1130512369530224682) (lf 40136939708425) (lf 40136939708425)) (node (lf 1720444884563640382) (lf 828759099197227040) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433735) (lf 9371900836136794882072) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 105560230625344) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 7453160220494521352200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244321) (lf 111062083518506) (lf 3244321) (lf 3244321))) (node (node (lf 7822230218758660702340) (lf 117654858416156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690034775) (lf 909828289194442764) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 1130517865746268182) (lf 106115691421881) (lf 106115691421881)) (node (lf 139654017433774) (lf 84672461881366) (lf 139654017433774) (lf 139654017433774)) (lf 94564711235591))) (node (node (node (lf 581639) (lf 9060679782) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 123158993305676) (lf 1450151) (lf 1450151)) (node (lf 120410416455883) (lf 138000521216048) (lf 120410416455883) (lf 120410416455883)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 918828887084204060) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 963882477154910284) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 909828288926007304) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 909831590682116158) (lf 3309867) (lf 3309867))) (node (node (lf 7895918115861830975622) (lf 7822230229749414133804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 16845438984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332689952801) (lf 7453160227091591118868) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 1318945) (lf 918833286741590068) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1130517866014703642) (lf 1597507) (lf 1597507)) (node (lf 2007251) (lf 855766398881218582) (lf 2007251) (lf 2007251)) (lf 864791188308672523)))) (node (node (node (node (lf 548883) (lf 868363) (lf 548883) (lf 548883)) (node (lf 1008911880453079192) (lf 12214648886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 1130500274499485732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523800679) (lf 91269800181786) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 810731502924365848) (lf 1663115) (lf 1663115)) (node (lf 783720904639398026) (lf 139652607492186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1130517868833275972) (lf 121509793800333) (lf 121509793800333)) (node (lf 3293453) (lf 909817290991157284) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 14630469660) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1144030862041235540) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 6272559594774731063308) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 12751454270) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 918828888695078956) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565801316524) (lf 1130534357749841932) (lf 105565801316524) (lf 105565801316524)) (node (lf 56631493189671) (lf 91269397528596) (lf 56631493189671) (lf 56631493189671)) (lf 3506559))) (node (node (node (lf 1597603) (lf 963886877550231636) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 981884781439172662) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1130512369261789222) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056413) (lf 7674737332057157451802) (lf 2056413) (lf 2056413))) (node (node (lf 647185) (lf 864774698452910104) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 7822338327135587500096) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 138002668699728) (lf 7449862223) (lf 7449862223)) (node (lf 3162395) (lf 114360350015526) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 6711476252) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 1144034160576069722) (lf 12282388643) (lf 12282388643)) (node (lf 1126020867820241098) (lf 7453205258689818394636) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162443)) (node (node (lf 119857371897994) (lf 94566053871660) (lf 119857371897994) (lf 119857371897994)) (node (lf 140200551833759) (lf 1130488178931875862) (lf 140200551833759) (lf 140200551833759)) (node (lf 827469) (lf 107762072190996) (lf 827469) (lf 827469)) (lf 83571944390680))) (node (node (node (lf 13221568645) (lf 123154631262304) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 12885721152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477220814650114056) (lf 16845717546) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9445881521099734106302) (lf 855785095008075808) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1695919) (lf 9371909843336049639448) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 116555346772040) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 828750301493461000) (lf 15101206735) (lf 15101206735)) (node (lf 3227941) (lf 909828291610361904) (lf 3227941) (lf 3227941))) (node (node (lf 30238247673875) (lf 123152013983772) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 1130493675550572552) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 7453340366678639755276) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 4228112411) (lf 12080414772) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 1130534358420930582) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040730801) (lf 7305649325995941199894) (lf 16040730801) (lf 16040730801)) (lf 94567328989228))) (node (node (node (lf 1630343) (lf 963853888912588824) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 139651667968076) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300426) (lf 138002266783818) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3260675) (lf 7305658340891777351716) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 94565113888796) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 9371927886321861476428) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1071957875511640072) (lf 14430134419) (lf 14430134419)) (node (lf 3260721) (lf 13154844740) (lf 3260721) (lf 3260721))) (node (node (lf 1253401) (lf 8043600165833586163756) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1130485979237498892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556703776) (lf 7453178241490100633620) (lf 193520556703776) (lf 193520556703776)) (lf 3391859)) (node (node (lf 53328528777241) (lf 954862084163272756) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 1130493677161185312) (lf 13356277955) (lf 13356277955)) (node (lf 2023635) (lf 7674755344256643710998) (lf 2023635) (lf 2023635)) (lf 100062672109575)))) (node (node (node (node (lf 1138821) (lf 983051) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 864791190724673590) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1130512369127571492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 819738701776470040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95668988559498) (lf 139653010145376) (lf 95668988559498) (lf 95668988559498)) (node (lf 990904631520952460) (lf 1130514570432561222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 868380) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1008923970986836054) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 81373255860236) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522881) (lf 130855037943876) (lf 3522881) (lf 3522881))) (node (node (lf 720660063086346376) (lf 954857686116761644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956087) (lf 1130493676355878932) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 7453250299084138692628) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 117656804573195))) (node (node (node (lf 1409359877) (lf 116557293076564) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 100062404050998) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 16443031590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105533) (lf 828752502127362080) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 8043699234030272217112) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 8265123235300205346880) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 16443621486) (lf 13893198023) (lf 13893198023)) (node (lf 3293467) (lf 7453277332776530870314) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283283) (lf 1144026463994478620) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856932) (lf 123152148234336) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126020317460381850) (lf 7453232280287582666764) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178833)) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287591070) (lf 1130496975025029142) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826438324327) (lf 111060607123476) (lf 69826438324327) (lf 69826438324327)) (lf 1138716))) (node (node (node (lf 11074183301) (lf 1144037459715145824) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 13690830920) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 1130507971886301232) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105599) (lf 936849888300892192) (lf 2105599) (lf 2105599))) (node (node (lf 2214731789) (lf 1008889886260592664) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1008926169741606984) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 7453223270889304653832) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227943) (lf 107763951239216) (lf 3227943) (lf 3227943))) (node (node (lf 84023517438318590189256710) (lf 6845923356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 138001058430984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 108861046964236) (lf 69825364451415) (lf 69825364451415)) (lf 3440993)) (node (node (lf 6375858207) (lf 139650057355316) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1130496975293464602) (lf 106115288670369) (lf 106115288670369)) (node (lf 140753461969072) (lf 7453250300183650320406) (lf 140753461969072) (lf 140753461969072)) (lf 12080734260))) (node (node (node (lf 79791760533807327459983364) (lf 83570937004056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515685) (lf 14228062292) (lf 1515685) (lf 1515685)) (node (lf 44535388921925) (lf 16845832286) (lf 44535388921925) (lf 44535388921925)) (node (lf 3514795) (lf 7305676355290286866468) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 918833285130780700) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 1144026463994675276) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647124) (lf 107761266884616) (lf 186922681647124) (lf 186922681647124)) (node (lf 3424565) (lf 1071965575314260038) (lf 3424565) (lf 3424565))) (node (node (lf 18143619751945) (lf 11543314476) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 1130494775330652172) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709823778976) (lf 828750302298767380) (lf 123709823778976) (lf 123709823778976)) (lf 3408249)) (node (node (lf 87045020344130017658339344) (lf 9371927873127721943092) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 138001058627616) (lf 13624729795) (lf 13624729795)) (node (lf 2056371) (lf 114359276273686) (lf 2056371) (lf 2056371)) (lf 12886040640)))) (node (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 918834386655871030) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 137999715909668) (lf 1630279) (lf 1630279)) (node (lf 16577650871) (lf 909828290133966874) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 116558433779736) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 17046683748) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 138001997611078) (lf 5436465223) (lf 5436465223)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 963875879145439260) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1144031961552814166) (lf 12953460881) (lf 12953460881)) (node (lf 1108003719927611542) (lf 82472767504396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162439) (lf 13556760650) (lf 3162439) (lf 3162439))) (node (node (lf 50029859676187) (lf 963864885371519020) (lf 50029859676187) (lf 50029859676187)) (node (lf 96114251527134608588390430) (lf 1130507970007253012) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7449960523) (lf 7453277320681902964756) (lf 7449960523) (lf 7449960523)) (lf 83571943637016))) (node (node (node (lf 2483134469) (lf 117657073123414) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 100062672502838) (lf 12148121765) (lf 12148121765)) (node (lf 117661100425350) (lf 1130500274902138922) (lf 117661100425350) (lf 117661100425350)) (node (lf 1153058959936684220) (lf 7305658338692754096160) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1302667) (lf 954846690597830680) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 1008911876358930496) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412361) (lf 7453115184498247565320) (lf 53331750412361) (lf 53331750412361)) (node (lf 3490077) (lf 104465013653546) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283269) (lf 116556286296092) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8053932132) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305045) (lf 7305703363693911605260) (lf 15101305045) (lf 15101305045)) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 819754095073476660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 1130511268676403222) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503516619794991923246) (lf 130851816718356) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060515868))) (node (node (node (lf 1105927) (lf 139646433263627) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 983112) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1130514568956166192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105537) (lf 7305793446681575456800) (lf 2105537) (lf 2105537))) (node (node (lf 3288473609) (lf 1143997876692353048) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1144037459110920264) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 7453250292487068925960) (lf 6107619411) (lf 6107619411)) (node (lf 3162411) (lf 909823888060923952) (lf 3162411) (lf 3162411))) (node (node (lf 118209782161559) (lf 8053932060) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1103492968507588616) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658228184424664121374) (lf 130851279847436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408231)) (node (node (lf 10671579287) (lf 7822338320538517733428) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 1130511268944838682) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 679987) (lf 96767089967126) (lf 679987) (lf 679987)) (lf 98965375451188))) (node (node (node (lf 684626317392527492) (lf 7822194189957278826520) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450121) (lf 14362116182) (lf 1450121) (lf 1450121)) (node (lf 5436448781) (lf 1130514569895690302) (lf 5436448781) (lf 5436448781)) (node (lf 3211529) (lf 7453277329477995986980) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 98964099989532) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 963886875604074580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330671253) (lf 111059801817096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408183) (lf 1071971072872398928) (lf 3408183) (lf 3408183))) (node (node (lf 1261025489527668744) (lf 11543560236) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953526453) (lf 1130507969470382092) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214430625952) (lf 8781370836397368541204) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3506553)) (node (node (lf 123705863954585) (lf 1144013269855158324) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 9224480056518695862450) (lf 828750302701420570) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14630871130))))) (node (node (node (node (node (lf 286727) (lf 835595) (lf 286727) (lf 286727)) (node (lf 123708011454609) (lf 117659958689846) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1130534359092019232) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121147495) (lf 90170288537626) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 7527082313574408159256) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 14630568026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 1130534361105285182) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195149) (lf 108862657576996) (lf 3195149) (lf 3195149))) (node (node (lf 3422773267) (lf 12885426204) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 1144030862041186388) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653250196) (lf 5534689831825006821388) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244351) (lf 108864402407486) (lf 3244351) (lf 3244351))) (node (node (lf 101715631349911) (lf 918828887084433452) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559221) (lf 1130517865075179532) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 7231871355800711905300) (lf 6778806309) (lf 6778806309)) (lf 3359103))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 963870382661222454) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1130507971215212582) (lf 56630687899719) (lf 56630687899719)) (node (lf 2089211) (lf 7305793443383040573466) (lf 2089211) (lf 2089211))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020201997) (lf 17046683754) (lf 3020201997) (lf 3020201997)) (node (lf 7449731147) (lf 138002266046538) (lf 7449731147) (lf 7449731147)) (node (lf 3326231) (lf 108862791794726) (lf 3326231) (lf 3326231))) (node (node (lf 29139004497941) (lf 1144019866924613660) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 1008926170144309338) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275530) (lf 84671790792716) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424585)) (node (node (lf 10404368998033204142090) (lf 1008900882584829996) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 140200686117039) (lf 16442884116) (lf 140200686117039) (lf 140200686117039)) (node (lf 876645) (lf 12349243412) (lf 876645) (lf 876645)) (lf 1008889888475185176))) (node (node (node (lf 9463472261) (lf 1144034160575987719) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 117660629778496) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 1103492970789290026) (lf 44535120453641) (lf 44535120453641)) (node (lf 1720444884563509310) (lf 7305703374689027883040) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695879) (lf 8043744270026546003992) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1144019866924908608) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 82472499068936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3277089) (lf 909820589526040618) (lf 3277089) (lf 3277089))) (node (node (lf 954862087049461892) (lf 1144031961552699420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 1130485978969063432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034767) (lf 936849886958714892) (lf 53332690034767) (lf 53332690034767)) (lf 3211615)) (node (node (lf 4228128799) (lf 116560312827956) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 16442900502) (lf 106115691421857) (lf 106115691421857)) (node (lf 2105583) (lf 693636812295585814) (lf 2105583) (lf 2105583)) (lf 94564711235595))) (node (node (node (lf 1122439) (lf 139647037456504) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 13691027532) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 1130534360165761072) (lf 120410282221763) (lf 120410282221763)) (node (lf 3219847) (lf 108862389141536) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 954857684640038940) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 9371909871923351961676) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 936849886690279432) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 12752191550) (lf 3178801) (lf 3178801))) (node (node (lf 7896026202252887867526) (lf 810742497637990444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 137997836861448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818512) (lf 82473304375316) (lf 193520556818512) (lf 193520556818512)) (lf 3309935)) (node (node (lf 53330676293663) (lf 9371864822732938641460) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 16845586458) (lf 4765294659) (lf 4765294659)) (node (lf 2007219) (lf 7305793441184017317910) (lf 2007219) (lf 2007219)) (lf 954863185621057590)))) (node (node (node (node (lf 548899) (lf 1138794) (lf 548899) (lf 548899)) (node (lf 1008911880453079184) (lf 12214681654) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 138001058660388) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523800663) (lf 7453250302382673575962) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 810731503863889944) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 15033204832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769924) (lf 16443277380) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3162383) (lf 114360215797796) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 15033171996) (lf 12013707411) (lf 12013707411)) (node (lf 1450157) (lf 981902373222563926) (lf 1450157) (lf 1450157)) (node (lf 12618104419007622332438) (lf 6493920523659648335884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408193) (lf 108864805060676) (lf 3408193) (lf 3408193))) (node (node (lf 101715094446217) (lf 918828889097732140) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 1130485979774369812) (lf 1564735) (lf 1564735)) (node (lf 65428391780423) (lf 8781397857995132813332) (lf 65428391780423) (lf 65428391780423)) (lf 83571943604235))) (node (node (node (lf 7158066364012550996100) (lf 981901276328181844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 9371927874227233570870) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1103492970520854566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056381) (lf 108861986488346) (lf 2056381) (lf 2056381))) (node (node (lf 647175) (lf 9371810764144247308312) (lf 647175) (lf 647175)) (node (lf 95119232770189) (lf 918839883811356736) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1130534362313244752) (lf 14027448523) (lf 14027448523)) (node (lf 3195163) (lf 11140841510) (lf 3195163) (lf 3195163))) (node (node (lf 83418980732527781374738436) (lf 981896874993221660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 119853881802842) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241050) (lf 87970325725196) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195211)) (node (node (lf 119857170497674) (lf 1144008871808630828) (lf 119857170497674) (lf 119857170497674)) (node (lf 864796144030826654) (lf 1130491477466808342) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827437) (lf 8781532965983954173972) (lf 827437) (lf 827437)) (lf 98965106622492))) (node (node (node (lf 10000375941) (lf 123154362843232) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 12885770304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142137864) (lf 138000118562858) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1153061709118619838) (lf 882806692772347936) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7600842271574581133446) (lf 8265123213309972791320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 981902372551442504) (lf 7449485359) (lf 7449485359)) (node (lf 15101206733) (lf 7453205256490795139080) (lf 15101206733) (lf 15101206733)) (node (lf 3309861) (lf 12349472816) (lf 3309861) (lf 3309861))) (node (node (lf 30238650343447) (lf 123152148201500) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1130494775062216712) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001951) (lf 104463000387596) (lf 53332690001951) (lf 53332690001951)) (lf 3342687)) (node (node (lf 6375596059) (lf 12080431156) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1130491477735243802) (lf 106115691323553) (lf 106115691323553)) (node (lf 2105553) (lf 90170020102166) (lf 2105553) (lf 2105553)) (lf 1144008872681259052))) (node (node (node (lf 1122313) (lf 83569594826776) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 123159530176596) (lf 11879620745) (lf 11879620745)) (node (lf 981896882577490058) (lf 138002669437008) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 94566053412892) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 1008918473428697164) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 7453340364479616499720) (lf 14698569923) (lf 14698569923)) (node (lf 3309873) (lf 936857586492899398) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768341) (lf 819749696892747820) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1130488178260787212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890896033) (lf 84672327663636) (lf 123709890896033) (lf 123709890896033)) (lf 3506547)) (node (node (lf 53330676293661) (lf 954862085102796852) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 1130494776672829472) (lf 13624713411) (lf 13624713411)) (node (lf 2023603) (lf 111060741341206) (lf 2023603) (lf 2023603)) (lf 100062672109579)))) (node (node (node (node (lf 1204357) (lf 1138808) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 864791191127326774) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1130514568150859812) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986667575) (lf 96767358402586) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 819738702179123224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 835684) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1130517868967493702) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293455) (lf 7453277330577507614758) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 983068) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 117654590095446) (lf 12953460881) (lf 12953460881)) (node (lf 135254360342726) (lf 8781316788803793485836) (lf 135254360342726) (lf 135254360342726)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 9371900847131911159852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956079) (lf 1130494775867523092) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400242012121219110) (lf 93468420816916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 123154362793995))) (node (node (node (lf 2483101701) (lf 116557561544788) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 100062672486454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151171) (lf 16845684774) (lf 118211393151171) (lf 118211393151171)) (node (lf 2007261) (lf 7305649331493499338784) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 918817893578801176) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 981890278594658368) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 16846274670) (lf 16040714443) (lf 16040714443)) (node (lf 3375389) (lf 909828291207708714) (lf 3375389) (lf 3375389))) (node (node (lf 99516071190661) (lf 116554944118812) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 123152416669792) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305051) (lf 91268860657676) (lf 15101305051) (lf 15101305051)) (lf 3342673)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 1130500273559961622) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030076833839) (lf 8781559987581718446100) (lf 61030076833839) (lf 61030076833839)) (lf 116557292929052))) (node (node (node (lf 13221666949) (lf 9328967780) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 14630469704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081278531) (lf 1130511270421233712) (lf 50033081278531) (lf 50033081278531)) (node (lf 17249067233) (lf 12349341728) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473613) (lf 1008889886529028120) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 119853881704520) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 90169080578056) (lf 1728595) (lf 1728595)) (node (lf 3260711) (lf 7453376415266868084784) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279848181766) (lf 7114358812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 1130507969201946632) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 111060070252556) (lf 69825364451407) (lf 69825364451407)) (lf 3490145)) (node (node (lf 10805829787) (lf 7527136372163099492404) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 1130500273828397082) (lf 141300197695649) (lf 141300197695649)) (node (lf 974931) (lf 93468555034646) (lf 974931) (lf 974931)) (lf 954862086109429812))) (node (node (node (lf 9740205138888510980100) (lf 1143997876691763224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351817) (lf 139652204838996) (lf 1351817) (lf 1351817)) (node (lf 5436448843) (lf 138004682702958) (lf 5436448843) (lf 5436448843)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567))) (node (node (lf 14027071633) (lf 98962757812252) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605713) (lf 1144026463994691660) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 7453376393276635529224) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506485) (lf 13557497930) (lf 3506485) (lf 3506485))) (node (node (lf 1261025489527685140) (lf 112161729380396) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526455) (lf 1130496974353940492) (lf 12953526455) (lf 12953526455)) (node (lf 140752589652128) (lf 7305631310497920057364) (lf 140752589652128) (lf 140752589652128)) (lf 3424633)) (node (node (lf 87046200935750735069642768) (lf 1008905279289163828) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (node (lf 1859795) (lf 10067099670) (lf 1859795) (lf 1859795)) (lf 1105992)))) (node (node (node (node (lf 1335431) (lf 981890277923356679) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 9371864823832450269238) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1130534359360454692) (lf 47833655337027) (lf 47833655337027)) (node (lf 25233924214) (lf 12349292570) (lf 25233924214) (lf 25233924214))) (node (node (lf 774698310208405636) (lf 119856968712216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 868454) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1130534361642156102) (lf 6376005711) (lf 6376005711)) (node (lf 3211543) (lf 12349390886) (lf 3211543) (lf 3211543))) (node (node (lf 15944596496403) (lf 981890277923356700) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 117654858547286) (lf 1466419) (lf 1466419)) (node (lf 135254360244374) (lf 6272586616372495335436) (lf 135254360244374) (lf 135254360244374)) (node (lf 3211591) (lf 130855440597066) (lf 3211591) (lf 3211591))) (node (node (lf 50029725442067) (lf 981879283478380588) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732696719070564040734) (lf 1103489670777962516) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7449960491) (lf 96766955749396) (lf 7449960491) (lf 7449960491)) (lf 83564762955787))) (node (node (node (lf 4630618117) (lf 117656804704342) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1144014369366786102) (lf 11611185285) (lf 11611185285)) (node (lf 117661570228358) (lf 138001058709546) (lf 117661570228358) (lf 117661570228358)) (node (lf 2089087) (lf 7453232291282698944544) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 954846690732048408) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 1008911876761583680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 76974940848136) (lf 53331750395977) (lf 53331750395977)) (node (lf 3522845) (lf 7453376411968333201450) (lf 3522845) (lf 3522845))) (node (node (lf 810731505810817156) (lf 1144030862041055260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 139646433312868) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 7453277316283856453644) (lf 15101305037) (lf 15101305037)) (lf 3539285)) (node (node (lf 1279039888305586188) (lf 9371765743541136310324) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 1103490770423824406) (lf 175926223028272) (lf 175926223028272)) (node (lf 13503584176538181550126) (lf 7010456384819777716246) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9328951324))) (node (node (node (lf 73735) (lf 139647305891940) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 116561923440716) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 1130517867491098672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248821441) (lf 7674728328156437577760) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957257) (lf 83569998086168) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 7114358856) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 96766150443016) (lf 5839151171) (lf 5839151171)) (node (lf 3195179) (lf 114361021104176) (lf 3195179) (lf 3195179))) (node (node (lf 118209782145171) (lf 139646433312796) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 1130514566271811592) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424395685918) (lf 6124994653782087483412) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457383)) (node (node (lf 12819095707) (lf 7896125296833490157620) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 1130512368456482842) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1666396739890462770) (lf 909828289865531414) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965107032116))) (node (node (node (lf 106507) (lf 774702705502683160) (lf 106507) (lf 106507)) (node (lf 1515657) (lf 14362165334) (lf 1515657) (lf 1515657)) (node (lf 114912724082885) (lf 1130517868430622782) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227913) (lf 96768029491236) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 1144013269854748700) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 981901274113589332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 909801897828368392) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3424567) (lf 1507422) (lf 3424567) (lf 3424567))) (node (node (lf 88520954929301) (lf 11543593004) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 1130511268005314572) (lf 106115288703129) (lf 106115288703129)) (node (lf 6913040483) (lf 7305649324896429572116) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 123708011454623) (lf 1144013269855191092) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 1130517866417356832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007253) (lf 7305631313796454940698) (lf 2007253) (lf 2007253)) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p29916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c05783e307620d8462982d501062dec14d80d718ea2ee42568061202f02c434786630dce0bf2057c2d50106400c7e882eb0c4e096c1ac826707620ee41dd81e1015e405c0038b7116da2dcc8128b42a02f2fcc6068b53204a2eda003c0830536035c00340af8c5202bc25384ad0956405c824c4b51939408e05490031fa20bac65b8627187e0d6481183b8a08f1a840a95045895a313a821c0fb02023fac5ea504180e600040a9503f8d0e40f63c186e8a07740dc0585033a06602c281cc7710d4140de35090358ee21a4a819c6951eb2054a054c25f015140c633886eea053406c5f481d31759406e0e581cf179517c60028430800f0b3c31482f91f8a1b9c003806100ca198c5da8bc10dba12d414385a317850ffe040808317a9089607280dd16c102a61758087202a01ac65b862f0c4e17d42f982bd203602a41da83b907760d641b09019019e3f34815811b205230fc5dc8c5317b20b540e580810932021c2f985f100c23f1407280dd18de2d5402384af0962028c112848907fd40b6816902f05322f5c0e58bb6a05f2f540e58bb4a05b2ec40e58bd0a053314c607d029181d40ae0438fbea0530a6461f4fed8f021a72054c62f05d6021c80a82bd196e02dc0e081e103be076c811808305aa02a46068bb117a22fb460e80e1095a40a47f68173181e099c5a65029810e06cc04f804f172902a665b82eb010e405481182d50106076c0f081c101522fcc5db8c65095a40948148b529fdb01847f6502984ce314a812c061006e036c0b98fc380e6268e0588fc30cf502a665b82eb010e405480d90230432076c0ef81e10382032c31782bd00d60a64054835904ad02a681280870c5202a407080e513462ffc7ed8bfca04f142c0ac502585aa020c81286e70cc61a3c5dc8c7500c212b4058502585aa0bf2811c1db03be07840e08c3d17aa2ed46278bf1059e020403084ad01c202c434786630dce30fc167862706b240861d8901f87760c0280ec7650d65268e16a80830c52129c2d189a3050e1b7c3338691016203845e785251809406e31782eb0c56189c12983b10772076c13483e2a03318bc3158627016e03a47d84c1398262d342228c14a02f0b540418c5d182e2ff4653829901c212b47e25015844e0a52809c627079240461ac83b0a01f145c0b2500d8596018c31380b11f8a1a4c1dd866b07621b541a6824aa0173f241dd834d076140260e581529ecf0be47b3824aa00f1e0436850058f061aba801c62f20030b04162808b05ce3ff27ffc2c51ffb088414a4ffb88e618a425a84850906327c6498caf07ce110c7fb8cb89ff31e0438e4ff7893a01940e780b10d1e1a4c331866b0e6a1c842618545085d3fd63c186909fe7076c31382e1079e0ed27eccfd90d2d3ece317862b0c4e3eca7e0cfc1036a021c5c64fb98bea17a4034806b06d63ee27f8c6630cf601ca7f7c62703b60f2c1da4fed820202c434786910d26198c333866b0d821abc35081f7034a15140aa4feb83be3eba7f4c051013d3f9e08581629fcb1a8c3b286d69fc7054c0398fe18d3a1e0433d46998f061a627efc31907c53f460458fd09fbb011c0c2807c9fb7120c2364fd984963f5e33886d89fab12d42904fd38db202c43388696836318a40d84fd185ce0a427e7c62706b60f2c1d84fcd8c523f2e04481ac9f93086c1254fc78c5206b20d8c11303613f1617c80b10dce3f0e3c0868e9f8306cc0da8bab171a3efe027809e9f7b18a425484a51f77327c25a8ca89f73189c06180c507713ede3138fb5816e02e41dc4fb3817203c47d8c3e307693ebe3148f35811206c21d9c6051e690ec61d980c907611c0631382ef0b8a032c1da46778a8213fa115c6770e0108a6114822b0bf93eb627a873d0c4619d633a877c8cf319e43c34fab83da15a27d4c15d06d53e9e303861e9f4b18143234fa3866e3e863ba86f38f0a1bca7ccc6011f3119e633c87730c453e7e331873509893e7630984270a193e6e25d85d49f330c9c1a24f97823a0cda7cac5dd066d3e4e30286229f23088c0174f8f83e60f0237dc7890df53e3639c87850ea51bd60f783c08ce71bd41e086730e213e2e19083369f1314ec31e4f8782a20d4a7c2c4d10ba91aae33a86aa8e871e243a14f8389a615f23a0c7890e813e063bc86f49eff00a401585849efb187c7bdc5671ef31ddc3bc87549eef13642794f75811608847b9c2e7051d3dbe319863b0a7a3dba7b8c6330c7614fc7b7c20d0416076c1ee4f6d867a043c09f44b5811a12d41fa84709ed7042c09f4f6985fa3d9e3688f658f021b9a381c7810e053d8e31386591ec30e2431e4f5f8176032c1054f5d80da10ea7adc06701de062c03e4f598eca1a8a112c0c1018e00ba111c223044a17f27abc06d096a10ea21cc06d096a10e27aac0ef03b206141044f538bd617dc28d4f5181de07640c2820a9e9f05fc7a6c10b02813d2e05a82138186083a106c213016e08327a4c0c9041d147e3138aa68a33147c2f685188ae315c42b7863c9e8f2d7c2928b669e8b3d0c28c4f3d811a0fbc79e4f4389623d0603683ed08753cfe03380f300f93cf623f84af08d13cee2588438851b089c1464f398be6179479bc53f0c793cd631086451e671dcc798c7890f0d3cbe30486229e5b182c3114f2b89ca139c0174f29844e0b9412b4f2789ba149a792c4270895) (ReplayFast.packedGroup 6 0xb3c8178fd1210e2fc4844827f16a142260e2902504ea302a843cc730c4e076c7f783cb01720ec41bd8208a07b077c7e64687a07a1a1a817cc731f6e018c65b84a7010a1d1c63182cf0c5e0a5c84382bd04e62d4406e901703823f348175087a006021c14b908118e63edc65b84a7010a1d1c63180a905ce0a544be8029042a3fac841900d01c20374842c27f1695420e0e281cb179d42066398fb7196e129c042874718c602a48408bb501160b9c148829512fa0a5c0148215175e3fac0708bad03864032840c085059e168c10d827f04ea2d1c5d880dd053241fe143907d8dbe40f681e82fca0f70a645b94f5b80923d6a7dbc0a91f6e309283cc03500e541a60e58fcd17a53ede65b80a918c61d1c7db8c210b4618bc13a82bd18120a644bf4fa39f46188282ec2cf2043071413f8275169e40946044fb7976601842538085059e022c1738291052a0a5c0148feb17a6072c4be8bef165f038480b497d8c4e17d42f481db1fde0dac1dc474781522cbc3a348619862164464a474783c206c465b8c63059e02a4315862907fe25f43a38861186202347a185d50e4612bc79e8b7508da30a414d803f08e60bf481f80969f631e0c3434aff8152318c57f8f4381ca035c619872316e92bfe65b80a918c60b3c57f82fd0dce198c8104aff8532302413a8c2490c332dc05481e1036221843a3897d07fe318c3148aff096a41a414c8c1704ea31b257fccb70b22086c0318c63059e189c64a8aff1f622ca665b86270b6a02bc391900313012bfe65b859118c618ac14d899b17052b5e1a68fc8908718a45e98be30b2212d45ef474783c206c45f38cb712fa168c0f081b107fe218463180a91f6e30e425382cf0c5a18ac31485f30bc6073c29285d516522b5c3a38c2d1e8630a42048afe8e8f18a456b884307d6109c231872f0cce1a443a380b10ab6038406e856317de3d445a750218dba0a227dbccb712fa07840d883ff18c60a7410d80630b460b3c3138fb1850e1b7436f86630cce1b9c3698fc9069a0ec41dd82fa95ff13fc57f497d83c206c41ff8861196e318c16780a90c52189c6108bd500c6164462284b51f6e312462784a7039e1494058868f0d221a4c33186670cd61b9c357872f0daa25f47d8824b1fbb0d348104fb1852e18a42c88c45096a3124253862b0c4e002c0078217034a118c22e8c0b0b6a02444248b770baa03b47f4497d80c6129c167901690c307840d88cb718c60b3c054862912fa12d44308b2f1842313c5ea8c49095a02147db8063189e189c0e78fb101623f1434983bb0cd60ec436a834d049d3ede03480d101c2037406b8bf116a23f745bb4fb183c2313c29281cf010a018c14b8fb10162034406e80d716a241945bb4fb1852e021403186270d221a4c333866b0d5e1cbc36a824f049a0d34005800f1f6e0ee40d2845d017e11cc04880a516ed2cbe04582e70522417480181e100d218bc3158627008e039c13b827f00fa0af40c282e71f6121860f0897d036232dc63182cf0152218483485a320ee2f4c5978c38a0ef020c031821b20a241d614390738da641c63c186de965f32dc0548c6312fa078443090690b4618a42928b2ea0d3020c0f08629096a06c40348be31862329c0e7821b095a403406880e101ba035c5fe8b5f1fba2e1281ac04700f9403e81a86d490c306c4167900f094e168c2de87630cd61b544308c3920c7018c82848618c52218459790510a4a2f4a807c29b05320a5c0418629096a06c41678b8517c630c460b8ca700c6414402884ad039e1b5433586930162039465089b1810e2686076809e92fb318c834829d12f9266e39185d492fb18ac2ea906912fa266c0549055196e318c391862f05060af416782771342168c54f49a198622d7c82880dd1ed1266e83480a920aa07840d88cb718c60b3c801899b1362268414d897c9343020c5ba8b6f16e2414407081c31fa5266e0f08c63196e26844cd89b1895a12ac64e49a180d217cc2f480d101ba035c5a1818500fa005c807499ba00641a40548c63196e41540f081b1059e18a431385f30bd2418c14d89a11362145c4cd85551965418e0418b7516de2e2c8319050a0df070c0da80b1012a41b634787810d0941ae02980a2a0d341a40548c4d20bb022c173829120ba400a834c1e100d218bc315862720d2022c1738291052a0ed41dc900300320d6c073807d030a0f8a834c0a920aa32dc63182cf0c5e308405780f304ee0af46058217049a1b4433186e720ca2ddc833c0d705420bf2832c087008e027a7edc0330be201dc126867b001e198c38e84308e4712bc7ed4671894e12ac64a45f18da21b6433186710cf61c8c2f850638daa073c830c66b20bf1a4c058505d810e078431382e705220ee4157835b0501416e058868f0d26198c335867b0e4217c62f88076a0b30b9c61f5057a0620bf282ac06300ca30b2829c21505293f3e6028fcf18e9414610d824c9fb7021c3148fdaa09f0f2c104504d8c5e18ac31385f50bd20dac1f183b0a0970f9421d50238b2210c23e7c629094e12ac62e84b518b506c604481b08153189c17580a903820ee41b081c11f9a40a2057c62b0ba902a665b90230152400c7e882eb00d6189c05781db1fde0ed41dc836118a62dec1dd829b000e126425084ad0f9e033c07b8cac8f9f189c3e787cd0b6a1f22057c62f0c56)) (q (ReplayFast.packedGroup 6 0xbe437587710daa0c0c8148fc9184940a682a8c210496085c13b8c0a86070be437587710daa19fc82a83ff06063f241258b51188a000c03b85c9088e312a181d05517a630b418185c918650c0e24e9017039e30e217dc2f3000e0bbc31786270c561c041dd83e303b60ee41a683610b8a172425c825f04d6089417d83030dd61dc433486a1204e0b24814502780c2313c622904303a6409a814c06105de189c2e284b9096e020c83c902903a63fac64e8b67183a329c07d8219006e0fac00842fb844a2ed416482fb178a2f043758bb1168e111c0328771006e19fc03b4747895212943a3508b8c4e07841ad83b8a107039c8324fbf816e02f47df5069a0d2420617786270cce41ee06585c48ccf189c333505d80d2078482e50798c4e171424c8fc4a0d30bcc003505d86b6058a82cc191079603bc104504da1062eb40e18baea05b1e0436e4b7f96fe41ec5bb502182e601ca807c629189212d4622500d81160b9c1488295052e08548064fdd8c5211b48428473006602527edc0b11f6f403c7e44f438ee21b5264dc0dd01ae2d0a5bfc2a10536302a5bdc6c516b31dc433f4b2980c641e257fc5a318611d8e31484a709561d1e61884b5185919ae03080b1206e0562003c0a9196e18a43138c63059e1d1c7db800718622ecc7a1808d096a018461684ab15fe1d8c610808316520ec41a68b5917de3fbc066847100563fac5e981cb020202c4349866b0d4205642858c3896b3020c255905c9653001c0548fb7186232dc631874715fe1d8c61080830c5212d461684ab17660b3c1e5902117dd2bfe31484b5185a12ac5d980611e860b3c31385f50bd20dac82683b103b625f41dd82e720d23084041866381621a3c2f8c6630dce0c02003c747196e318c05486290c4e17d42f485f106d641341d8897d017e03341738aff08e200ac7f58bc907fe18a425a83bb00c60b3c61f8c6b17b2086c25585910396093400386d516f619ac391869318de03940584aff8be23edc63645f184ea17c23b1c08d0c52189c1738295005a11c40658667876a0ddc1dc45f19f6e1d1c65b8c63059e18a413f85f1096a2f0c60b8b5f042e037401b866705fa018c31386e70dd6198c33586d10cfe092c039834d02e60ec41e58bfc8ccf0a5c14c8fd1189117c613f8fb7196e318c167862b0be2305c60a8aff095616442ea8b4d182a018c31487231e7a2dcc6098fda8be33edc6528cb718c61d1c7db87630cce18ac2f885910baa12ec257908505422ca22f8cc6315fe085c0318cb7059e09342f88c9a95ff037406b82250e462d0a2f8ccb709561b443318685011a318c31485f1015e1c8c2578f3d168611b45ac807f054200fc57f45f18da2198c342867b011a18a401b85f100e6111c222817316fe2ffc6468fef07de03342384b7f811a18a439184af1e7a2dfc236807f05422bfe23980968ec7018c167862917862ec45a38bc1042e03742558591049a17c42238445178a3cf45de46679f6e1d1c65b8c63059e02a431486270bea17a482c83b106d61d8c3338bb3178612d413a8bc11762164414c90768ccf02a463187471f6e41643b180830bd217d431383b106d60d3465b806121162bfc05485e90c5232dc6318fb70c4e41641d8834d0bea1d1c1b5876300c2422c25a828301060b3c10d8fc90da6199c36f82870532420413f827503b630545a68fcd095603748168fdca117020c1678c3104363f2436986670dbe0a1c14c8275182d1d8e65b862721161d8c6248c3101160b9c148829512fa0ed414b821517fa07040ef80e1211d1d8e030862707620d3465b82cf0c5212d484882e7184231142558591049e1b5433587630b79424631484b5011a189c2f985e9076a032c2388521005a0a548498c20a11718a43138bc3176a02341738295076a00b40658470a0b33edc3a380a90c52189c845905917862ed40469096a0b3422c7db874718c602a465b86290c4e424404690591842425e173829512fa00b4826847106ee425606583b8a0b317d42f4909706d6416484a50978c5212d40468061059e42241bb83cb212a03341738471188a2fc401583e50956164407081c51fd628f446f8151086a1c841ff9060a12b18a425a808d0c4e17cc2f483b9019611c4290802d052a424e6228c4f0b22142c58f5091989230c404582e705220a544be8297005208545fe8feb01c20714847cbe3010240342568ca6a1173edc8458c6d01521d1c845904d12fa033405f83bb196e318c314847100563fac31484b5050618ac2ea84bb0e4640a48479085193a12b4003508f850612ac0038b7aa1170f2c84050858c52023425a846d1706120c64b508181063edc3a38cb718c60b3c0548629210230c45d98bef096a40842558c2ca103318c13f902f04ea020c7db8747196e0b3c314900b05322ec460b908b096a071460a84ab1fb940be07080dd16953ede6318c732102038406e8fb7079642127dbcfb7205e086c65b85a300c6021463182cf0c4e0ec41a68fc90da6199c36f908d853a0a1a840ccb7205e168c8408c731f6e129c0428c63059e3f740e081cb20160a6413a8fcd17a1422e13a8beca017086c0318627050e1b7436f86630cce1b9c369900b05f14226313838306f60ec27eec063059e189c058868f0d26198c33586e70daa3f747e450879f421882817d08118e632dc253808518c6) (ReplayFast.packedGroup 6 0xaa238dc7710e3542a6085905c8e4b1c3439242ad810e0ab4148506da0da02c2852c6910161428606d909f17dd40463139010a13b022c47d42a981160aa41494c0382e2300a5cccb7b03e92e5602f80d321392dae0198035172a2dac15a8b98a13b024c03a908196b21a2283ac10102a540f626e85450a5140662a28b38a02b020c142500b8c5e0b1416182dd05293fae2448cac9f8f017c06d81c503ea054c81c86c49ecb1d943714c0382ea2eba5f1c0930dca2f263a6868c856b021c07582b51fd127b617a871091f7089c1728294911b2f2444689ed025223ea5e4cbc9024e04ac49d4bc9918204b44394b918dca00443a6866e945b2f2c3208bcc8f9b17a42f985168eef1d9434a47459792300c0b98b648ceb19d439e47399ef215a2333c62707920ec217dc7850e890bd63bc877684f31a5c058426d8f0a1ce20d6c62904da09e417a87cd05f606c43338c55177601840d68bf701c207145c880c9019632145168c41052a40540168c2708e20b2c63e8085094a405a516c627145a17146434a2d895a28b25c8c7cd1f8d28b61648083165d06b63e68629035927fe12d8c6890170a546204667836218bc3158667214a293a333c7cd0c5e17d42f4897f104e0dbc1b48255202a199a17dc2f517b6202c17d8827a07a147a17dc26d05ea2f6c4bf827917ae0b34317862b149e0f7417d8bd507fe28b415e8bd304e6086c5a4828701ba1b7636e8f6505f10bee315862f04f20bd45ed880b149e0f741c1837d05f60324062862d0bc6189c2f982e505d22f4c5f590c113fe23845218351175a058c08588271721202e17d827917ae0bd45ed82cd04da0d3412a8bd310160ba45f590c10a3d209e09585011619202e0318bd507fe086c83a8fc885f70bd45ed827904da18bc3158be317a60bec40583dd07be0ddc4134be38f9a4054516c62f12fe0af412d8bd8901709b413c87cd05ea18bc315824505f60f741bb838310151f36317808b010e0b043e648278c52189c0ec81ff175a2fa41a88a43145a1524519480b84f20bd45ed826d0c5e25fc4058a0f06a22eb40b18029052a09d415e42fb97a609e45eb82f517b60b34136862f05f6209c5e7851f12fe203c4068a4f072a283c55c8bd90daa0dec3b886e105122f5414a8221058a2b2607482089573018c7e4824b20a62f52413c2f504f22f5c5ed83bd149d0bee17a882705f607645e7482797a62f6c2fa85e9175a0dbc1a88a0e85f707045e9806304f22f5c17a8bdb059a09b43148627077a03844138ab915923f142ab8be885eb09e4003870104f209b417a8bd705f62f4c1658063015a400c0438007212218bc313862b077642047dc901907c6076c1dc80cf069a12dc2598be317ca0214072900b05f22f5437582950ee2085436a824a85f702b48018087212218bc80a82fb0ccf096c15e42f5a12217d42f48089036242c40ef8feb0cce00a41b5829505f6314a13cc26d061e25fa136c62705ea09b4848827903be42da13cc26d05ea2f647f98bcf2122422413c908b217a228a136c2f504da42b281ec395141d2f4612c836684db147c2fa85e9036209b41b48a0f06324284527426d8362147c2fa85e904c20dbc507826d0632293a136c2971f5e0e546208c2705a209b217ac51f0bea17a481e8bd1036242cc17a8c552152427452750a98c5e18ac85242f5901e18bc314862b05ea42a452750a39f420cd217ad0b30362147c2fa85e905ea42761ca90a3141d0bd617b82f5052e3ebc0d8880d10122eec620909d0532309c608821b04e6426c1458b57173a1b8484b81710ee219fc03950b38362147c31785f50bd218ac1ee8369149e283c850c39518d12f465ec8bd7207a2f6c28f90a121662f4414c8bd505d22fac860c64117d142fe26785d4a16740f45eb880f052e096c1398b4901ba42cc5e98bdb17ae0b3440688090a3e42fc5ea50a1859a203440788090a3e0a5c1488bd5053242845e88b4904b603745e990bf84360a2c37086df0ee21e0c36a86e91f920e54180503d852e3f44848903d17aa2f648448fef211642844518bcf217b2eb40b98b48a17707841b550b98c4e42de18c83b4a16b183c2a68646a13b096c1308c1105323152136c34d21620a5c7d78c41010606c45dd8c6904da0a6414f8c5504f22d5c7e680cb0382075c6428bf7204a1294254849f210a31f27d7c0891f5d09b66348089052e30441368c55213a2df414d8c412167088414950b18c4e4244857c1df07713ebe1498291005203247d745f19f9217c436850ad84f62f62855c31907bd42a61ef81ad83ae06b2853c31907b9429684f83dea14709a41b750a184f209cc5eb829917a1427e0eb8fcc836307740d8509d811218a40d681af016e005c04f509b811242663149092a12f02243148035173a424e08681aea1230bbc83cc2e1000d40ae074902a8f0f1e243c38fa4a0d32f542d18be29f6702dc0778fb29e8f3d1c5a440ada0d20bcc31786270c56001c17780ad07620ee40ed83e2815b3f4483482fb05e6001c1778fb90bea17a4313834d06d607841da83bb015a0c0e25c85c4815b06c41ff902920aa0c0c06880ad01ae039483c908f018212dc259822518662e1c5f28cad1942325c7e4804701460fac29286d908e61d34399845ca11f189c2e2507996ee312c04390438966033a814c2c905963082181d0550362))) (q (q (ReplayFast.packedGroup 6 0x2f4c04090750d3a1a8c3c087650cf61a5410f80b1056a30245cec03700e50ad606d80b7017a017c039803100662dd415a809f18460abc8144b9380662e4a10fc0cb0192189c3b185c5187506be0d7817301b600240e080cb0192189c7f182d90b8a2faa0d7c1c1172e06bc0b980db00be41d434e87810cf6087c5bc803300e52e5e0b980db05963f8a10fc05f02e6070483a869d0f0219ec06d80cb0192189c10f8fe300e60b6401b85c510752e4e0da8092907731441548c1e843f05cc0e080db05a23f8a0d7c05f02e607040d790750d3a1e0433d817301b6070406580c900be189c7f1807305960b4416c80371ffa0ab45f641af82e6036c00481c101923f8c16582d117ae0ab45ea4009819202f43148009035e2e5c61c41afa0a6075c0d880cb0192189c84e81af1076436410f483b8c5a18a42f4862b0be6020c03f808517e22ddc624900f096a1c8c28585210af2312c2b2883a843f427410f905303ae077c0e0805f172631045f880db02e6300c0588693173a1dc400090469807427406580c90c4e0b6c5f6c5c518a12e7682981d7213a2fc40b980db1fe12e4e82981d703622e74601817317252e765f6821f20a6077c0e0805f173a000484b815305a640ea5cecbed043e414c0e080bd00be18a45ce4bed83ae01bc06d902f01a62fb45f9509985a60b2462a4ff180be3fc25c9d09b17252fb60cd81ad03ae036c06f8bff16e21c8c5f68bfc835f427410f905303ae077c0e0805f190a301462780db01060b4c0d780b10d261dc435090b6835f032c05e8629213206bc653421fa0a600240eb81df0382032c06480c3017a18a41a6821f18723214602909d189e31d404182d304b630748129099218a329a84cc0cb0192189c25390218b8a32e2609c5a3194d087e00480c9017a18a410f8b97972e42646104c0b859a3f125cbc009172e1d1c82981d717de05cc0ef8c272142070402f808305a63f0a5cbc03521362e5a3a3c6290e8d087e06580c90c4e436482981d703be017c609871d0f0219ec10f8037181640845fb4c0b843e00dc609871d0f0219ec84e905303ae017c6058bf12043036c81050dd85b63142605cc130e421dc434981d70382017c037808305a6437c05880db205e09845f94bed8b461734603421f98261c843b8869303ae077c0e0805f043e096c6058c1117da020c16990dc843f304c39087710d2642740eb81df038230fc10f808321be304210fc34d0192030c10f50df80be0b4c5fa90dd81b602c2867c0dd21930ef418041af88e200ac0d74c13869a414c06480c32192433c609821f843e095a609c0cb017a017c0378629182e12d42388c1507ca0fbc2858c13085d302e84e8c3f04b6302a867c1df069a432486d909d219e09a461f50db8196032406180bd0c52431463e50cf8106414c0eb81c105a640941348bf4a1934274829819b035a075c0ef81c1010a43242d18c4117e20b6c61f825b204a302a864c34d2192433a869cc1f04b631da867c0cb0192030c31382570b8a087c60f50c9810a427482981d703be070406580c90c4e17146438c0718a20b4c81250538012066c0d681b1176642745da9053069a43245e185a30fca2f32864c0cb0192030c05e8629218b11c40168256a1271114218505383622f2c86081df177600245d9909d176a0b4c0eb8baf01b6070402f808301621a543b287090fca2f34320839d077a2ee41308bb68fe7159426447e581960324847400983ae077c0d881c10192017c3f98009175e2eec5e580db05ae43043f290c501621a4c3b886d5019202f47e4824b20a62ed23f2c1b103be00245dd82d703ae2ebc06d87f30bea17a4122836f00be18bc31583df176e0ef43f290c88013075c03780092126036c8178bf2a1271fcc0eb81b1038202f431490d305ae3f8c601817321262e4a820c0c9017a3f24125905317e13f8e02f90410e9a1b64125800b00063f8a004c7f303ae070406480bd00be434c16b90cf001230140b990410e9a1b647e4824b20a6313a820c05f0d061a9482050cfa1a60b5c3f981d70382032402f80db01a62dc484d82ad17262fc40b880fd1f923f940a94009a1a60b5c3f981c10196032402f8627219e1d9434a86d70496002405890d98b8a435e2568fbca19f434c3f981b103be17d42f4824506de433c86b86271425435e0eb80cb0192189c32090d58b8a301a869c7f303be075c0e080bd00be18a484b8bf701b605cc5cec0730cf61e0434e8b9ca1a318a450450cf8d4642da866c6410739432e34a87650e11431e5f882a917d942de0e080bd00be18a40b98b9d82a603ec0d747f3973a075c0ef81b100be18bc3158baf1776036c16b90c707be42dc1de87f3219306c40eb8baf03be2eec1de8bcb218207043314ff19fe21a3a863c1b1179643040ef8bbb05ae075c5d780db0382017c06490c501621a3c3c0867b21362e3c01a817500e54316041807f176a430e1568b6ca18318a425284a9178612d45e04b9d83ae077c06480bd00be18a41a8909717ee036c0b980730cf61e04347869d173a0b446209099852a00a40d74b9d83be075c5fb817301b632140e0805f0c5242645ce80fd02aa142c63d84b518fa021485ec4a50161426605e9098a16f31541a88bb6a16740e43584ff5802202c47fa8664a1631a5c14290ad8e9a1b927fecc0d187a022c7fe42a98442) (ReplayFast.packedGroup 6 0x1e40f081d9108612b400481c101061c645e98bdb179e2f5c1de8662908712b40f180090382032c05e805f0c52252c0d68bd316e60ffc5ea90690162168c25a84710d26210c5ef83e507de1dc45ee872121252dce00481c10196032406180bd00be0a54156802d042a2dbc03f869d0b2210ec5ef494b895a078c03c81d903c2070406480c3017a017c04080b10d1e1a4c34a87810ee21d9433d87210daa1d2c38c845112962fbc5fb8bfd17e2431c3208525052a2e742b08029208205b4284834d02cd252e25681e30382017c04080b10d261dc4390871908a21a543b2874b0d1e1e0433d868500f2078406480bd16e619044a5852518920a44156829717262e125b9c081019202f46208291055a0a5c5c98b7c9297078c0e0855d189a03243148627055a0aa44a581ed036a2e745b9471d8c52189c6208c490c82149459844518196032405e805f0c521144238802d07ca0fbc14a8c43184225f48074719895a078c0e0805f010202c434987710daa1c8434887830e5e1b7c34787810d0a01e40ec81e1019602f43148719096a11b4238847307ca1c741f784bb0e462e3c5e48bbd170606d47ee4bc9810230a45ba8039036a02525dec05f175b16448284b8f80be2fbc5fd8bf912fb1644849471d817a032c314807903c2076425681c100be020405886910f061b7c397871908e20f9425a86930ee21c8438e8bef17fe2fec22390228e3b01e40ec862b0c5a15e405e86290196078425681c100be020405886910f061b7c39786950eca1c2438c846d08e612d434787810e6a1a14313871d0c820e6c5518a9503de15947ee859118651c7663f8c7b0aca111c2614719810212b438c8c27101631f429286ef8b461bba38cc6270c82167c55341af8c5206ba383c5a31511078e03c81d90012032431480db01ba034c06f8bcf180a301c5f98b7117fe0ab43918bf1035f2ff42d18525151101e603c80090382032405e805f175a2ecc5e5808103c643040d78bb5052a00b43f28bcd05b21c1c34e80dd01a6430c5db47078196030c2f485f30b222f0428d84408d3b3f4c12641af80f2032c0648627035e01e45d982d1179643040f18009175a02040e080c900be18a4313869d178614942d18b330c822eec4be8baf01b602c434887830dbe1cbc377c2870b62118234ec1e300122eb404081c1019602f402f8629096a11b42388bc108e600ac00d83e507de16445de8039088a10c438e871f0e421e043c187710e321994349840d002202c427880ff01b62e3c5d78bb9049f06340a041e3819202f410a821b052a2ed20d7c5c5179901e62fa85e9029606bc5e48079071e0dbc127835102961a741c7800903c631d463283d51401093e0d78bc900f20d440a585f50bd20e3c1b7870700be0374377808105ae189c509824f141d2ae686580b08e0f0b5c00481c1019202f45f48ab90da21b543c087710dce1c1c1ce864117d6172c5eb80dd060101e603c8c829813168c620466385b2017c06e86628e8b0a645be8fe9182101e6064814b00f200244be8bcf0e8a032c064862717ea0f2486a85b3000d2f2603c814b001203245e48c0917b625f45e74c0997920eec3a28c8298071e143b6c76d0bbd1d160d7807902960324313897d07620d343a282cb05a22fcc5f8830f1fa11d1602f814b038201bc3a24bc9835e052c2fa85e9071e0dbc3778cb2849f070406580c91792093c36c874d0d2e02c42dc908f19712f2606580c90c4e16d48104ba997921b623a2c745175241d25f6c21b052e0a125d4c6a30eca1b5c82046ef86a21a76868814b0bd2189c2f98a130aaa146c50341af80f2052c00480c90c5217d42f486270be62f4c5f7897d06de309c61c81af0cce149461884b5185a14842858a07072a2a02333c6290c4e43441ca8a8c835f01e45f78c390e8e03240a5897d184e00245e980810382032c05e805f0c5206bc6108295052200b414b84711862149410f831318460374605421f8c5229220d7cc39029600245e986290bd2189c2f981af14a62924292855518623f5452341af8192052c03c8bef12fa309c1698c390e8e06bc61183d5184906be0048bd30102070405b80bd00be03747e2829705360a645ba8fe9181101e66018bed00f206bc10f834d0cce30920d7cbed0196032431385c5000d01e60b980db00be40a403c86c50d8e1dc43b2867f0d421bb403981730382017c00081550a12032c06181af18ca142c21f8c5a835f036c3774079a05205cc06d81c100be07e403c869d0f0219ec3738073006200cc01c86ef18ca15940d746ef85960c020d7c0b7017a2de462b82b518bd01e60e080db02e607d40fc90530c56189c0d7834d076218bc0f2902907c6002405b80bd00be2f9c0408101036a2ea40aa86eb0dde411c3b8874d18ca2e2c60e867f0d2e0b2c02880a100e601e40588039097a3fac64850538c56189c0d7834d076218bc0f2902907c605cc06d80090382032405e805f173a19ec33f87810ee21a7436286eb03f207d45d48bd705960be414b829905222f525d4c1c1020206cc0da8155208e31945c58ba905960be414b8fbea08f18a431385450a9a42244685029835e0d343338c72973b017c5ce4ff196b21baa601c6270776087c1a683b117db00240f2814b03c5202e06480bd042a086c40542b58912028210fc17301b600240e0805f035e)) (q (ReplayFast.packedGroup 6 0xba414a4b6f8102037c2238ff690570b1c16680cf052a03ac61e41af80be2ff46248ca101b6022c47d82e901570a542238c3104420b5c60b8079816200dc6054009801220ac06e80d301be01e45eb8b6f17ca1c8c2e68be880f320ac06f80d30196032431480ab210a2eec8478079035e329c3838cb8835f01e45dd882b01a6037c06580ab210a06bc0ed86290c4e2a245468ffd0c82315a7fec0c90196423c65b407980f22ef684e8c4c977720ac06980df019602ac8428ca50fcb149465940ab835e076c0ec882b01be034c03c909d0c5217a431385f3083a14843f280ab16da2eec5448a79151a321c2d1864107fe2ef45e54c879972142c5e64bbb8be617a420e85210c5232145dd8c8718fe2df4285872318ae2c425b6c5f30bd2107429086290c4e31045da8c4f18a2142c3208b1281571f942f981af0bd2076420e852103b620ac06f80d301ba2db44ff8bbd07fe14940558c64977b2e445de8feb97161c8c6564bbd8c4e2ef25c8cb8d0e4632ba1ffcca9194e19045f540ab80f2427441580d301be06bc7f481d916da04043f280ab00120ffc1f585251972168c5c88259183927fe6428c7f16fa14944ff4b6d9faa2db43918bc49fd3313c5bb8c4b0a4a1c8c6244663987a173462541af9056036c0698b7101be2ffc3918079213a2fc43318c07035e30125c8c05f006e08645c8828a8cc720ac06d86629fbb2f3408081a8982719046094bc98b46116c5e44fd5979614945e14fd39fa60b4c16a908f190d3f4e84e8c41211e2f7a614cbdf18513eee3148fba9f8318a463d8c85096a149463e4fbda01e14946274c578b4631f2614cc4105aa321a516c3ff0c52189c54681a9020228b2608c0b118171a3c3c0867b00ed2fe6239846c905701e4132882a97d717cc2f4841d0a4218a43138a8d150214942858bc297d301e484e8009035a41a45f544638b46118a15ac0b7017a0ad25efc2d321b92f760588bdb8d1e1e0433d805f17a700e42228076979f404c63a4bc9851216c422f445b85a6003400781a908b60a2a415c82b00f209a46294bbd8a161904540482b8196032431385c51055210e02f905a9057210c0048079213a0ffc0e0805f0152252c5de8bc900f24274054894b17a62f3c253882a979f01e4054909d12962f245e9800907fe070402f80b10d1e1e043738bdb0c82313c63a825b179e30725edc00900f242741ff80a91296070402f80b10d2a1d943848bc907352f4e0048079213a0ffc0e0805f18a232e47de80b10d1e1e0437390d3179f0a6417c4bc980f24274054894b108600241ff81c1019602f402f862917922fac60381d9179a32e40808fbd01621a4434987830ee21abc39081a90a4a32a425a8471193e0f941f7850b085e11146494bc980be002403c8843015242744a58bc9179e167c5e9482b8c5212b44154bd38c5217a431385f317e207645da8c4f0c821674624900f096a142c2908a80979f0ffc0e086290c4e06b4413834d179e2fc482281d9176a313c080866b0c82142c5998525201d2f3e0e086290a3e19045e98bcf0dbe1e0c348882b01612f5625a8ca697a7129c05886910f061b7c5e7c29d05112f2684e83ff03822ef65fb8bdb190e310464281d903c62eec05881010d221e0c36f872f177a168c2928463001e42325dec1c103c618a463e90db096a0d3463d8b738a1619aa421c1e500f24274317862b10861f9405483df16e6097c15e4b9382e641d2338c671193e128c6544b7380f242746428c4d12e60a645b94b8f8d1e02c25b9c079183a096c63a49ff8e4631f2001c00300ed25ce1de89729087032c064862721b2002403c909d07fe070402f87e50152252c05888430d1e1e0437390c913fd252e84c82cd1881210e05890170d1e1e0437390c918820a6460840798196032431385c500f1198e06e80df17e617345ff41e38c5212942548c7d096a31ea03cc07903c2078c228c45105b20b6c613445198760b5c64341e383c601e40ec81e10012070406580c9017a017c31786290c56114461d8beb180e321c65c8fbd010202c434987710daa198c6288295005a08542388ca90a4a092c1a686672156087a331c00917d602040e0805f1f7a02c434887830dbe1abc06580b7017a18a410d8285052e3f040d181a7001a00042928ca9096a11b42388c9f08e60fbc8378c93171a11143918ff7195d11460f1862908a230e433184a7105712ac38cd049194d198e3318c4f043600245f480810382032c05e805f0c5202c434886930f061dc436f87210516168c65384b508e232741f283ef0b22424c648466380122fa404081c10196032406180bd00be18a414a802d042a11c465384a70d3a164421d8c9c88a3078c03c81d903c2070402f862f0c52189c31584ad10860f7c38c882b010202c434987710e4211443318bef184e30c461186411295202e1de8aba8cc7198c315862f03c207641ef80c9017a18a43138215042e202c14a8ffd0c822fc4624894b877a149455d4663895a070402f808101621a4c3b886d50d1e1e04373862b0c5e07840ec83df04960d345b986411296198c5fe85250ccd2dce06480bd18823154148829705f9252e3208663077a252c3334663810212b431486271576198c4a5c52518b920ae315862f00f207840ec83df095a00240e0862717a62f6c5e78bd70c820ef441586628e33) (ReplayFast.packedGroup 6 0x2f6c06682c705ce0b742388fc1184e31541f7859101ba29ec63c4bdb94da000c65b839b0012189c7ea8bdb08a20b3c16c83b518460f246124bdb8c52023414a802d08de11cc23884af05220a5c25a90d7039e020402f862b01621a3c3c0868519192dbe6198591192d29b654a8629073612d400190d7039e020402f8c511842310416c8a6d1faa41845ed4a6d8006314461082d91f7a0e6c0468629019a11b4238847307ca0fbc5b78a6c97b71a84004862707720d348138bb5211630fa54ac39b011a000c86b81cf0102017c3148bdb019a0b1c23883ef152a427416f8fbd188630f401c844501ba304254ac39b17b603341638bdf05ba2a5462bc0dd01be2fae5eb872318bd2a5600185e90c520e6c25a808d08e20fbc23690d7039e020402f86270be602c434787810cf62f4c32080af099e2a542a2851715012f4e02f8c9f17a6324a5efc39b011a18a45ed80cd08e20f942368473058e000c7de8c5116de315c0698fe897b70e6c00190d7039e020402f86291faa2fac84e8fbd17be02c47fd8f3d17b6310a7fdc62b1fb309942ea4fd5811a002406880dd01a6037c7f48295003e033c2578c5f055a2e1a5f5c003071e1144314839b096a023486b81cf0102017c31580b10d1e1e043428beb18ae0a4414a8297005a11c423784af08e632362ea82ad191a32960198096991b2e1c5ba8b83088e16444214c578c82000c86b8081039e0e3c228805f01621a5c3a687671f7a30842c885be97d70234040862918a20a4414a8297005a08842378c1f08e63fec01b809717190ffe28481688737149465241a18d2a1d9438484b1192a031c65482d5039e17a42f98641073e0e6c1ff834d0ba631741de8bfd18da061c28b81688157159454a40038102002402f86290006068404684b5096e20ac2388c9d189e0fbc6488039088a2fac65687231716034c05582c705c60bb46328c390536086c1428077182f2d6437040ab811a12dc31480aa97d7020402f80df093a423c16382ef190a073460841a18b92000c653808100be32b406f849b03420b1c17182ef05d231946428c4f039a0a7480b41a18342423a5eec49b00be0fac5ee4be580be2f7622384308343000c6538cad018202ec25c8c9d07d6111c5f28c850342313c5ee8c5720352f760048627076a111c0018ca701be020402f8bdd059231945f4c3c918e92f7624d8bdc8343002431383b9069a0ed465680df0102017c47d8295187208541108c1d006e01dc33d87810cc200440d08c1697cb000c25c8c9d088e02ec060849b01be020402f81cd00f2313c1698bdd81621a3c34887810f061cd436f84c508e6115423a8479051232445c5829720d501e602f88fb052a30e411082d700f23072001c5c900052f5e06e80d316f129b629281cf0102017c7f4900f1886034c01984a917c906be14e82848007000c17782c7019a02fc2928629035e3f0463e8c7f08da11c423983e516dd06be00182ed05c60b1c06680bf0a4a073c040805f0c5206bc53684b508da11c423983e507de2f5c62f8c97191a03742548bdc97cb11146084bd7839e020402f80df093e2dbc0588c8b0d1e11247cf4a7b888a210a536c05f1942317461880df093e086c058868f0d221e043c186e70dbe0bf42d5828a835f000c17480c50a4a073c0d740038c4e198c00143038c520c0a001c6270b8a000c5368525039e0204004862d0bd2189c31585f3093212e425b8c9518fa2f9465083b90a423f545f580df069a040428585490cd629ec16485791fe63172536c525039e189c2e280810012189c0608499096e31f46508c49076a037c47d8291186240341858c5c8007189c001866389661712181c08d015711c40108be880073f6405582d314da14940e7808100be189c7ea8ca10202037c24f80b10d1e1a443c087830cf61cd435786df0346171465080df018202ec25c8c95088e000c3318284815714940e780810c5202ac181808d096e00842384a6d8a4a0024317806914da12cc2e68bd717d2312462e8ffd019e021c5c282c105361f0a7fecc5d18920e3c317862b01ee03b45fe83df170a0b044b9c29b12e52fa6314808d17d211b25ebc62f01160a4414a80cf04422f5a536c06906060b4c7ec86270b8a02042928ca101be073c02f849f01621a4c3b887210d221e0c36f86af0d1e1e0439a867b00d2002406080bb097232542238003050a198c0d180fb001a000421780750a1205b40b2400380be000a331c62d052e198c04f80a500a6123a331cca1093e18b43138493170a0244536854909850c0e29281cf010202ac41581afa01e198c0d740ab9942127c05583029fef00840674fdb8966423a7ecc4b7211d315e8458c74982f32b4040849b182e313c1688fda982f32b424d808101160a44806830b18c92f9663e82ef17c9302e7ec80b097d313440674be5a11631b25ebc0ed058920ae04582e9052a00b431484b708e10c0e31383031929198e25485250102002431686290156023425b846d08e211cc01683e507de125c41580e916de033c1748c4a8157017c6248ca1011623ec17480df015506be25485250102017c31481af097612cc5eb8c4917e23fa4046846d01b600cc239906f059a198a5ebc4b31777189c17485c4835f12a42928081001218b431481af011a12dc236847108e600b41f283ef092e023c4158b6f1fd2)))) (q (q (q (ReplayFast.packedGroup 6 0xc040805f0c52001400683eb085601d40d28bfd03da2c9a219c41d085e10cc1f283eb12fa218465446d1888e1274001808100be18a431386d1190a309c0e785cb196e11442c880b116621a3c34987810ee21cd439084c90a9a10ca368c447093a0bcc040805f039a172c22880b10d1e1a443c087830cf61abc5c885090da2031c001800900be17d42f48bc902d605941b3816d030601d401b8b6a8da302040e6805f01621a443c186af019a0304001819b145a321c03c82950a1608543688bb297231a4c3b887210d221e0c35781cd088e1274001808100be2e442174bad80be1a4434987830ee21abc3908bad085d2f260e6808101f606a25d6c1cd000602045c8c00d03512dbe058903702a92a8e3138a8185de17123e6c0b10d1e1a4c3c087710cf61c843e6842e94db066c31381c3209a2fdc4ffc361077125f63148843811a11c241dcfb9019d20662d582848157189c055439b8c4e0e6a402c05f0f9b001403b46d981161a4c3b886d50d1e1e04373867b05b6002402f8c5b0db20a5c1498029042a08841258c15069a0d445ce8bc102da058a36cc2db05f91b4602f86d08d2f1a4c3b886d50d1e1e0433d8c51011623ec61d838f08a2002402f883b05ba085c5ce8295049605b400f8029069a0d440b18bcc87370bb42e242e386a23f8a0cfc2cd05ae308a055c2e30b89000e31480030156067c25a8c9d07361a5c2298c850986406c0e18fce898732e426182d50956020402f821b0da3164434e44538d2e02040e684528d2f034c06f8fea88a732e416a8629096a3274255808d00be02c434787810d0a114c6328aa3195a1c8c25783c91715114e31484b508a632e464e84ab05aa017c058868f0f0219ec34987710e421b541328cb905aa3274255800900be30e410d859104a220142188433069a0d440028509179601d40b681688737000c0558cb90c52067c25a8c9d095602340408c4f11f630e416c85910da20e6c64281cd0d2d1b460558c4f033e03747ea82dd18c91a5e2298629096a210c64e44538c5212d464e8445088e324479e8cac833f02ac0cf80dd18ca037c2e98cac855b0b74156419f8156329c0cf84531909130e61c8bcf0151114e00180ab000e002431382e117d20ed21cdc0810012017c313808b11f60b9c7e88c39052a0ee41da829705b208541a683bb04961b64368874d0f021a5c37380b105f2070c6328ff31809067e00180ab1972129c040805f039a0b6c05886910f061abc36f872f033e42745e48c4e86070a2c00581a2833f000c0558cb9094e02040e6805f05b602c434887830dbe30e40cf8c4f0b46086c145419f8156000c65c84a70102073402f82db0162067c63282a381160b6c80b8297052608841518c1c833f022c34887830cca1a3c3c086850156020402f82dd055a0a4414a8b8b052e08540198ca50126114c0cf80108157000c004839b14da130c18180ab01b6034c06f89ff05d6206405440ab94da000c1cd84c3060632dc16a808d21ae073c040805f0c5202c434786930f021dc434287350e4202ac0548c551f822a0463f897d13fd0f2614d87cc8157000c86b8081039e29b41cd84c3060632dc16a805f01621a4c3b887210d1e1e0439a800905be29ec5b7800914f618a425a862d0c4e18ac1e480ab1503023402f8a8096df31fc8098c6e950318a422384c9098a1514239842f07ca11ba181c1cf01020c0c16f8c5706060b7c1418a810c8202bc39186270c5e0b044c0825f04d22dfc62943038012099418180ae954718ac7cd4a81a1ae0b4c02f80b10d1e1e04342862b18ce3e6c0468629172232bc4bec29b095e1f365fc8ca4898729b41cd800309861f344be80dd01a6037c4ff82e117d525f6001839b14da130c3e6808d0c52033423883ef07ca0b1c86b81cf0102017c05886930ee21c8483c8003196e017c7e08c2712fa31e23e6c283071e0c2417844c3873600243e684c301b6037406980df13fe2fac40cca7b1fe62ffa261ca6d00061f34314839b096a130c40c90d70102073c65b82d500be02c434987710daa2eb40038c269033001c63d44c38006435c04081cf14da1f3465b82d500be02c434987710daa1c8434787810e6a18a41cd84b5001218b4313862b14f620641e48aa3098602ae63d8ff317f615e405544c3888e16443f98c271fe62fba1e4c629096a002431384c318f60ed41e48c6a9033206464b4a7b811a18a45ed481985aa002402f8627186631fc10d859107720d3412847cd800618a41cd84b514da073c04080090c4e0b4c53d864115460c0c3e680df16dd1f3631580090606175486b805f01621a3c3c087350f990c0e25783028f9b1904313862910320234004862d0f9a11b423880cf06060fbc07584968f9b19043138629096a2a8c86b84af150216443e68c32950309ec63547cd8c4e111c26485450f9a2a0253dca7b01a6037c5c84a7b9876086c1698629096a023486b805f01621a3c34887810f0619ec36f828514f6319c5e9829b07de2e34242846e97b712bc07c8a959fee11c2261c05f088e130a53dc27b18ed130e04686290aaa152421784c307ca11cc2374a6d8c520e6c25a800321ae073c04080090bd2189c2f98a95196e29b484e8fbd18820bac1dc8fd5069a0d845da85210202142c3358a7f0b762a02536c003152a32dc1cd808d21ae073c040862914da) (ReplayFast.packedGroup 6 0x1cbc3778bc9000a0b7c16e846d211e01ac0018009103318a43138a8d0ffa190406780f9195d11b616e8005213a020402f846d0d2e30a40588c850d221e0c39782dd17661a5e2598cac88db0b7400282df213a000c040800900be11b461480b10d221e0c39786970ddf310463f8cb714f6218463e46978102017c05886910f061b7c35780030c521a5c54481a90016206234bc2dd000a0b7c84e8003001218a431386971896190453d8b330b3a3122236c629096e12cc650846d18950b7600282df00120b7423bc1cd14da3fcc26442dd85ba0014004862705be0ee41b0834d20263fcc377909d17060e6c65b42dd8dde001416e847707362e425e5c0ab18f92e4684e880580061c1e3148c9d189e32e425a8707194d11de040805f0dde001416f82dd1fa602c434887830e5e42740018629100a2e4423b4bc98d221e0c3978bb3800a4274229c003010232e4627845310c2329a5c8c6ef000a0b7c0358003001218a45c880f50ffa033a5c8c0030c52189c2628b90900b001416f908f0ddf001416f909d0012189c377838f1fe60ee48098a6d069a0d844028b27170632da5d6cbc117262fea5c1c08100be30fc16a80b10d261dc43508bb920ea05cc5fa4b27897231aa430c3eb08c5130e2618c4e900b1bbc002901318ea17cc37780050012189c16f83b906c217a420e852109763fcc315862d0af2000c3148627151a2a0c2a68a7888ef310463d8cb7096a31f42d1847708c11fce5448a8d0b6a2a1a390c1a9000201da377c6ef09763fec00246ef800a42740018629096e12e426482dd0da331142368c94899307340e78c8485bb020402f84c901620b7436882d318d11b46002909d05ba30fa264c2dd088e1a3c3c08735099231d42238c69000618a43138bad0a9a2a3216ec2610009069e2e68c6e800b00141708009217106861688fc8815718a40458c091089001600280ab0ba631fa055c003034218a405590d7197212ac2538bd50da102ae24c80aa8343000c3148627034202ac0d38c39098a30ea0d3c1cd0102017c00281a10156114405886950eca1d2c00186290c4e1bbc20e84b5034e0b745448c1315190b7603680090e4232b462780f905b91c8603681cd0006116e2b08509087d069e0e6808100be02c434887830e5e1b7c35780030c5232bc34b8fbb01f2086c22d845d0ffa069c142847301220a5c0528b8c8ddf114400186290da211c434887830dbe000c04086290d2e086c40c8a888343001400186290c4e172c22881a10e4212c465684c5195d068661b80030c520684238c591150d06860e6808100be02c400180090c5232e46578697095e0684236c5a1151110ce3c1872e85bb022c16e80ce80eb023423640058006020402f86290866001403c8075190a31ec0e7806d096a31f40558451196e02c434887830e5e412c23840798c52127c24d871880eb00142198003015611443688629096a02040e6805f01621a443c1872f0006189c03a80790dde2a343f98cb68ddf1a543b2874b0d221e0c39781cd000602045c1869680f301b482540758c5212d434887830e5e1abc34787810cf60734001808100be189c4028079151a06a4000807502da1bbc3f9c46317651bbe0048b910dde31da03cc06d001201e462646ef81ea1fca03cc2dd01160a4418a80ce800b10cc001808100be18a406080cd093201e46428c7b039e12d425c8c7d08a232dc058868f0d221e043c186850dbe1cbc2388005001e21843778c4090c30ab41488b7d052e11e404b447188c611746208479055a2df203cc4990866000c040805f0c52189c0e6847108a202c434886950f061d94397874b0e4212d403c8861164e2e0c2318a8d176719046534b83897618b43148627170619042ae84bf08ba2bb480782ad09252e0e6538c4f08ba0ab423c8b8a964f10cc02f800308e2126404081cd08a202c443087210d2a1d943a580c707ca2c9c284843c964f073424c85611965218634887830dbe1abc0e680811f761a5c22d886080f318a425a86910f061cbc0018627100a218403c864115b501e60e68499019a0304001808100f1218634887830e5e126405d80c1000602047dd845d08e611d423c8c93171a014c050407980f2329c2318c4e8ac319042b048058d1e1e0433d88048fe70f54104472180061b463148627193a327c262c641151911c60e68499019a030404084b70972325461682d701621a3c34887810f061a1435786df0e5e11c422e800508b63114156829117060a5c04b447185ae02ec060808108e611d423c8c8b17060ab40298c4517da028a219c0030102017c3148627093a111c36880ab08a211c46428c27196e073c2c880b116621a3c34987810ee21cd439084c90a9a10ca238c6d101561144223849d000602040cd800900be18a42fa85e9039a02c434886930f061dc435787210866142426280f50fe6023423880210056033c16e8a2d02d605940c383668fe71a4c3b887210d221e0c397841d093a000c04087f317ca32dc430859108ba118c23c8c21055a2dd23f9c6290c4e0fac2158ca71952190459844c580be127422380ab0d261dc439084330d221e0c357868f0f021cd433d81cd0c522e443f9808d08da11cc26247f3897618ac3168579088e12745938be50b2230e43f98bee972312ec315862d0af2000c3148cb9180e2dae2b28a82964f)) (q (ReplayFast.packedGroup 6 0x12ac25382d486b30ef410f42d58c521c620d7c7cf18cd041e00780ab020e403c2528c4e820f12a462740ab89322eea007c005001e001c00780f900f2002431382ef077202ac16481070cc60d340408c3306c20e6c5e2846d0d2e04040e58b72820f03e405582c90012189c00782ef07720d341da83bb015f017c2f840ab801e0bbc07c80790b92002431383b9069a0ed41dd805f1896022c47d8fd1052a30cc14b821505963d9a007c0f900f20014001808100be18a42648107213a252c05886910f061abc36f872f035e0b541ae80af18fe32dc63d84b518fa02ac2d1846308c2003c2398287052e0a6c5be80ed014902be4a584c9010218a43fe81a9015e002c07f8285052e0a6c14c8b1106b10d7616a81af00f21324040805f01f20014083909d129602c434887830e5e1a3c3c08685000618a41ae8c7f196e218463e808d0e4612bc1e48b7c86bb0b540d784c90102017c07c8005020e42744a580b10d221e0c39786df0d5e000c31487fd0352002c07f8285052e0a6c14c80af06b21314229435997562e3460f805513410b560d780790992020402f80f9000a041c84e894b01621a543b2874b0006310461f82d514da31141ac806b087d0d6662880030a12158438342d5820e427462081af18a21324040805f01f200144a580b10d2a1d943a586910f061cbc357806b0006066c004862f0c560b54333821f07be28b4229818707fe158216ad09d06ba2db20d7c0790992020402f80f9000a041c84e894b01621a443c186df0d5e06bc17680790006020431486270ffa06a400580ff050a0a5c14d82990cc62e945c38c190736015405d809e835f0bb484e86270cc6312a083c4c901f2020402f810708a202c434786910d261e043c187710cf61abc36f86d505aa06bc0018079050629b422884c9010218a454481a900160a1414d908506b22bfc61d43598992020400181a9000203ec31487fb0c4e2a34004805f1f924144039834d08e205b40b18fdc835f320c16a80790992020402f810708a202c434a87650e96000c0d78c3b185a30cc03684b108b630e20d7c2d50992020402f810708a202c407c8005015e0d6404581af018a033465b86d9202e0a5c21d802d052511c631485b515110d6616a810701f201e40028003001218bc31486270c560bc46288c4514da01b438386411092033c07b83df10162fc216fc29705f106be04581af01f10b56264808100be041c22880b10d221e0c36f86af0d1e1e0433d80f9000a107405782d500060204314862715122a343fe81a9150e002c07f85b5050a2eac5e982970536015c4d08b8c85ab041c22884c901f2020402f82d5184e310465b808b0b221a7410a8293052e405a16acc370006041c264808100be114405886930ee21b5434787810dce03e416a808b202e0c0414b866705260d3410a824a85ab18a42388c50835f0a540d78290820f0b542e48005213203e403c80030c5e18a42fa85e90c5630cc63f821b039a041c14c8c1904ea0d9c1ee866714910b562e480f900f230cc6258c7f05ae022c1748295052207340d7c215052e041a07cc00518c501e607c849d00f104261a88a0881f312ec002862b01f21752083c08100be02c434987710daa000c7e2824b069a199a07cc0f90012189c08382ef077204241cd8359164d042600281091546002431382ef07720d34040805f097230b464e82cb039e40340588fb71889042662d84b91545041e07c80030c52041c84e839b096e12e43684107899203e408381090102017c31381af184e2eec1658c410b8a02fc05c9017052e0a6c3a241af81f2041c001808100be0b3405886910f061abc36f82d50352002c0d742d581f2041c16681091776311416a806d089210ec1f68c428213000c040805f0182033425c84c9185a31ec16b80b10d1e1a4c3c087710dce1b5480b8301052e199c148834d1f923112083c5b3000a000c040805f0c52189c62a8c5b039a12d425c8bbb18ba0e6c61e819f15122a3405885a5150e1a4430687830b2a1abc3ae81a90f0a0424083876c85bb19042c88b3085ab020402f80b10d221e0c357868f0f0219ec0018720834f31542628c6681f3111c001862914ad00160048005213a0b7c07c8499034e423c86b8804834f069c16f841d095232b453d85cd0ce1069e24c849d0942126c1cd8fba81f3001416f800908ee0b7400282df213a01ac00180810012017c3148627034e20647f983b507720eec1a683610986423c65b86ef05aa02c434987710d422c4c07c8a7b019e021c42285a30f762ff40da8b848ddf00246258bf1176a03e40b98101019e3f1c04381b516ed130e040805f09861bbc16a80b10d261dc43508b1309622eb2589c05f17fe2e4c5e24819834e0b7400282df213a01ac001800914da423c589881917212c4e63f8cb701f229ec5e580ce94db11b43778a6d162313143834a6d98fe12c463d44c58c52189c26246ef88da32bc2588c9e8987312c2588c4488db12cc25c8c96834f0b7400282df213a000c004862708da0ee4809834d06c2069c65b8a6d098610742f485f30a421bba536c46d000a002431382df07720d8416e909d0006020402f8bc5176a29ec16a8bc30162218421986908ddf020431486270202142c5888b130b7619aa236c2dd000a0b7c84e80030102002402f846d211e30a405886910f06) (ReplayFast.packedGroup 6 0x18ac31783df00062d4c6118bf3035e319c03180ab18c90896031824c83e3022c3178fff052102ae0cf81cd010218a42fa85e90c4e14943208551043e2aec1b7818911a207cc0f8855d01621ddc3a540918006024405580e396be09fc636409181220ba4313907a815718bc238809101160ba4148829504420b1407180e9003e067c0e680810156033c25984b920aa0a14112827f05aa1542112c2e901160a4414b8225202d0a16001866316a5038e04882e901160a4414b8471033e073404080e3186231745fe8063077a03840558fc481c711c404882e90c4e41ec317808b05d20a4414a8221058a007c14b80ab033e073404082850732039c06784b30972415404081cd033e038c34787810dce17c460280e121910e660018b4f169640bc03183bd1f890a16001862d0c5218ac5a98bf318ca039c29280cf096615e45b58c5e8123189c04880c920f50426238828506ba04241418462850b18bc16085f50bd20dbc001862916a230f46108c4f176a14941a8855112da09cc5bf409188e2067c0e68081000618bc0488b5f18623124031821b07320a142d082bd04e631b2228c0e5093e02c2142cc4918ba18bc314862705822e1414d80d712f20a144c086df0f061a440588557194d0e6662e862f0c560f7c5fe83bd0c5229243138a530c5a18ac65385490aee292a048c4710122002c07b8c4d05060d741cc8067008e1f94261439988e2067c0408003169e04247a380630436154422881870f061b4c382839915ae087a1ccc069039a020400183bb07320d340b180fb03521acc3b286e3050a0a6413a8b4c86bb11c40cf81cd010218bc31482c106ba156414d80d712f21f044bf852508b230e4058821b21610d7600186291e8e0d745a1428381ee18a4001862f16a6319403385250aa2064413982bd181a25e414f903516f1002e238862f0c5218ac1ef800b0506308a005c00b012111de13982bc81f31a54058400b80c618ac317847107be067c0e6808101f211dc2dc86630b9a149460283bd01c2293c22c80b10d221e0c35786df00160a6460e827318e9198e63285f18a4a173613f85508b73023c315862f07be12ec61e8bf11fd20d622d2c18900f911de31782c108ee16942dc8525180a25cc5c545b98c5229244bc83bd05362dc22d2c62917e62de463281b508f3149448644778c5230f45bb8bf1189e06d41de8525123d03e6001862916a62d2c7a380f8812311c431784770122169423c85a1057a09cc612447998463084619862f0c5a0b042498b7508f20a6c4bb45a5812211c4611862f0c5218ac1ef828397de0ef41418a48812311c423b84c90121168607790648993018c0cf81cd08c6169410d85a1195a126c26445a188c6011c07780670b411326077808118ca039426480b08b4b011c0778067189e168629284c38aa2064403e44638c5e18b431482c10926118c2ac84c318be32b414d852512f1156631782c10c522de45c5852512f22dfc13985518c5e17d42f4862b06ce0f7410f44c38c5211e44bb8a630536149463244638c522ddc6278c4b0a4a118a048c47108ee067c317862b07be02440738063039a0204261821b01c6132634887830dbe0a1414b906481c7038c62f8bff195a038485e40e3893602c407280e317e5130e315862d0af218a461e8bf1189e312c1de85250aca2ad2048c62b0c5e11c41ef862d092618bc160862d0c5218ac2bc84c30a4a24345318a83149225e404881ef16e111de0cf81cd0102000c5a78b6116a22d4c03180e50936086c05886910f061b7c142829705360a645a18b4d010e014423b80e9013d11c6264847088a7000c3148627169e2d1c5b48f4716ce0d4422944c98b9609f40018b691e8e13145b344c39716301465681b508f2242223bc62b0c5a15e400186291e8e2d9c5b08b6b169511c600183c8801f003c62742dd800618a43138b4f16d22d6c7a382dd16cd11b62858ae288c711e45314461a0da025a22dc2170495114e3208a2e821317d42f4836f000618a45a78b4716ae3d1c08444518dbe000c5a7821b0b420a2a007cc51188a003c38e43c984fa2d5a16ac52518e9002e142800b043606a461882838a4a30e2083c1071799069e1a88fc8801342644a58c3c800700247e6800317cd041e2d18bb4801f31442c88c20800b02c47cf868e8007002400280d101b6037406f8003020e2f5c5f98c5f010e001c17784b31fde20ea001c00501ba000c0078107034e31920f1c309019d041e001800501be003c2e986290c4e1fcc657400f800a037400785cd18c501e60c38208801f001406f80dd0b96317a002c00500f2001c03c800f09322a8a03cc00f000618a4313807921ae2a2454685b9197103e61de8a4880f30b5403c82ed1fb501e6007807903c6321203cccb30006001403c800f0932041c07c82d507921144141862f0c524214391829b058225e2228c107000618a43138a8d001e1544541855914f212943a387fb05060014004862f0c563ff42288a09043e0d441ee83df040a0df4860890d113e27240b1812702162e8a228c0090c5a17d42f4862b06de0d9c0ae837707ff08242bb43c985aa03e4083800f0952128c0028003050618bc3148ca70e460b045c5835d853625e216ac00f00f218a416a8c97096a32842528cac85ab003c03c84a91959087e333821e820f003c08390d71972))) (q (q (ReplayFast.packedGroup 6 0x1b7c7aa87830dd20abc6a281b71b490abe1dd827307a60df415d82af05ab0a6c14c8d30855f0be443d896101ae049c689421f8106073410f81a2849b03bc7aa8f5120ca197c1c4847707b9069e1668e931c16069c71f83bd01c20b341268e9c8507020c36386c30eca1e0c37186af0605093604182731cde086414c86dd0515069e041806903b206140b18023002e042c6c581a71a6a035c14d803b036e07c65f18288834f03bc6178f551ea24194050865f07123cda08dc11b034e09fc77241a7834e385474b8eb51bb602040e6810100c60b5c10d8351051607c437086df0ee21e0c350870502b20e7c2aa8edc834f0b340d3824d0506375469d8351055a39dc1398eb6855b035c031821705423da41254283859a020c10d82831a360a2c36f87830dd20a6c06b82fc85070d4410d808300c60b34141424d859a3a4c7058dd11a6a020c0e6810105360a24372874d0d6a068c0da81b71c7e3d6c6c541a79d56069c7078dd5055a019c073804704990ab61a882ad0d461d9436b82cd1d6e018c139845b1ced069e10d808300c60b3414586e10ee21b540d3827f1bbd0ab60e6806306a241d2154c3bd05fd046e08d8f08852700b4121426788a2127c2b2868f0f021cd426341f18102099a08dc11b1d5506b633f87710dd64322084c1ad0cd605642ab86a502120e7a0d6c5550aa62ae41cf411b8236018c16b81ad06a2370c6ed8cc51baa02040e6821b05161b7c3c186911be203740588451095a37b42e48df2835b0b5c0318293199238547078dc301ba020c10d81d1172e3f247f18e010daa05c43b88d6d0dc240ac14b82868237046c0f88eab06a206b46e141f1823607c408d82931d550a8e036844085270b5c03180811d8a086c141c28b0dc21dc436a8fc882373a847688e211d7633bc6a682cb0102046a0f8ce0b1c2a3494707806305ae01fc0f842678352087e0d8828a83e33f2414d9073051106c67b286b2835b020416b83511bb633146ea8d1b0237037410d829b20fd04263a6870a820f18cc31d83dc81230f8431a83da80171e043564009820e31b4004909f001500260838c6900160424083819f010a066c2fa85e903620da40d6862b0c5e0f7410f84590236427412e8009012200246298bf503a2018407083bd181e3f12048c08503622ebc5db81f1077a024208dc00b0bea17a40d8810706d218ac084862f07ba046c629828317e9041e005909f00160424083800316be099c6188c7d03622f0c1a885f50bd20dbc62e862f0c560f7c5fe8283877a2802083c27f020d07c60d88baf176e2ec40e380e1077a3f1414b82991f5e2ed2083c0030c5e18ac5ab8b53213e0b341ef81f08123427403288251782024408341f1810a06c40018b53205e2d1c5a5806103a20ef484d8b4501fa05bc5b384a501621a3c34987810ee21b0435081f902a605541a68545043d06be07e816f02a50426001810904c2098c5aa41098016427c084411b82362ee20cfc00316a9042600183c9001606c42fa85e906de09f4084411b86a23092084c19b035a06c400186290c4e2d3c5af8b4b168e018c16b8085038e0d442e58b69094e168c5a88faf05520ab414b8b4d1686035401e846108aa28bc3208b668017002c135810908e2002c84e80030236067c12d8b54833f000c5a9862f0c522d3415e81ae8237000c7a34109977a002a071c1d9019d02ae0ad811a812312e41cd400b80162f64001827f1691003e0268f3e8017002c0018b5704fe31a2005c00301c6003c005809108e2000c14180ab0212067c5b3827f18e9067e253819f039a17d42f485250c82154410f836f03b2061c13f8081159218a4313884703e2326c05c80b104221a542b187650e961572084c0910016003c141862902120b5462741098122002c00782a3050502ae63280ab0a4a04242a84283800617d42f48b691972149410f8f5506dd003e23880030c5e18ac1ee800f04fe2d7a007c62b08e218bc1ee800b0122000c007828304fe2d3a141c2830776018c178827f00060b747a38b670c820ddc229818703b2189c31488d100da022c001862f0c5a178c2fa85f302c600a40858293168a14041578b01069204ac4fa42f1894e04240cf81cd010207c406280c904fe000c7a38b671936190405886950eca1c243a5839d0ac20d342848453030e05a2141c00304fe2da2084c08b00062d4c077819104e6042400c804720160a4a084c00316a601f6033807c801f18ac238862f07ba002c04880ab050604240078c3905471f9426241098c5611c431783dd001602442fa85e9016e07641b7810908a609cc15e9064801f11c4048800b01560a0c2fa85e9001e0dbc13f8452801f002c15180e9010e024423882f10c5201a4067800f05ab168c3f28a88801f000c5a8800f09621322151c471001602ac1ae8c4c8507000c317862916d2314465c82730a4a0af460f81af853225e2055c00316a6308c61e82830991002e315862f08e20f7c048800b18ba2ff41de8ca71952189c3208a52801711c4048800b015606ba142c0e5202d09360b6807c815718ac317847107be0244314824d05460ef41428c3b0ec630e4292881f01550a8e2f88c04850b18ac31783df050a038403184a70c5618bc1ef80ab094e018c0e6808105450a1665c852506b1093600186290c4e2da45a58f4716ce0ef43208aba835f) (ReplayFast.packedGroup 6 0x6920d4c081035110c60328430812701fc049445f810a117a217c065085d10d6032843484a3018c128415980c205620aac06102a9055e030815682a701840a9445d810a117204ac07f01290a2e041828a8513020c14446618ef21c9a329c7790dfd19463bc86a88c9f1e1435c45058ee21412326c7710d99192e3b8869a8be71e045c745018f0214022f8c7810ec1178e3c0872c8bbf1c5c38a45cd8e2e1be22e5c7170d7d16e63ac87568b4b1d6439e45a18eb21caa2b0c7590d7915763b4875e8ab31da439445138f12144a2abc70d0e9d154e38687368aa31d343b345358e9a1b3a299c7650e9514c63b286c68a071e0c281452f8f061b2a296c76f0bbd144e3b585de802319bc00845078cda0042282c6690021140e33280108a03198400841b180be070c06e8175006a06cc0d841a180c6068227fc10100c24022154c1c3055113264138a4e898b076c82c44c381163dca23bc0551ed911c60368f3a88d3023423440a7810e029a051c08701450d1e3008346869318041a4446b811a11aa237c08d08dd095e0358256852b022c14a428f81160a3a148c08b05210a36045828c88c7189c329445b8c4e194222ac6270c99114e313864a88a3189c32744418bfe140221fc6290a5d10f63148530887718a429944398c5214b20b1c06902c505a6034816882d701a40b540a1810e028204fc087013d029604380a482cf01a40b3416580d20592214c5ff0a0d0f862ff850287b717fc27f43c98bfe14121a2c60106890d2e300834a868718041a141ab811206aa1cfc6290a690e76036843c873701b421f4399830642a21aec3f508710d660358f288607000c5b342f180062d9216fc00316bd0b760018b5a8577000c5a9421f80062d420f8c0031695069e0018b468313000c5a1411f80062d5a08dc2ef208502c6784811b0312069c0588eda81f701a40ec818702c502c616680b101f6382c6928e0f1c0201fc14d821b060503ee07d811f1d8906c65cc8072823f0204166821b05161b7c3c186e9023e03746ab829b05f9047e1668ccf05e232f207dc081059a3a4c66c8e3f1a6a03740da8033053607c2058cec5050607641668069010602c46b68e0b1992349401a80630436037414d82870dc21b7c37287710f061d3433f86d50dd21a3417f8fc905f2024c0b6811f0726058c01582dc8163020c14181d9059a01a40e681b104360a2c37087710162058c0b6818706b102c6166808304360a2c36f87830d221b843b886d50cd2018c0e6802b01f6087c15a80dd0162414424c82bb036e00d400884290876354a15dc4991a2600cc0088429087636c215accc1036e32f20d8c0831a6a362c14d80ff036e0a240d881a285070764034817f1fcd069e08d81a71c2a3a5c75a8081039a0b5c10d828b0dca1d3435a8ecd050639241548d9d03060aa46ce810b00d20b7c0b142a9810203fc0d981a2850701a40ec81870575069e0d38ec4835b19fc3b886eb0601069e0c4811b034e0ad414182a9199238040d68d6d03063872154c21b01060b34034835d05161b7c3c186e90732060c1548e52873335e4154c29d05510a0e1668cd91c1638fc06e81cd077a0a0c6c581831d390ad60348eab056a332470081ad1ada042c0b18e1d02160b7e027813f1f7e0d0419f82bc835b03741668175035a2ca215ac21b00c6020c166806905161b7c3c186910dd20d7416f810b02c6059c15a80dd07320ef47344399859a0c0215ac0b70216013c0e682cd010e2d746678cff01c211440588cfb095233dc289814101420ad433b435d859a020c10d828b0dbe1e0c34886e10ee21b5433f8669039a018c07f821f0366333c06e803501624144008807709320f94210843b1cc50b7e166808304360a2c36f87830dd233048678d78850705d40d9828303e9069e04182cd0312046c0d3821b05be05b40c3817f06b21dc4370828a86b319fc6728da505ff037459442df83b201a415dc163002e042c15d42dd8436018c04186e10dbe1dc43c186690cfe1b54348801100ee41440588421093210ec71542af81d2021c04f8209055e0e2415e42bb81d2021c050809f0416082432f853f071218f430085ff111a2e820d3c189023633640d381871d39069e0ec80e900d2058c0d381d90575069e00b80dd185e03a40d382191cde0abe07480870142027c10582090572197c79b41a7802e020c166808705161b7c3c1809f0dd20b7a0c4c11b0312385474b8eb50102073416b821b05161b943a686b5034e34fc15782dd1c9203540da82ff053e39f41398ecc85bb01a40ec818502c50abe04080fb0216068c0db8d9c834f0abc76641898236069c0c4827f1d6d09361c582bc83130b34041821b049a0b740c48d251c020a6c181c2870dbe1e0c37482a88313086c16681891a8a394c178c0d7053606d417f41898436062414d829904e634c20c4c189059a020c14586df0f061ba437087710d9a0aa469680d705fe06dc17880491af10bfe041828b0dca1d34346821f0002024a154c2cd05510bc669681b71af2042c09f8333068238e401e823485bb086c04182cd0516039c8328297055e1b7c3c186e9059a394c154c0e105510abe02380e700d21692126c21b01060b3403480ef03b206140b180fb021609341578d2501ae0a6c14386df0f061ba417c82bb87760822157c1850436020c166821f0516)) (q (ReplayFast.packedGroup 6 0x1a40f080ce8533186432b845081c701a4071428b81a600cc0394287819a1352133c5410c7900461f3842e8017002c0088ecc82370784034811a83eb3ec436140118016004475b40ff87e21062068c64b0d11004600580111c3902c65bd81f6814f3c7c2568f1c80233aac068801080173b6c00580b11d56029c07f80e11c1e086c1658d2505361a7207fc0ff0dae34ec0fa817502e636541cc8dd483eb00cc0da80e10d0e01ca07fc0e101fe34ec66e81b504e607d401e8e7683eb0b2c1398e7705420db207fc0ff19f906862a0844081ff086c070827305a9029e755800b014e383c692821b0d19029e0088ec48017002c76d40798b9e18f2005c27f05be02c40538e93188e383c66e82cb010203740058d95073237540e5810100f2390c07f82751ced03fe0b98063042e2e7401b86770cf619f428184991fda401c1f28155044a142421582a31d7d01e60ed82ae8017383c03c8e4302ea0bfc33d800b055101e607f8ec301da383c06e80810596018c04381db00f237540e5817105fe19ec2f981a11d9212b476341a189320bbc067806d1d7e12a476340ff81ba383c04082cb00c603fc72181c302ea0bfc33d835b0be503fe06e8e0f01020b2c031835b00f237540e581710d2901e61e580e903b601e2053c0a701da0682068c29d03e9029e0d080e91d5609fc0588287014e33240688d6d0732370c0b9829904ea3812068c21b059205d414540a7834203a41438eab016203fc053816d053209d474540a781a20e6405381731bdd029e068829903ea10b414b804f0386018c1648083014e11cc13383411d1910b60fa829705323a241a0c3410d690f36016841681a31b1c13a80d0850f004470041a1879a3aac10d827f085a03840d08cc9050e35b402786d483430f34216816d1d5603fc0d0804f00a20342216c16d1d5609fc0088cc91c020a640c68e050d5e014415a43cd9d5609fc16f80b1085a1b045f08cc9050e35b41cc8dc302e619a414c834d079a3812143c21b059205d417f82990cf638148168051050d1b062168eab016203fc3608017009e014482e80d102ea05cc6b241a184360682363c1751b691b0615a86d8885b02c40088e0103b6413a1adc49f1d8d07d607086c681ff004475580b101fe02e405b80e701da33ec07081c30436018c164808306b609e47eb903104960d3480f83ae81ff02c4755801101fe086c02781a181c21b5207fc1f502da03fc0738cc10366068207fc1f502da038410d80630592020c2168cc1036603fc3668cd500a20a1c0e186e320e2407429890a5034a07dc2a38cfe885b05b410d82c9008e10b4143c2b5050d10b607081c300c60b2404186e320e2407429890a51b6a06cc07f81f7034a151c78e41f5885a039c67e41a1816e02e407081c303420ebc1dd86c103e90d6e24f8cfe83430d341ad81a119891b0605b80b905921b243609031203e1b7a262c4c5075d10b6070842d0d9a09d466a46e5831a082236fc21b200e092c36ec34d075d1ab614d80330d591b6606e86c68d5f086c16482870dc22d6435740119d56004436bc0dd053a1b1a36ac2c9013e0a5c34e43cd8682014435a80a102920ae42a083cd0c791b2e25c8f408d5f0bfc6da429981ba0b2414c86ae81a3086c16480d105323604145c2ff0cf640b414546bf8a261bc2068c0dd04360b2435782871b021b845ac82fe80233aac00880d08d1b0a6c06b86be81a3034406b8cbd04fe3512068c21b0dae1b6465e4011802205b40688691199d034600880b101a2339407481db02da413a331c3b1075e1864262c2ef08a50346074816d08590046058801101ae034469684c5197910c61f38430898b035c2628d4481a300440688e68885b011c03e42b5852e027a068ccfd01a2064477b40d1808e034403e40119d56086c36580110db234b2008c21b00c60b2404186d7197a0a6c33182870dc242b481c8f430d1a092c1a682b5050633140e5810102aa09e4284842d093233dc15183e507da004401f8cf2856b32f415a86d519811b5e36b82730436351436cc29b0d7d1b5e10d82d585aa1afa36ac03b01251b2e75586cb199e1b3471c82731ca51b3610d82c905321a72365ceab0d961b32368c05101d21b3e15c809e8d9b03a4363829705323354028809e8d971b3436541a183423f9427f46cd852e420a365ceab0d8f086c35fc2c90d391a2e08081c30d121a2c81c853102a607d41a686bd87760eba35ccb5900e5028e076848901451ad6027813f0052090a359d0570d050f361e683848d5f086401b86ad850e305c03946a981ee082a1f9c53f041d0fc61f983f10bf91a8e0398fe109fd0abe0c682ae8d43195c30c84528d3b41f4143469b8b72159a34bc0f709a91a564d182fe8d0f19f47d882a501250db6343809281633aac00480b1069a1a541b68ec4855f013c157436d9d560024058834d04360b2c1b646959da23ad4169821b06db0a2c3708f4304950d961b285ef06d91a4e14b847301451a4602380e700f9099e072826682130754084429380360a4a230c07f08c11a3e031869c8cff035483740af859602ba33bc1c5204919c61fa8f568cdf0b34864466d80fe2e520d7c1c5035d19a60e28b968ccf12745f2466580fe3292331c2d120ed01de02f807680e7017c03941a38102068a125c0630495025e03f8096850f020c14341a58102) (ReplayFast.packedGroup 6 0x12ac5a284991af235946ce8d1302e6071403f80330b792d162c882d909560314034805d003e02141f585510b460a3c6b08d0d1b2235c401980d302e607142dec07316b216f25a1ca6d018e031405a806d00d6007c74f8ef11df2111426a85c91dda11cc780847f09560b642c88ef707d615442d182951d712cce7bd8624966311147754b2984ea35fa593c0330ebe0252068c1b901a12c4e5898dff036e34aa589c1b90366348a588c72308312c060c6820a95ff195431e4ae38042004c20b4ad782e6359a564c06d00d237240b88d76957718143214ab980ce01b467c42118796084255ac7390c491e160e5878483bb030c0ee4aa38042004c20c4a8d84f61752543c619145d0c0e033830281a30254068812e950729ec671414d829e05347fa4a7b888e11247744a79888e3bca536c06d00ce340c2238f1894af01b403484471bd605cc7334a5380da019c682859119f1292e035806900ce336c6e981731c8128be036806909c21472516c0671a05282631480c7016a3e2426a478d818602d4105469b8d361e323d7c6f3066d1e863d787a08cdb00e4222866c94030b2c34745f78bee17ec1184731842e1c6e16c8224881b126c23a845d081a1c6c39849ff89723d72157c655055d27d617589fe8e67186c22a45bd859e035c82f455188be16f42a8873282b3072c0808158934301840e98278930303a404f43fd89d60b461fe85fc82ff05fc0b2425185a209424bcc1f30dab1b54312497392e625e4437812b126d25e6093812d117925ce44488f7025227a23ebc06900ce08140ca47a18f3a1e8c09687a08f5f1f5c3d7812b0f6d1f5e09481270fad25b627089618c3a17f24a5c65f1ec11ffe30e851a8baf175c2ec87fe86a7186c1d2835281b3138c21f80d90e451d5e0ed8756923f187428b48fb865604d41a4489f872a0f0243dc7c3010e022c1858863847a0afa413c23d06951f0e41387c290c30e1c1a14849854234e240fc53f103d211e10283e2908b02340438027002a106424a483b8642049c19b48278b5e200a412c3370b9a1dfc796481f811a021c26784929037136c27a443b811a022429c843a9033185c7c3480b89b213d2402c08d011210f23ffc4f5066e173439f47fd810e022c160443b89c610ea3fac38b0fe91fee1c4808701161fea3e4c8630b561f223fdc30b05811fd611e82c28457182c11547099b5206dc6a746fd840a15da1a9c65908a108ae1a9862304561dfa329c6010e1114a62a48528873f1ed41cf86530df91cd61c487348fc718ec1f146fd810e022470f8d49036a395a329c39f010e022414187ce873f205c3fe87d50fc60c8401180bd02c6052c05f80870112182c1c183af0fea0e7c1a986fd0ca61bcc3888337078206cc3fd47fd804602f41c081628ff706e469047f3836e34ba1cfc7f5017a02fc1d7802302d61f8c1ca881b05321ffc0f7839f02c6060c0c380891c06021c69781b71af50e7e3fa87e3004602f40b580bf075e023404487fb0fe613a41cf47fb8fea1f8c05e802302d602fc1d780b3010e0224141820f0532206c1ca8e191a8206dc6d147f3810e1fcc40287fb0ff920166a081b51c991fee3f9808d072a206c14c87ff03de394c2928e588fe702246fe8e1903de0e543ff829910351f9630c84508f9f369c70f81b71a911f060ae87bb89c2146a153c6f3054e0ce23c4c22d045e17f23c3c063042e14023c2c1010e991e0e23588430a76106a11ac21704691e0630686448ef3076c06747779dda112477c477189720e6a110c221051d1dbe025807c8edb1e1c3b9476b8cae15ca3b2c0690ec91da636a8f2c8ecf365c2d18dbc8ecb01b428c476385960b3c6c741a3839604040d1476185c20eba3afc6b90d111d7684080928eb33a6475880dd094e1d323abc08b05ce033a3a7c0dd00e51d360308b6e8e970164017431186220e2404d82c087cf0fa41f38ed68e8f071481d81568e8b3e04388473d9e62190a39bc5690b721e3239ac30b07c51cbe11e83428e5b04ec1bf83448e5714f431e47298a7a0f6a20dc4e9087d052608681aa8287052400b81428827104c00d841a8e4f15242b447238a72138c220472186fe0d2a38fc15d0c3a148238ec61d06d11c6618c80908e2f13841f047158cbe15ca386c53d0e1713842204709870e18f2383c327068d1c161c383448dff18740ae83688df318740ae851a8de319747ef46ef8cba18f2371c7530eaa09b417a84f50bae188a36fc3370bb2188a36cc4e308711b5e2e180ce8dab27b41e046cd899e15ca364c38f07811b1e18583dc8d87020403f81bd83de06f2295c4db0a551b0617390ae8d6b021425385f28d5f021c07480ce8d5b18ec247469d80a6028234ac69d03961a5234ec69d1b7e074c712469d83a207340ea8dc68d2b073c0e68de48d1b3ec438f46879fda1a12325ced90af7111476a44998932333c0698d2c8933036c06a8cbc88f714dc29f8f35002e0282023c0470141077600e8f348227077408981aa885f15ec319857483eb024c0fa81f6885b07441a8815288570374168821b0d59036608681d7035500fe06c803f08f6025a08cc1ab1f96046421c43f78102018c16b81cd1815002e005827b1ded0f962c285fc87330324104436d87f20fdc2fe435b809201f21a0c53f091d0b7e2588f5c85ab195c157c5c108a50aa61938342853b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38bc06d85a08423040c0a6806d003a004c3b385cf0422168c1278ab91e2e399c2248a570aca3c3c3d384fd0cc1093e10885a30eca01ac03483c5088e3ab46fa8e6b02e6000424c4211803a004c217853d049d040e0a6876500d601a403387e105c61d9c2e78103157212a466f8d01198e336c07282cb0a161e5413a89a119ae3f5c10b824b069a0d446788211067f0ebc2b94211818602d41e2818d0421040e3b3810300da1afc0348f171db237ac24f82cb04ea3a1c19f85a31cce15943cb8676867f030c05a85730aea197c37241038ece1d9403580690952111c7568df51dbe09d40e9850b01ba0004747879502da01c410b8a010842040a171c7e1029a01a45178003107e0cfc171844510ca10ac1db8d668857053417187e1145e000c41f833f088a10ac4328765018602d42c78d9f000205b40b98859041235ea2c7c44510ca000c1db442b90ca01ac1db8d8c85c705343f08a2f107e0cfc001806d00d60b8c6c48c2b076d0b8e0a687e1145e20fc19f800300da01a41718bbf076e358a171c14d0fc228bc41f833f000601b41718d9b18b20ede433807885c705343f08a2f107e0cfc001806d05c605cc6d98c991cce219c2b842e3859628bc06e814d03a61f8441f833f1fc60b8c1a6800300da36cc64c8f0710ce18f41d7c0c50186197c32b83b6867f000c06280c300da01ac034833f1b663b6464c8deb1d4e0374165807903a6213c73381730cd20b8c1a683af1e0d0cfe2e480c7016a1354001801d0026111443280790856213c19f858f14a6292c3cc4a5389521d9403580691ba63ac4720850b04ea0b3c3ca86771ce11e6606e844508e61d94034805d0002372c6f481c904ea12246e78d1d006e1e62000c4a900ba074c28587950001163e2228e4b04ea163a000c0dd059617cc3a6867b000201ca525c16d027d20fe0a685c90eca01b403580691de2378474f8f010a16164441f4a2f829a1d94036806900ce33e4663850b00ce01ac66d85c914a620fa433c635109e15da42cc65f0c7a0f4c2bb45cf80da21642e78db290b3019c66147e184f6174c3b3c06d0fc23bc43a3c4471df10f163b2806900ce334c6808cc70aca142c41c414d9b7605345168747088e11143b383c50ba609ec77c484b84f63bb23b3c84b1e250f165168747088e36ec0a6865b10b20f1477c884f0af90f166dd814d145a1d1c42c8445018a030c035806910ce1d9c7308eed1bd23a8c2bd80db02e6071433482cb05c60d3478283af878a0eba433c84f1dfd1d9e3b38ae290b31114432865b10b1219639e8c8e90b3000c31e47c18c3a1f023afc0dd00da01ac7368d33006e0a843af86648d4700cc35148559dfe09ec770485183a20b8a3b6c76d1f25213e0c6801d00260cfc09f484b8042004c27e88318a7e10523f0c06719d11ba617e852f0dd11f2e05a801301411e6616582170542118404b84250d123d0c1124767899e05323b1c60b0eb3421c7c5473d8042004c2ff84188d3739542238e508b2739742238e5e829b1d1c0a6869b0e7a111c427806b084e164c41c8ead150e172442a8eb10b6a214239ec69b0e8e0534035806719b6213c2c9c853084e164c2c888390c3e2a1c3b9873d10a91a6e0a6806710621a6c551875919e91a6e0a688530e8e1114418869b0c491636222844700d63a8c2c6858a8eb31024425474780da3c6235fc06d00d63a9a34dc77504da13e233fc4890141173e2238db88b4306d4593458d8b22213a181c61f0a261dca0a6c563029909e600e8013028105361818a2c820b16843be41038596017485282791402140c7eb85930b1a040c082824b0a2605343b9861f0f590c0e5368b330605163e03580691d323b547718ddd1cfe11fc25582d91db6021433b42d785ae0b8a24cc27b1dbd0c0e33f844509322d0c53680210026219421383031082162c20c8a87145e219c301869b0c85162e78885c91e290c0e25585b30f32111418180c7016a01ac21385910b16163c61a8ead1d4613542e785d3090e11fc31e8e991d560cfc16787e10d7e1eb43c68a4a8d7f01ac74c80dd00d2374c02e816d031a39040e287470eb20c8408286bf066d19fe5a1849914da030c05a806d1e2e17242e98f1b1db22ccc33f8b011ccd19fe036806b1d4e037416c80691bd603140618173038a19a43d682e3069a0e0c1d78f068cc30e040a345a3831a1e3224ccb4314da12642d145bd8a821c2a2d1c5a3166621642b387550cc2162422545a380da2ca224cca6d0606111424c842b1b71126601080130bfe10645cf442b818e02d426a85c9085601ac6c38daf0b220b642558473018a007c24c8dab07d615442d182951b2512660358d870ba6366406e8daf05b211cc062801f0902120c03c8d1100fe19fc1478d930536418c5d48664885711cc2e9847f0912121c03c85bd1b6a031400f8085094619fc14784990f1a05b46cf8d150ece10ac6cb467f818602d402e801d052e0e240d5820f0ec635cc6878da11ad600cc16c867e8ec701a402e80dd0596405c17e86e91f62199468481c51a0d16f606180b500d601a402e801d1b0a357c6c58d0b01ba1d8c25180330b7a0a5c1c484610356083c0e581c51bf516f60358d8f1b16031400f828f1b060a6c2d187ca893301a402e84991ad236846be8db71a2e03741658173038a021425180331f851266034806700ba) (ReplayFast.packedGroup 6 0x31408e80c7018602d40348067038a135406887a70b1a06542438079036f0f4c10740d1838a040c0098171003e111c22280fd00d6174c068857b1d46162c17f82cb0956164433d8fed0be20254216876d0b7d034600f80130c4a1df42dc80c7016a071426a8473020605c4223811d00d6017415a848715461c2c0db841f0a16108c7578d5b01a215aa0fbc1e50ad907163b2801f0026111c0db850b1e4106de081801302e2007c223811d00d2019c41c87a50c4a06543be81e50b7215b20a9c06d00d210aa009c103003e0474034806702a6004c0ca81b7084a1eaa0dbc15300ce040c08e8069002606543c78cd3018a007c0e2806b00ce336c07e827b19be0b2c070874d0a1628b2009c153018a007c081806700263404221849d19ea07dc0db8213048e03f4033805d206601fc0428cbf19fa12143e5424780ce072c1e28cca836f019c00f80131a02110c67a81b7076e01ac66d834d06a20cfc67841b7818a007c009810301fa054c0338d01093a06dc7a541f780d6019c66d82cb03ed084e03380e503ef09ec66f41b780d6019c66d805d07aa0f2c66f8cf1059603941a881d120661e3c1bc87908027054c0338b6300d6336c17880c5003e040c06380b5002613540db865d07960f4c678878d0c7a0d441bc837f0a821f9c3d8812d0fa106de05a8103003e054c109801381fa030c05a8067003a004c2b187651a06074c254850b012a1a9c2ab87b90ab6148c79a8ccb036e149465f8cfd090602820a9c067018a007c08180c3016a05b40b78cd302a633d42218d01041204743c6856f085207da0a9c067020605bc669816d018602d41058103018a019c0b78cd316c60bc41db815307ae0f4c31e415380ce040c0b6816f19a6030c05a8208818b040c03380c502a605c4674415380d23782068c03b00fe03f40e2849901aa1a2434290390a0a17cc1238152818b01a46f08067003e040c08e8069032e1d9477f850b0f4902560e9850b02a9007e0368ef100da09ec76c809502062ae406e82dd02e2007c35f82cb05fe1a0c81880d080430084009847f1e7a1c8c20a401f85ba05c406e803500da1afc17f867b0cfa3fb47d882751aaa0084009801f08e6105a00fc06d003e025c1718297053603142618e7485bb01b40348dea856b02d4009867e835f074c0a940c580da01a46e68e8301fa10b204ac0951572040c03680c5035d07de102837d0f4103160368c9904f603141e583d300da019c16e80c3016a15c4105816d0c960374036806b00d237ac7538f0703870b2c42840c584f601b406280c300d601a43258deb1d4e05c407e82ff0cf63fb42168f07078a38bc36e84fe835f3c3c2248f168163030c05a83f2812b01b40588e51012a09ec723412f83a20b5a04ac10300da02c47288ab90186007404a858f02062ae4058806d023a2b240358e3d05fe1a0c81882cb01ba034605a80130569025603680691b9203f408e8ac900d638f417f867b0cfa1a647d880dd006a04bc27880d11cca06bc72e84050806025469582751c6e1e1c04287930906398a0d7c06d0042004c20a84730912025469540d180da008400984bb089210642c940b180da01a406881af016207146f540b180da3c5c55c810302ea036c01a8565016106be0688103018601b400e81b3035e06ac71641af803a030c0818ab9089206ac0d9817501b601b405a806b00d201740098b131c12386c6e08e27014207142428e2b04f6021424d8e1305fe0b2c4d140d1818601b4034801d01a207140e181ab1b81034655c810302ea036c01a80c7018602d4036801d03ee135423981af0d7e122c06885750a8214ec2438f3516261edc2d080c5018601b40348d511bce389c24c80fd0d161a2478190390859034603680690e7a2efc6448b8101fa06e406885a188121ef2245c0c7016a1354036848b193215d6036806705ba01e21f3c48b00f106be06380b503ee13542398ab9020605d4036806b07ce174c0d78e9b1d2a09d43af41af8ba605d406d8035018a030c036806900ba01cc33d867d0d063fb47d890310932346469e81af0cde0b2c180834d0d7a352a1f3c0c7016a07dc26a8ab9020605d406d80350026122424180730cf61a0c81886cf016a004c1f3830f013d0f9e06d803500da01ac02e85c907ce15d47528ea9059e1ad22bac0db016a004c16582b5856a0bf21f3c06d1dae0214036806b00d23a546ec8ed31cf603f41f3878683ef2ae4081817501b600d40fb86b90d8907de2b18ab9020605d406d80c300da00740fb85750b1f06ac589457582ea01b405a80130142122478780b500260284244853f023a01a4033819508521e8c20487a88acb159453644998372035404a436f8c3a0dba215c5190f4910863b28840878b030c00e81aa876f0084009853d1061041630f810508990ebe2a084e1079102c6058807285c70a8404b42798cb615e2127c55b0aae1a9a108c2170495053639f85cd0671040e081883f0421040e0818021003a004c0a6853f0a7a10541278147070205020a6c2110206031c05a84d5090e0534127c06d00ce330c6d984451b5905360818211018e02d426a86330c6e18ec50481dd091615042438473097605343b2806900ce007400985a304f2051c0b6837f049e0b8c2858cc7088a37a2171c839105a1ee4420881d0dc607bc2b6424f80da019c67c8e671aaa)) (q (ReplayFast.packedGroup 6 0x103c1e448418cba429a201c403216920fe11d8241005d20e61c186f08fcf18743f348358b562b12418c9ad0b562cf230bc5af0b4e26ca181c60b060514b630b83210a5920b607c85330ab520a60468a948e6f0c8409583368c8f1cdc32348258a92153446341b7881206da3a2cf8f0e8a0cda40ec5450ad1135606584d48fe70ba432c845a8fe313ac2fe47e786f63ea21b7c15d06dd14a626d85288fc30a0c7a247df8c0e27f23ecc6050c16181c51f47d789c21a2a3e8c38f08a119de33b84948f73135c2ee87b88f97155455d47bd8a9a03423dccf9707911ede093833888df0fbc23747b18c0a182c52146798cf20ce23d6c5ad14391eae0f785688f5316bc4c2430986120a02337c5490cdd1e9e1ca90b48acf12fc2b347a583de15d23d1c55516291e8629c84e307b61c8c1f7879d80ae105a3ccc4e30a720f6a3cbc6050c0e2bda3cac5830c291e4e2d982f30ba91e467bd8f9289e7102427946438b6a1834321430386420c0a3c7c12b0841173e0f785ce8f1b2cfc2d68af88f17169c2d589ae8eef04a44484615884e188c3bd855d0b29144e19086150a2514062c185b50a011d9e3b387770b5e2c0a3bbc5ab0ecf264c2d389948ebb1d742d387668ebb1d744ab46b98d723cb23b3c5af11d91d7e2d3875d8b5623aa3adc08f037d1d6618c80c48ea3133c2bc431b8ea225a42d789f883c70c6c0f147518b4e16ac4b3474f89761d362d985d487f70c8419a42d187f60b4239ec4b7019d1cb6396873d0b5e16b44c7473d935616c4579472d8b52169c2d5898c8e3704b4210470980a202822ebc5a90b4e2b82210c5d70841173e1ca85ce8dcb16a42d38aee8d8b1b144ab46dd8b52169c55746cf825a1d62366c9e50b5227e227bcf9509ed1b162d689328d7f169c2d489308d7b16a42d389e48d730c8485146b585de175234cc5c908a51a2e31386190bf91a2619b8321141519fe0f781eb11a5130e1c484c28cf33e84312442d885a248233bc8430996125a33ac1ef10e519ce2b48f790c3d19be2a68b0e8cd30e543b441df83be0ed20a2c02b00360512322c64516151996275802e8c8b169c58246118c220e5432246618b06181c181464d8a7e192e32d86cc8be312dc1748295005a210a201c4030f15108631187750de609b421045cf8ce63e2a2dfc3fd1085168e0f781be8b4304b409588768b2713b42fe458f80b210622c6cf8b0e8a0f0a2c5c5a7124115ee2d38a148aeb0f0c4f686208ad71ddc67445658b4e2af22a8c7430ea114be26584b70189148e7bc86248a0b195422d4501884e165227fc4091eed130e18582c4894718247d6449b864204b4412449983ae033a245c313018910b60f688aa829b053427c442b83de06ea212c0b9016e0a5401481aa8847075c107430d861a0b12210cf9509e90a161668284882b181430589be881b169c4ec440385ea3e4a1f9c4a70aa107d606a81f487af0fa420643d589d21be21e9c0e5060102be06e80ae83bb18240ee42e3807a0b8a06cc53d01b10f2e2ff896c846b00dc11a43c58cae15da1dbc2d320290e5e01d849886f3197439a417f83b205fa19fc1e113e90b761c3872c856b03b4050428d81a61992128c2e50519091e33a8f2e844b17ec1b5421b81da0292109c21b04a1077626c850e834f1c24711415382a61fcc70141958a7a1102092c6130c12183c5a040c38066030a023c0e7008d040e271843e81a3181406840c787da11c2062c65d0ba9030e069875d00e502d601a874e80cf14bc369405d80a6027a010c04d00f9007e105894b0411004e2c8871a8003031c05a806b00d2040c00f80c50002049401a8445088e374c6f48df5056a09ec68e8ddd01a6004c26a85c908e637e42c882751b9e0b8c5d48730802701a4000801f020603146fb8069024a11146f48067088e37d415a8d1d023a004c0ca8dcb037205d43ce4013824a01a42228de9076e2f1c03381a710b2030c05a820900d201ac0928dd3088a37a413a8dcf042e1d942238df504f6377416582b51a3a034c08e80211bde0fac2518085006a01740b682ff0cf617cc00981cf0e4607746e2412580d2019c66340b18d12193411b401380ba401c112842701621e542808381024a004a0e2c541079106de26d84f281a319e432140b1905a109c41a40138fb2109c3ef4001820603f4062801f00d6004c223817100023ab413d8edf05fe19ec7f680951e410006081801302e2007c07e811d00d2019c0008195016203420a9c1b90366349a068c01f088a040c08e8f1300420ad40db40b18a16054a000c01f0026040c0b880fd023a1d940008021056a02c43d2850b036d00063b28103002605c400f844500d63a8c789884b000215ea058c103023a02c43eb876503ca158c00f801302e203f402e8021056a06dc0e984a90a1602540688795103a1a9c2ab86250ab6157c3bf85df07820f0c1ca839701ba04220dbc01f020600d4062806b1d5e356c78e885500fe0fac17f867b0f0e09d474840d18a162102058c01f01a202c428584208163007c06888530026040c0b8844701fa031408e806b00d2019c3d6819503ca15ac3ad85df036e02c47568383105209ec76f82ff0cf63fb421683c0816311144328003018e02d426a807900d602c424383cb06f23a8c78283510fe106de06180b5036d034600f8013088a219408181710006) (ReplayFast.packedGroup 6 0x44433248c986f609541d088c883730e240dc4b8f83da252a15ac04f05692e360748551809e02821b6c36d0739118e30c84628a4f15a42a885269717196c79b4b878cb61caa0e2c41103891c861c387208a0f0e1c25780550a0d0dd61938375026e0d1a37fc32706ea1bfa5c2c1eb0da92e0e31281770d561df25c0c6350c7624f25bfc32706ea233a5bec38b047a0aa22f8c2bf058a18ec2f8849286e30e1c19384af06e22f441ee4b7b892e124c1f788428e7b00ac00d813e811b023403582ed0e790da62f685fb06d12de6504844919f105ce0b98e5696ef0c8436b4b758c5214ec517c601145d2dce3139091076922664d884948be7127c0ea85f28ef30bbc3bc48939126229c1ca889888db14942364535870e141a03bc44700ed08de10b803700ee08dc29a868288631274221843096e30bac12b446b908611ac29d843e96af19ec5ce4011888600423a5c789052905ae0f0816a8d270db47ae44c785de27fc25c8027019d12861f8874a80ef037c03b42fd81ca1284263869305f9068e0ac90b3034528265048cf5088e3c42504c443088a34024f3c3431f3201540a048e78b5a279a427c5af109d21a6473886892cb0c3c5ab48e78b5e25ca471ca4d118b0e54505487d9e5a28ea43cc5a1118921a6434887911ce04ac4714879824e04a44b2486990fa21a40968878927305843ff48ff8caa1f9247cc69f20e20eda438ca0919550b0e5b482c28adf15bc34b477790e224e409588f88b4316843bb88fe81e703cc1ad49878b5e16b44c346538ca6050a5b7c12d037d1fd626d812909e906d6043808b0fe9054e0a981b496db008c00a813e96d300540128b6896d719743294b69861e090a5b3c08d010e124a5b2c087011618d4161425b84b60afa5b0c5fb0bde145a5afc30f057d2d761c486c689df13bc21c4b5b858603ac0504b57871608f415e4b55a1020a325a9c0ef0edd2d463fd87c29413111c64c421d842e087419a48d98c6e0a64350876b078a0bbc46c8a08969f122434e41d183a226fa49ec1fd0aed23f613d827d032d06ae46c80690bc217940d580ce91b317842f281d90a35233649e812b11f901a62f085e500d201b428e4825904a233446c4b4d86fa21025a5c3ad02c92d262ff836706d607844c783cb02c92d1e32c8389074a1b1a1e6c01907992d1606e8b9c968703bc10545938b2600ba55dc0dd01c203946684a4b80be037416480f8929f253c5ce439789c21c7a0dcc5ff0c52292a049c549157500ee0dc803b01aa024c2d88396968326b41f7800896671c3429e8b2980ae0f6a150c2a101ae3da2086c10d022210fa154c37305510d062678340964f18041a2862f0bf92c861748294962712c41cd4ac18bba143a376c57301ee15da0dacd151ade06d46bd40b1807a0a8405882e28a6314c4376417399d205cc6f04953805204fa0aac10102a9043e087813e929f3fc417c4923802e248a493c0830102347a491c02b082d0cc6016802b06620fc248ec94f10e207cc49148af80923daa454c16902ce02dc00b807c90db22a40f981ef10d922a645481ed12390d561aa8ac1115e07b4493435586aa254c0f588d886ab07cc0f7887680c701840318354961f0e2418582bc960b1a441404b0187122bde1c1884095e7042c0b3419982ba0662359c0dd0d6601da123c2471eed2b8e4c2802f02620d1256bc5fb0bde146a564c63b088112be1c384ae958b16cc2454ab98b5e23a2283c3711f3112be1b882a889070e24189865d07bd06ae2588516803b075c0d5801d0d5d01161f480450a0d0b9604582e5019d0f461e883c70c7911a607684af0906028400d8468820714e408146a381a61a8a551c2490b2d2a5625d8758950f04b47c54a6d8a820f6a39cc7391f4d295e09684f894a717e42f5836a949714e431e4a438caa1cca51fc0a105890f4e16783d290cf0e1c43342e381ae0b8a0bfc10b02fd042603081088f0b02043c2472f87161cba517c38b0c7928b60b58a1586560d12504c0f72085280608e819493fb195c313863c8daf049c7d145c18b821b5a170c2e10d691196232843887530ea41d380ce82e3369c67481711bc10b5e6658e231c1a0b5c6e249f9810e023424a48c78ce20b7c24747f182be146a2c9c9690b251c760ae86f98df217ec38e46b18d6240e40ac43078c3a1fc2092c125118d0aee4b685d483130b0c1628307052902b615d80ad031127d625d8f2490933acc4248e7292c33ae4767829b1a9113562748960843f02dc26a40ad9fa202b414d821e93db05bc6bd8ad7198526fe07e815482df05bc66381751b9505be0b7817119a506c67308cf51daa36b40d88e2893670b9c14a49ad92fa00224d1c36b06ce07840b243bd9c2e0ef470149a1864e25824cacd031d963b840578eae8d371a6c666499187da26124c7c36b022e17f24c6c0b9016e0ed22c9c61d0b252616194832b005d25a619689688147014c051496d817202ec2e24969865e00ba380c7010011252e25f856c91a31874276832f0bf9233e30e8fa8919305741b240c399d2030c6a44825904a233c2aa88c8919b23442a288cc821f043c08885fc91db076c1da48c78c0e2c823efc6211f261f7a448c25306d520a61f6839c896f12dc414486786fa1bc2432c65f0ca521560a88de090a720fc1a143bf872a0efa428c25f06d5213e2d689909097))) (q (q (ReplayFast.packedGroup 6 0x14cc04181a6811b14240b687650a3212c43ab80810592212c1c582970396055434f86a71eb241c42ab812f011a04040418d0303223bfa080c459051102360aa869f200a072c08081a5011a129c791860d002a008c41787db028e04b46dd408d82aa1a7c2198f5903960b243c2808301ae340c6ad80470d1e11cc78983e908b902067658dd700d7073c0fc405f803e18ec31a857702da158c425850907120a5c035846905620ae404681cd00be020410c81d71d9607e46eb42199d22373c0fcc525094a093c0aa41d782da142410c83b70dc22d6481c8b4502aa069e66381911bc102067628e8b1bde086447c815480bf14240c381851dee0b340e68ce900be037477f80810a4a1294416408d9e1a3c2475e81cf0a4a12942ad87490a6640e4041815519e23d546f1406b803e18d431d857702da158c284806b1e1a073c0468de30a3205540e186a71e12155c097c525094a156a046c1871dcd01ae00f86350c7624f42bb86ed033605b44258509011a035c035871d025e069c6f082831dfe1f3c23c41a7859a1e142528efe825f18d400f806b0c7615dc0cd816d10960a5c0d38283030a3bdc79e812f19d23bb43e7866d1de1070611c823f005d069e28c812f83863bda035c0d7059a073400f86350c7624f42bb86ed02da158c284818703221464258806b0382069c09781c387ea0b7a097cdef19fa04bc75541c19bee340c0e18eae80d70bcc035825a834f020429284a5105a1e1402f8cc6811b0b340b685091ab635240c681870322345468e8cbf02aa03747ac87850d02129425682ff1aae35740468d3681c3038417c853103f1011600f86350df9007e00f870d07161b4c09f810b0c7618d436f8572803f0e2c0a183c5003e212c28483890c7618e4317863503ae15cc2bb812b019607640ed81c10d62020425a8de3034e0184080815508d20ac415c868f1eb23c2475e8e851e0a086402244b58c5e18e41c483c503ae18d431d85770256032c0ec838b1096007c0e08f5315ae146431f84b48d633d4c56b85190c7e388c25ac893060e3d720e0c14303821ca46b741c18c7618d42bb812b03b214640ed81c1028614243948da91ace12d40808a4903520e543584729824e04a44e344b59b76149425a8db4878b007c1c4863b0c6a0f142b98577025607640ed87e5114e049c36f8a7708422aa21ffc4e10e510f161c583890c7618d42bb812b03b6068e3f289d4803f0e2c00f88f282571bb41ff401f8c6a18bc31c863b07120e2c1e281d70ae61bb42bb801f03b2076c36f85090286241c0958d671b5235bc1ca81a2878b1ed448c87b307891b7e2708f450e510f1630c845308a21dac30683c48d0f0f0438787110de60bd436f41d78c7618e431786350dda15dc0eb801e86df0dbc4668129024e27ba1b7c8c310ea04b4447422984520dba04bc687012d26862d38a68931f27dc47b81ef13b115962b28abe921f246453b871b155122760f981eb121d04ae44e890b025621aa44ec12d024e22724a8c9d1100f24540968a72883713a4403841a924f29c45438910924b0a5415f48d7884a0afa33ac675157e25440f588d691c7101425f856d1f1a295a46ccb070e362562457c8e31539212e274863b083610e408986710a31201e30c81130a351fce0cd843e8fc3273453889110e362a6a2f3c5ef0bce17d42fd874a8ec313742aa850c8e63182c3028a2a8e4b04cc09c802e8dfb14f43b0460d81ee1f82277c1d5124910f6306843c80d301a446c446788ce13ba041c0831495127632f86fc837319740dc4011893a0042375c541109502b680180ac8db7060445742e586ee2d1a035c06b05c91b6629c86d8855f1864157407f80fe249a369c4e116651a3e0768b4e8cf70cbc4c746158c1218521d3c3a70fe5199e30089a089ab18a426a41258c0a04922a9cacf15b6153456a44ab86ba031c249443181d21a7217ec0551f21079e09f814300ae1e620aac1cb02a9039e0f380e71a91079e10b8013200e19ec16c803d00ee33a4150827d1d9d039e10b80130db61c942c884311dda039c2428ef681cf085c00986db0e4a16442188eed00a6201c7a186eb0aa61b4c16c84ab00ca0fac5ee866719d23b3c073869101ca0f4c17e87310d1e079c72b48078b22201a242c05307de121420b47319eb606146d38de1008203f428146678b221cc436d87250cce09f4674492585b64332112c5ed0449074e50481d31e1d22b65418eee8ceb19d40f681f3124919d633a88ac970f04ec38545238a463eaa5c1c15b03252de60a88b8295ff189c57f47e189661de23b0c7c10e1a13843a8c7e10e51080e21a84cf0cb607f410185c108a614142ea861b0ec1128e09484a28dfb14f437e46c78bfe2e1a21ac65b0a7e1d42124c57f0b29074e5bc8f1682af0e2432e86c6812b04b40dd400d81a600cc039867b1fda3fe403f805f03a612a404a850b1f8600340ab824908691ea62d387a8887b160c2da85968233046421e4b4b8c360d9c5a5836a8fc315cc3f0857697332dc41404b978366206a5cac20113d70c5c1f144a389b2128a4c8c73d0b0a3dfc00c813e917f0ea447f406d80da264214dc08f05362122445c019005205021ccc0b907311dde3bb88bf025204b444548bf917e049c4f54b9380a603fa262c4c508a12e4602f82cb1f85083e05980bd041d233e12988ce8ccb) (ReplayFast.packedGroup 6 0x7461e0849f01ca0b340ea90170b6200120e7ce4106a2372a0e6c7d10ed1072e32d8a2e800300043fb41c78a7a15ca0b5c383172901b643d813b0e420b742fd83e100b201b41bf832b0bde0e1c7cc816a83872b7c2d5898883770b9c2f3416b908209dc0cb851702d5069e2d68a58834b299c2d8897a834716bc4ba419d8b5a16bc4bb419b8252202a0c8c3ad11fd063e0448498831b18c431c83e28307002c162415982b237720bec0bd0769056676c8ed51dc23b6c76f8e1708ea11b20aac6090e61053629e842882673cac1e4412f860e164a08dc72507c1042626985d481cf094c14040db8716209a06ac2511fa20d9a008c0110d1a00fa061c7a3167102d62a4854515a502562ff8266811b3cb4799861080e70d845b84035806a036c0ba807280c33c047408ef91de2039c74f405d89260174247403d8c2e20c201bc32f0155002e030891700160184549884b00c200f456c884b00c200f408d8037025a04cc0f78095011a238c5754095846605342048b2a811b00dc01e811b025a04cc0f78061109618d41878b2b0812295c39f826d0b961d4c0df856d011e12ec05a403d807a066c08d8037025a13c409981ef00c218ec046873f04da172c3a981bf011e29744a5856d0e4e29ac25d890f0926125c157812e811b00dc08d8071825a206a01ec11b006e04b4278813303de01844258635012a1aec35b85611f021d0c3898f8b07820e3c54585291422030c487403780c229d44258061151604cc08d85090c6a0a5c04688a500e217741908323064a284430e812703de035419c803d006e1c4a01ec12703de035419c8811102a3e3c1e1838f059a05543a987550c9e19440dd81bf02ee067406b803d02b219ac084869f0a4e115c281415583de1c9c2288aa8806f1aac2b085b9006d035637b86f30b7203543938aa880e3049c40881ef066e1d1437b86f30d5615842dc870f037606fc1e1819d01ae0b3452e8b8f0f5605f42a3807108c10236030811b011a0c843e08a10811b18ec385811d09c20f6c0308817102604cc0f7811b0f820cdc50886f70b9e16342b08aa905e606fc30c808f011904ce030838914a1046e1c5806113a5037e31d8b7a80c3002c0308097951e169c548408585c640fc833406190960184042809701be108408d890a81bf025c0308085071210845224097871204cc0aa403783da05f40bb81bb037e15b406f803702b211f404b4155949a169c527414789c21c2c1cb872507da0f6a099c84b001601840428635026624340a3889d10d605543ba86f3066e0c843e0890082ab188c3038912828f1a1c1c781551f46180c302814682ab1764190862312021df430e85b90e4e051e22889188267212c0308085023707bc08d83c30aea1c3c2ec87ae823707bc34382cd05e618d414b86250cf21dd43be82330c9e16e40dd81bf0f5615b40e6808f007a035c25d849f08fa11843fc80b58be21752046c133071618e4317833105fa1c943c482be80c30214005884b07160e2431d86390c5e18d408d808d139627044e480b5138e138438583db03de01843b487c1136901863ea87d3071e01844da8395034502d60f7881b0dc61c9c39f89d50bbe186405a40618272138430e839700c20fb42fc82290e4902361c5888307160e24005884b0c6a272c4e089c9113a0234388875507821c9c1c781a2811b0e2c1c489c105ea3cb4046412f87de1e0a08dc38b11e504060ed87e481c316a44f240d58e1e1f447c740d38fa21b52061c61d08a1021608e863b0e160212046c38b1096002c4e589b51392220c30e838b139e0e2c47981ef0c6a1ce40468978816b1b242284085871602143f0408d8a920e3c22889d4810b0e2c04289c71096272426d89c309e616943be8fa7139d02161c588070b4e1f82041c6190989020617083b480ff168443c893f024e27c2035ca9b0b4e2a92030c8d1079604fc4b483ed072d017e2d389d0803f0da417582248017002c00f4045936a24040968a04803f18d431d85728017212c00f8b811f96002c70f801f06f6212c00f8b811f96002c02282b71a4e0acc703803d02da158c1c48635052e198c711805f1c06071c0fa80d502a6060c0c7826105ad017e005801f10962e047e580450556384471182d3056e01fc693816d0a1206340c381911c6635bc6e285190d2a332c0e880610386034c81c805f1c610116425801f17023f2c005804506f6387a022c01f10962e047e5800b1c2e05b42b18509071218d43318e23059a387c02283bd031a061c0c88e330a321a546b78dc51996070c4df806101ba38c481c808500bf129482f40458a120a5c166816d008a380c0c68187032235bc6e28ccb016a3f840e84045838e0382005c01f0c7618d42bb800b008a061c7678635003e18ec2bb8045030e06140ae8283033605b415b82970f9e030a022c00b003e18d431d893d0dda01140b685630a120e2c28c81c300be0c1428c84b10eca033c00a8023028e23f202fcee11db601ac6ee400b803e18d431d893d0eca15dc376819b008a05b42b18509071218e4317805f01062b5c28c8f53010212c40e18f1d1bde1d5c0e781551d8a1a943538fd70aae198c1a68307011a0ed417582ef1d56002c0538f1f042616d42af408d93fe1a82041c15d073e046c35083b081031d940b685090a3212c43ab8081011a37dc0e784a5025e)) (q (ReplayFast.packedGroup 6 0x16a435f88b703362b921a7c067070a169c2e0433380ce1d9c199860100ce0a5c1c5823d061e0b1434882f10bae08de5c583e7041a169c21682368667019c1c285a7117a0ccc57d41dd8b0619842138599069e0772199c33311522152199c85502d22bcc0ec817482df2764561858302dd0cae2c185b7154509162d38ab2846b169c58b4211857a0b141ac8b0482df1dd437987730f72144a033c06702de073e2d381b58b5625ea0b7c067023f25fc2d78a9880cf019c1c2811f02a308342168e56823f019c187821302a2283c0b7811f0b5206d42d38894836b196c2c986d7141a280c50385db099e1d3430a411f8cb626ec4de89b90b0216b430a811f136d05be2d3890282a3084c0338385061e164c0a8816702de08cc2d385cd139905be0b782f302f7169c450416f8c3e16a4187877d0d561dec2ae89cf0b0605bc122828100de103444181eb170a0d440bd416f8cb616642cb84270b6642fc4ef41678b4e24420a8c65b0c3e1dec2ae87750de6274434087630ca6195c19584270b5a22e4124811f899e1d32033c30f052e0ccc11e896507160d641628691077e083408f842d1c76392c7208cd3059608d40338210823f0c3c1c5896506b208f447d8167077e0b14348820d052e10b471d8e4b1c82334c6e582cb06a2047c36a866c823f0efc106823d071623ec0b385930c3e1dd44b2830f06660d6408f82c50d22073c0da828102a2023c327816f085a06fa0a8c38b058a1a4417888fb02ce0a5c29486550d7e162c19d8349023a054443b879b0f3e0e520a8c5290b8e1a1c0a88b791bf216d41aa46879282251c43686688a530e2c04a86be839f08343438529039e1b52343c5a715850efe11e830f07160b142ff865b0a7a1b1c4fe83b100120efc4cd411f858a1a4414b811f041a19d471d8e4b1c82334c165823501ba1ba208fc5ff0a7a1b1c4fe84c90762047a11bce3b1cd6395c134827f1c82334c11b8449088e39844148e668d03255c46d883b13a1195e4ad812711bd194e4a28127119515e632b85788213196c084460f8c1e1d82269c62f0ca50ea626983a888cf14ec233467f89ca1baa33dc62f0311019603287cc85430b2c150466f81ba2e42179c60b16ed0a6e179829a8ca718d4329466d81ba253a0d5c0f7035519964b985a7111910b633a85a703e707cc33f842d0ac907ce490886f03e62532195c12712290c36579816706561c120f0c6570532198c0f08ad68137026c18645fb8036027402b8676866f24cc50e81eb113d0936185833706fa04f411e824d213a19b219dc5fb06761992336c72f047a0a04348807d10c602e42f3466b8812101c459417d8bf6139c27282ab068d02fe05f817c8ccb1bac1948457038a0ae2328c1511582206231fcafd02a22302164c38105720b2401481f88c2f04ec386408d8b6a0232306c6230aea1dd4179864f0eb60b12301c241026e1c822fcc38906160eda2e7c2cb0d65030e33780c28b9b173c2e6877f0c4617c630586071469173e1fd8a0a8b972a142a28a7c8b87006411c8a3e8b83050c4b98da68b27181c2c945bb83c214622d0c5a112de169c4b845a18b5616bc51b42f986520be22c9c6090c16289a2c6c0e90581158e08e81be8ac33cb43bf85df0efa16e430586f503de0e441c985750a4f15b426084bd202d0efe5178965105600221cac395011a0efc3b644ad8a4e0af21dfc5bb1e5a1dfc2ef808d095a19a41df81c9165d157e4b785ab146d156e276853087570eac2e18a428aaf098417581948a8f0e3436344d389c224e214ec4d3099a0a72299c173104a356c6818df70d4638ca298c61d0fe114a648e81eb03de2352293c709058105d66748da702ea395a285c4d10996033a114c2291595140e4d785b115e913ce4c985b115c1136e2d488b6898f0c9c4f384c59efe23420e8c6230efe177c3be85b903e63eac2b681d10ae912d638d8920894f14dc31e44a192ce1c6c4c940c381862c9224cc46d005d115e09e845688f3150423c844107b6103c17544798a82139413082eb082210a223ac48f1726124a236cb29088111a630285491ef91186369841707fd11762d3893a88671ea4219445996e626b2142c49f0509115e09a802e862f081c1bb8317012110ce41a8982881719ec4d1437584820dd21f4c6110f260efa1e2c20713d50ef613081d6876f0e0c19843a989c214f43a8870c873f0e1c5a641f5840a07d21cbc5530a921554568433786fa036a198c65f108d0c7618e8f84864b135c500432387062d720f3c2610881043608681e6860f02e47a442098176032c10443058f860b4a17fc5450ce50bf63d086d885f3222c1a442e1855e0b82099c0eb014900060008132831f00040c7412f800204ba08dc0010235051e000814685eb000417e41c180020702175c0010e49080e000820283c700040f142e380021992170c001117d0b7e00084c685bb000425042d780021de2169c00107510b260008ae2857f00042e042b980022612159c00112d10aae000883e851300043ab426780021aba067c001019d00be000802e84c30004795425b84e21752127c12d02522212115c40b125108a62d889888433081421a41c3852a2c8417384548347068c0e1421394b2169c52d41a7834e29520fcc00110a507d61c1809083af103c53640118a160042085c10b02c9053e0a781d50455) (ReplayFast.packedGroup 6 0x3cc43ba82fb04da0014070810102ee020c2d485a70d7e2ba457a889f0c2216745cb852a8107196c041417780ca019c00280e10c2e175a033c60b0c421dd437980670bae16a42d386bf150e2792034c00b0116196c034408b8116021c0bd40678c1618843ba80e1000a0ffc033846f02ed020e04180bd00d3186416a82990c4e01a433181e10d2616ea0bdc2c30581048607080650082048430585a913ae246c3678aac82430384002870d023a019430b812082ef002c32d86c70752198c00440e1800a1b74796877f0bbe169c2d486e50d7e07bc44f86d515ea0e3c47f40678de61c8c08e8f8b0d7900160e780e1000a0194020c38100ce17d4397400582ee0384020817b08e606a430586210efa16e43b987410ef615742d385ab0ece1d7c4cc89a50f8e1f140f787ab0daa15d42b6854b0a9e0e44072800503ba26a20d4c60b0c421df42dc87731e62169c53e8911151e1e9c54e87ab069e14ec2e5417b8b4e0d520bcc5ef164206ec22a417781c2019408281ce82df06a40de41378fe610aa070c16f0c160104310877f0bbe1dcc7988065026e05dc2d387dd01c2080c32d84cf02f105de30586210efe177c3b98f310b4e05dc32d84cf103e0fa410188d882f30fa44fd41778bae1c6c35f416f826e0194020860b0c421dd437985a702de27347c58325060505be2d485a70c1618843b98f310b36184454e8a671006080a09bc041026e169c2d5875f03461f1c4d287c50ac104de02085a70426273430586210ee61bec3ba864f0642018c2d38a8f052e059c06dc6c30ac1019e300838b01b608f4187872f171604dc162806701410106020864d0db90486305817680830914020860b0c3e1dcc3a0877b0aba169c5558ab103ba2b0a020c04108660194082c13b0702036a020c06502f205b4206860b0dba187c3ba86f31f1615042d385651566248455581211042182c30f87750de60fec7c580410ef615742ac8773158605bc2c184270a2610042cc84df089604143c384c116ad05e620685a7096a2ac20bbc6210eea1bcc2d38f8b13b1053e2d384da820318a429b81ca80cf02e418a85e7057901960328101146e16840328101142e225c312877f0bbe1df42dc87ed0fde019c14b800b120a07ac5c283c30992053c3008a3d0c0e05dc5198b8b0f5905de16681eb0f5607440ea8526829f0404032889700ce002c4e88127029e19e2080c0650b4205dc033810100ca0efc108857b0b4e22544818a3b118a2e12080c1010c4a01942bd82970efa1dfc2dc85df0b4e10b43f487eb112a28c44818569170a15b40ea8285078505de033800b00ca18943ba86f3070a08cc2d3890313761edc44a410180ca1682046cf7f0d150196032806702ee02340bc860b0c3e1dfc2ef87731e621cb432d853f099e0fa455382990af20404331417980ca0234305861f0efe177c03386750cd20f041c788ff154d05de30580650c3e1dfc2ef87731e62019c005808d02f2180411e817b03d2196c10881771716133c1f4851e82ef182c30f877f0bbe1b1411b85ad1606236c0f58176846f22e419b8af8842308f400582f912ca2c8435041e9847a002c305861f0efe177c33a866907820e3c47f8b0d12be2384094860c82f705e411e808d00ce002c18787fd0c1601941df867502f607a40cd833b06920474334860d12bd07a6033860b00ca02340bc83bf0cea05ec30f877f0bbe227c3c6417b89c22594300861f0efe177c31386190f120f041c78b2108c505e6033800b0c16019430f87750de627441fd814f84660e12046ca4f00cb073c108823d0b4e0194033800b046e053c046817703d605ea0bbcf2d0efe177c305860d113e04a446e408d92aa02344ac414f80ce002c108823d061e0b144b286010b4e08dc27886270caa0be41aa83e716421752032c2370c16019c28485a71156208430f87750ef61dcc3be826d0aba3cc43558ac30b060cac490812909f213d42ee8395158e190c2da843d029e1e042ca8351095205dc0bc81e9088a01921cac2370c16169c30f877504da0e5449088ab025213e43fa8ab715561014557865516e90e56305861f0eea1bcc455873713b10e161c2819a846f08dc2d38a70869f189c32a8a2e846f08dc0e78067069e169c305861f0efe177c3be85b9047a0e2c14b8601061e066c1df82c504fe08340f981f1042619a41e186d5059a0e3c1c9835507ce23fc55d885d10b62ce480b84bd0ad90d562d48a66869f169c1df860b0c3e2484411877d0b721dd4327823d07162af40f98aab12962abc187819b058a0cec0478563069108de10887670422019c21985a704260c6c305861f0ee61bec3ba86f306423e2c031811d0e1a16ac3ae87c70ac22692108c0670c16187c3ba86f3070a169c4e6800b07f608cc0cdc30f0421019e03382370336288c44b8a2909462412199cb3b084e2b7a0cdc23714fe019c11b83330b26187c3ba826d033622c427f88da8337019c11b83330b26187c3ba826d03362452199c5930c3e1dcc3a086fb0ef6157458188c115fa2b34584863f084e092432885110b6619041c78505161908de2c9861f0eea08dc033826d0666169c44a8a250336240a199c5a71441077626c860b03b908de11b83331e5a1dd413685a70b561d7443f819b133108de1a7860106663cb414b838b047a0c3c162869105e208dc3ba826d0b4e)))) (q (q (q (ReplayFast.packedGroup 6 0xae6233858509a90916088853083bb18ec31781dd0b0a00bc2fe84fb13f100060be8001164e3dfc12241dd881e0b440ee89b10d590a8e006837300090a6629c841a850b133c546406b801a0014035412182422902141ce611cd61124669417f82fe32fa126c5c50ba9091e4a1842712a9091630082dd068d08ae495822b125908f60e680568293420c079807d047a124c05b80bb081e13ec0a4846a847b420c079849683a333340e88e4e846f13cc2d685af131508a64c38228843f2d6c15e42118b5a25da101c00d000907a631484a683c33c2c67884471e0d07462228e5081e303c416241a9a0322cb20b3c26d035213d441b400d86fa219c00683871eb609dc1a540e5880e10244c5400d801a0df40b3400d83a20df4006838703c212bc0f483310c022e2c30e832704060394428420387fe0fc423041e9801a078430e81d10cbe07a41e7837083d307840e8865f06fa00341c386010e56066430e8327095e0e1c072825906d507861c3837d03a20c64198865f07c607fc300811f070e07441be865f07c6081c0ff8237001a0b841ee86b5077107461be819f03a101d6316862900122d0403a4167870e17d41a2834300aa18ac11e8167063202b41cf41d1801a074419385070a6a12bc0f4837d070e197443380951e9e080a0e8c1e906fa0e1c30082110cba0c640f083e307ba076c338824705be175426581d1070e19741be831907c607a45b5821103c219c41238f71046e003417083dd03ca107410f8603059210dc122424789a203a4248424584260e3c54085d5097600f4122878b0766169c2d585b5135109163d8861f0ece1dec3be85590b72112c2b68409166d08de1c387fd0f8508461be800d070e0844433421f83d215045b541e9863207a2108c21116c20d12108c2830a3107a600681e9042212bc12f8b7e84230e1c32e837d07c607a410083dd03b600345a882e10772040417786970ba907a61c3865d06fa0f741f181db041602cc006860103d212bc29a8507064e18741018f4f02be0d842708b4905ea0fe448f42038c3a21420f4c00d070e19741be83dd07c6076c06483b903d201a430c87bb0a862daa0f4c283142a058a0bfc17f1ab107865b584870d9617520bbc02b0831048e66f8edf088e3b62036c291046100361be800d00da0e1c091817701de219a0bfc4471aa9048e00681230a7a07840bf886083c3048c0068387073e0c6412081e102de027c05686c682ff17d44324123801a0e1c0918861069617d40bf84fd16d505fe0918861001a084c2fa83870cba0254036860103d215aa091c387001a219c036839f02fe197417880951ebe1a5c109806d03b6082c05983870476090409183ed031505fe006886700da0e1c32e82f1012a3d7c34b839b02fd07ae02c841683d319742e9821f023e0f8a0f0c00d00da0932091c2b9024507762a0849483173bc43a38ce8801b0e1c0c5800d10ce0df47ad834a801b0e1c006818b05f212bc32e837d063205ea0e7ccd71d1e111c743405780ae10620c5c00d070e062c1398b530de1062e1be818a8397081c15f418b801a0bc418c88670cba0e1c30083dd03b6047c120825f001a072c178875916d61dc40c581710426074c0ea8413091a33a46f08ef103ba35220c5c141005610640bfc1d30425047e2b886a8801b0dfc1c3800d04ee0d2c0c586f0801b0dfc32e838710ce0c640fd81cf001a12bc430832902f5003611e81a310ce05fc19e86030cba0e1c0b5823d013e2bdc7ba825f05e207ec18c837f02da0eec30081e1023e1dc417781d503a603fc32483b9069a26546748de11de200346a4411f86320eec08f41e186fe05b41dd81e0839f3e640e741e18b92047a0eec00d1dfd075666d8ea7088e3ab20e8c7fb06260a2416b82c1095a0f9c24541cf945a065a03ac49700e90736015801b0281032605c80c9041500464b08de11dfe35247788ef900223bb20e5c387061a0c9c07241ad8546074a05ac3970aa602d456e41a984da169c27a883282f72e641ee41778ede01f409e834a82df197c1e24167a05627ac04f4105915a04145988ce68247115c1a241218b4e28e206dc0db1dd9047e7808ce91d9e3a7c6a482d901ba06b4145410594f6110c6704101819a425207cca791df503961a1834500aa3d3206dcce9088a3bc2033ca610a8a2992032ca9d14b229f42808a9680c718243ca4005800a283c00285a7141500fe15283c2800b00fc002811e808316bc4bf403f80ca018c0208063052e00140328067020a2454548860b0c421dfc2ef877d0b721dd4136864f03de1b0c44f83c30ed20e3c1c9839114e62024553856d0ce603942f9849f0d0a03e480e803f11fe29fa01fc1ef0ada091c405881d007e048c0b74067800a293a031c005149e018c4e883210c16201c7d140638c1618843ba89d106423e8c08e86b9122a018c0ca84d700cd018e4e883210c1618843b986fb00c61dd432782970426036c548406989d2186428d40679806161c54c40058202019c00280690c9a169c2d5875f134a07bc33489af0c321954090406980ce182c08086210efe177c002806502ce0104034843503ca0f042d388ae82cf001408081670b4e22bc3b4891103de2a3a0b3c6190caa169c0b38a8f024307bc0e641018b4e2932070c541170d020e2708a6c80cf1cb4033860b024218843bf85df0ee6) (ReplayFast.packedGroup 6 0x2e341408361032d039607f8109070616b43cb861f0eea193c13680e509860de404781e512122dbc52f40e58b5e16b4114823711ca039452b40b38712130c0b580b2821300c400080ff070604244fb89fb13ca276c7c984bf0b621df44b385b903ee0de2084c00102a503fe094810906ee00c4000814101fd04a60848377025200042e04129800200c43ef87750c9e16b44f1888713ba23d407d812903da1d6c2614109821200040a589730ec61084510414b8b5a070a084c001021105062618191161d042620a80310c421dd43be864f0b72054c4fb888913ca23dc4b981ed028215b2018c03102120694018819d02130c641bb865f161e0e245ae816f0b8626ca07fc869084208da07dc5af0b5a258a05fc30b0712130c059c5c3008e05ea018c31901661cb43fd8b0f0712130c2fc819b006202fc07f85c9085d02fe3fd865f03c6122a018c0bf0b920ba42d987d90bf21a441c482970632000432f861f02120e3c24181ff171a081c21882f104ce12dc05086c70ae612e400b803108f6027c07d8159059a1acc67e8cf5198634046658d030a4a08ac12783d682131dd437980010766052c0d685a70a3e1b1c03f8f8b142502fe2fc869107121fec18c80010916042426682b50d1e028400d8f5d06b2197c1dd82f10d8e02fc1ef82e70d820a7410981b113da19ac0be8888817f15c465a8ba7186a02fc64c40c582120314266830483d327a47c58a2083c7042426682d308b505e6116817883bb17fc3eb41d78cba0c720e6c63b09a5072e27281d681532dcc0658627150202a41319011033d056628c815881671cb41c480b3161e0d6418c84c3008e06e42098281070600040a18213039605f44b989e913ca10145cf41cb8e5a2c3c1ac83190986011c1408383000216b40a981c391361e3c52f410d8a72043439141ad8002239a0a5c8dd12b227ec41d8a3a814b052c05241a3888a323a0a7c1a30bae1e3c0a741a391b61e3c58140ad82fa06e448888a1151e02b4542419186f2055c7af80e9051105f6488871b14e1059e4f0809381261d3c23441538b5a27120a5cf930eea1bcc11b85b1126227945438a1a814b264c4b388eb150e25ba027c04f0149046e270811a82931f0409a414188fa06fa09ec073032d04ce270870b08da04ca09dc0c91ebe1a5c12641358e1a1b4c27081338a6204fa05aceff1de23be46748447016904c61c482c508620f8a097c30b000d049620089f481ff07fc0e540f393a224cc50e883b11710386259871481ab28644f082f3116903065aa828a817f16443bb40b181623b3a009c2170542004a052c21f0aa202e414a406b814a25b403540b38cbe07a2056c5490a4502ae1f8808c813f17240e94099835a084a046c22307c902263138789038501ae099821b0ba9014e0298188800301ac5be80008103097404c807c80db02cc03e406784ba0d9201ec4ed01190006000803c80cb195434c8278804b019c5314001800200345be80048003080c19382a3001a1cb4000806500da009401380bd0182161422c83ca80db03842a0861d064e1804036813d026a020407989b1011200b420780ab092a0aa41fe85d304be02b41b34089805e0aac12980d4810301b409a813d0112150430e8327001a0204016840f0156125c154809f04be02664c6836681031874193800d005e07e4129863506ce02041b5406d8cfe01b2044c5410c3a0c9c30086270756195415781910532131404a85bf019e078c28584930d5a420c04c840f005e0aac073406580021cb410182a300ca02fc4228088817f1804316863b098d022630e83270c0202fc7cc870700da0224317824107fa0fc444c40bf839a222c11e82b9048a19dc02781408113187419386011f3201b431783fd08e901b63008f990e0e18bc26282aa80cb000410182a3001a0dd437f8b7f04a601944c6809f04b21c1c15481310c5e02fa032c60104060c9c396800116fe094c15c83750c3a0a8c31382af032216fc07f8065004e0b0c2c2863b0cce3e6426b811d02ce1dd47d387c880cb095428586ad04be0aa2000c72d00ca1504325872d04060a8c032834d001a0004106812500da022400a8023010e02cc05e843b00fa0594299406d8a820c9c097813d026a052409d8253134617ac11d830900d904ee09e83bd08ad04be0be82be824b0c9c30086270c361954097809504a602ac12f87068157180409e813503b9000610182a300ca1cb400081250c3e1dcc79880ab087605843e48a9910be030c32140ab82761c1c11d8f990c6a19fc1ba8327001a0984155815b0156054c268814a82a7096c4b6814b884609dc0c940018276080c151870704763e64317854106ea0c9c006861b00020224043820f02a61d7206ac5d3050101960d18767046a1dd43bd877304da15743a082d501aa04940328a9881ab068c16a8203064e0a8c30086270c3603541b6814b0b5626644d48063084e167c760414b864e186c59d8b190c0e202c19984d90a1e04740a588510e0d0b562d385af09fe267211ac61f1f4e182411a8b1e82c3169c020408182c2020212cc23b001a180437f8b7f02ba095412c825d11da02b40c984c5017d04be30d862716963dfc20540bf8c3a0c9c006860106ea1bfc0ae80bf025e0b8c01783f90a410b464278502859318d47ec42c3804e10644fc41df83be10fa15fcac91f31)) (q (ReplayFast.packedGroup 6 0x19e139806681e31a44078807c82d700040a184fd026504ae214804d03cd03d62148049022103a603c81d28047008c49140d9937604b4481401d803a0e2410680d9032a13942738389041a18d431d812b017a070206cc0d9003a1b441c48209041a18d4317863b145e015409f811102d6248a06cc38901b2083200ec3890732082400e810301ea03a431a862f07120e6431d8a2f0222006414a8b5e81eb03a41c48399041a193418783cd124903a61c4820d031e03a407a418f8c6a18bc1c48209041a18ec51781591086063c34781c6831f0e241a0820c81eb154434e814c803b063c00e80f511ad00a60a88f410505008e014802308f2005a023c08708f2011a09cc1391039068e0d188a08223044421441298a761192040c37b0251012e0258080835f196c14241ad8966071a0d4c37716b9069638d8a6e814b11cc05241a38b4e228a075c0eb057506760e5849882cb056c6d3403d82c6045401e40ff875619542ea80ff0e65045e0ed8b428217042c0b2811707c105a6000801102d104460a1813f02220f6a0cdc001027d00ee33e8fb10075065e80083dc815317d42f48627025e001c5b983b1015209ec85d417986ee1cd20bbc5b31529029e25280a682b725cc020836e82a700644a941519cce334c2238e6a82973bf467684471de904f601782b31121043613686f3005901b600a806c81fb1a5c2b7885901b503ee07e81ae80b303a4384405380b2014a07bc5c70c79030e07b80c3163903e61ae8b131052123a07bc0c303510386240863c81bb3984733844519a5005e00b8176817302e414340d782e207640b280170056045c0a58418816b350c65d84471a8d02be0088150813f0d34348827d04ee35247678e8100ef0b2c156406b81f233aa028cf6f004b18cc3f1401186a602bc012801106ee197c1d183a106320f8c31d8f8302f1004605783a30742009410383cf019e0044348803380fa01340ad809880230094057820706ee0f3c00883c7050200cc11f90010c9a0282019c3cf06ee0a041d183a1040e033c266822100a200cc29e853f0eb2104c16f809f12c225d2008c0fb004a02bc1d183a1040e033c1bb865f079e133419f836306be094403b86370a7a14fc1b6841300d6004203bc0af074600941038076815f0ddc38c802503fe0c5c1bb80af00fa005c0b2826b06c902be01281ff0632197c1bb8b5d062e041c03b8365050205940148017048501de12a8033819e03842668758804b0ddc019807707420e8c5a18e570d220c6437883790c760a4409e896102a609dc012407786ee1a446a483191d9e035c0cb403386ee0eec1a68ce90cba0c6476780dd032e0e3c1d083a30066395c39a86f10c760a4409e8eb900d602bc4b08e9f02a6097c012403399d23d7c105839b04ce03dc7788d491df202d4019810d00ee050c3418da720620dbc03f83d30765065e76783bb069a3b9c04882cd01923d7c1808eff0dce1c0c27785c51e01064e5c1802e83230e241e7817d8b1a12b206ac1bb0581007e00f80d482f3033c266827880a301444c0416f92b227ec0968b0682d7133c06f416792ba04b458541198a7604620adc50b0a5e12420acc73d0cfd054e4d3888103da23ba09ac001026904262048108829f16cc2ca414b8342105c1f04109884e184c7bb873b0aba0424229414186ba12ac24a413d8a1604f44b68758827b142c067852f00b904e60d9903c826301541214129865a233a084c5b3049103fe1d6850a80b701ec02d40fb84be427458740f382b600dc211819280b7027409c841100b503561da8368818303046a4409383463262020c0050002169c0498099008203542a085ff1ec62a9a06ac6250eea27443798a0f12a23e2a049c5a70002034c4e8891502c23e4c3b98f310eea1bcc32e8313141e2a1c53981b91522024c54440d38c9a026604c80bf814a299a056c65503de034a052c0990b522a62027c04f031102662d689a0805b04b419c858909ed00960128099004a00b405680a5034902b61c480ac81330b94396402d804a0294396830b0712000432c8b0f0986011c0bc86cd029e0e9c14a802d079a170c11780bb01da077404c4031806227da056c65902d60e0c05f40a58e5a0c2c01282e500022c3c2618359008e0a041c186250eea1bcc2d680d48063234c4a6883b146100960128a9d014a009401880ad15de1cb40dc8ae901cb15243c880d109762b12059c2a7037d02b60728031015a0e0c05940ad9f261dcc7988b0f014a06e426183190cba00c4012800103220ddc0798093015a27ca079c8d3129a27dc1798a3081cb00c401280a51f2616c43be89a50b7226242b3854905fa267a06ac5a701e502ce2618047161e0c641bc815703220a045c6822702790096059802501aa16b4072838300622bc41858389014a197426181b9107204c457681e5171a1c5c3cb82ff15cd0396018893506160e2445d82f3143e130c15e8377032103561688025863219747c987731e62029401885af0b5a08441c484c3037203541c18323107204c41c78b8d0e2e00943b640d589862c3c18c865d000200c40c8837714ca024c06a892e81670294000803111ce00047c987730b5a03ec798865d0632278c0dc8166814b03fc1c18319014a042439640a581fe0e0c18c80e50cba000405982d11f261dd437980a48213130c5808379008e) (ReplayFast.packedGroup 6 0x14401c4007804200ac1c480430082003c1858383002a236430280550cba0de40ab81e503f60e3c32383b30a9216cc01c8007007a046202ac0411462253424d8a6e802b0e0c00783890cba055c04a81010029014601086290a761bba015c65f0712010c020800f001a014451d83210c163e8c08e816f00560262028c65f0712010c020800d01323ce40288f930ec61dd4379811d032a0112028c0411415010e0068041139900e654485a7150900ae79c8194800b0d340024021804209fc638402585960212010c6370bc218c42ff85e500a22d8c1098cb10042145c049841308fe122423984cf087232646518b8909520fac2e48453018616bc14686850bc6169c22f402180a22c4c021805116c600942e48c71196a323c01c8cb109623d741fa80a70056178431884530bfe18042f2851b04d230d4010905d028a32045d3864100fd00860b6818700420724600402580862d8c02886370bfe104c24483ed018e11cc42280570b1e306c5c48ba7010a009416381ab1801010e0218c6080a32d8c6558213008618c42ea80550bc217942248051191d015602186310baa1dc45b18871042501463658516809f03645104047859e0212021c27b18e100ce00086250eea1bcc136804f00a200cc021802d13a1010e2d3804e8067014402780470c4a1dd41368043000219542d389d112b61e3c4398213036e042401983d512890146027845d001e034c5228a6f008602b2027c001009e24dc02889e8809f244406980430e36013a029c9cb034a2532028c00f01a6010c0d2871b015a2912027c00f0002272c47b80ad13b1011649380448097010453e40438c36010c023c00f0009010e3228043008e2a82021c043009618640278b2309b214b42d2816709e9013e021804b0c32169c58d84d90a5a169427a812d122d012e30d8120808f15fc2c18b3c808700044e9400f808e003c02583530002010c02089cd012e2a145058911152e3e9c3b1871b0eea1df453882fb0b7202642a081390e1629f2007c001001e0ddc02089cd008217c430f8775009b1bcc4508a0b10762442007c001001e068a025c319076e17e410281f50c7603143248064808f0d4c02080010be2047430f87750de61a244e640438086026432c853b1ec620142f285e1025210fc22882d3084a0c42021c72d0cb2011c02185b308b6114c0eb85ed02520c12023c00106a6040c18d85a10eba126c3b3404386a60104089806914b2010c2d58a98808726ac4cc8063135100f607085d480430084337403b8822098201ac0bb1f6601d2019c5a71291009e424829b053e39e2012c03b0069008640085a71019006e00089ca802f107c1f9400f802e05b4007801b00420094013803300420c6432e85bd06a604ea019c19f02da004406b80bd021605c2013c02502da003c00d8021002e05b40a480d7029900960b6800f003600846d3816d0cc9005e0b6800f0036008400b85ff02b62e6a00bc21316a205b4007801b004200940ff8171033e05a40b1870d1efe13b408a80170bfa145406d402596a205b4007801b0042067c18c865d1ebe03240b881d902d200f4071813b0b8a075a010c19f0042084c01283c7063219740a9814302f626cc04a8027026100960cf83190cba21040ab863902a61cf4098828104ae033417680c91eba0b2485f879d01f900860cf8319004a00844208107039a2db40998010804b17fc0a14021874a0f1c0ed819f06320f4432e811f028617544b680508037003c18c865d02da1cd4048817502a604c4140807302e5003e18c816d008600cc00d818d0de2009404880990c5e003c4c8835b0092043c7da864903ad003e3488021001e013424980df07de2c42010c69100da125c79f80190256059200dc03304d63a7c0b6869104ee0c64077802100fa006c7ae80991ee2125c2e48d491d023bc476780131e0100ce0b6869100da0c6406680bb019600ca021c26b013e3a7a013c31302fa0de200aca81025d002e0058001011500263e08009002a187427085ff004e011c1e5808d01560fe41ff804b0002264413b820d052e097c1388e9f085a07447278ccd1aea391402185ce809709d400440478c3a09d4313804b033d009e3e0800d0292009c315837702f206a408b819e804f1f0400480150c3a13842ff83cb01562644004800b09c20f241d7863302f20ddc1858059032d00263e0800b002a009c30e84e10bfe0c3c15e82c50d220024023865501110026316819f07920ddc24280090e0202a2023c61d09c217fc1e587890b0a006c1f8867f0792028431980ed01d5009e01384e10ffd009e0b58799004e02642a085fa804f057c0cd4015804e0054196800b00a601540ae808306f60664023804f00ce09bc06a405580a60c9c197832d027e015404c40538e2e009e013832d065e014c043802f07da138448f4053864e0524196800b03120c9c19780530bea187427085ff0116070418783ed058214743a5835704ee02e40c581a680a7002c2708541033a06245b487fc804f0cb40058052802b0cb4013801500ab002c270809d038a01540c4401580360054005805302361c5c23b804e804f17d400585ff004e1cac0a387c10419051e2fa800b004e02541bb87c10192179c0c88b5c804f0cbc19380270e1a1f0409f40278016009c15987fd07b2083a013c65d0c660cb401381470419))) (q (q (ReplayFast.packedGroup 6 0xc008869b210609ac13e80188023001471a80a5000617242e980a31cb639140238d288013003c00b800903e608340088e56803334a472280251d3d00460248099000205642a08011118e00440078009041a005c0f9821304fe0372008c00f0012083400b81f30132084c008847f0ce209fc0a84011809202640078009041a005c0f982130a82000c000827f03e20e34015805d017600a2004c0990092000c0078001001206bc00887010a8d0046024809900020564007865b001206bc0d6800312fa151a004c0490132001c00884cf04261504001800906820d7400f40098012012404c8411099e196c001800f0002420c03e8035071a00c2004c0490132001c008800102b20e740268212800b00140038001009205240018293073a09dc13a82130316036c26781ea800b001c119827504be084c00b89110c4a1dd43bf85df00123a7c37980170092012c19a821d024e176c2ee831f0bb200640028b3511a61f040198b148033000c00b89a910fe00cc3f38998800b049c31287750de608743bf85df0efa16e4327800f000a012400b8019158622ac3e08033148d006637a87a503de1eac15282f70ada127c1fb81bc80131bcc327800f002e000c000833911ee27644b3898f003600fc2d140038082012400380090006006401082130a8200f413b80f9009b133c0c5403d84ea000a010c017001e07cc10682751cad006602480030472005c4018478800701242a0803d16ce001c0048473002e000c0478141004200641bd84791d020854022c27d01610086003834d0426062c0e7826904f6075403b8122803301242a0803d16ce006401080070012000403e80f101de18bc2be827f015d000e01e8019009218943bd8559042615040008003009a0444200844d083a01140bf827f1a9101163488044809b000c02480070032072c2a0803d16ce0acc010800106f611e46398d4919d2094c04a82b10bee08c40d086db14a5000e0248541007a2d9c0108007001201bc0018095009a0adc022837b01ce11e2026c213028205fa022c0490a8200f401080070012084c00780170ae607cc10680f902a100f626784bb0c4a005c01e877d0b72003c0f9856d012d00f600c80490396001c0048471003a1a3c20084bb0c4a1dec2ac821308e60a5c0b6837b0182113a00ec0490396084c0038541000227e45368429022217b4273837b027a060406d4019809200840038009042615040078001002e006402d8411013a03d424b8495028219ec01e801d01ba15dc0f9402d93f220f45b3812510ad00860248021082218d40168b650c56001c004854101f2011403e837b08f2094c01585c700c101160248541000e002407c8213008a0dec015818a808b01242a08007001203e4109800f002e00ac36381f3041a054201cc37b001e0a0412980f3005d008602485410c5618d4003800901f2084c000879908520114010400f801e005c01c4011826a0122007c007002217e404b801100920024007801714fa2a74201838f1601004600b880306ee0124004800118e60042024c0490096005c38d89108097000400b89cc8093005c5384041802e02fa01cc1b5153100ce31287730e821dec2ae834d084e3e742ca85990a1e0b641258fe501f5005e04c80390b4e00cc02086250eea058400b8009021a29ca00bc5a714fe005c01cc5a71229005e312877504da084c27f80170a76193c0b085a714e6138c01c811d0372293c09b864d012d00e6391801782c20104312877b0096002401c82130aba11cc2d3880f14fe182400b830f154e2a7c07f857f084e053a022c6db0a820124022837b07b609ac112404582b20112025c6250eea09b41098039036e169c539404581e21a4431d86768067000402f40178ee61d04798877505f61f2c2aa801705b63e9200bc4dd0c1e3e7400b8f26803f125c84181048017001c0058033040a0dec0fe815d003e1ffa016c09b0131002e019800b000e0c1c476815d06f61be2005c007010200b4005823f0616026404e81828017001c2ad8007001600bc27581fb0402232406784370e3d002e005802d8002011401980070c4a1dd432781e500960f5401c802d009a013c2a489cb14de253409680b2809f23644fd402d8c4a1dd413685af005a1524478896b00e2265a016c5af0c4a1dd413686f3139629bc01688e880970794022804a809b1284475404b956a272c0d28ab900a501163e080068067001c3e08032804300840744043804203da01ec02101c100c60108f368057008403c4015804218f2006c02115fd001e0208007000a282a003c00f008200340038774801b3e4c43e400780860104026800d093a0104003800f002a26bc2d58b3e802b003c00a81550096025c2a687bd02ee3df200ac041002a003404c853b000e010c385811d0ec6157a006c0430056182c00680410c3e1dd437980450ec500ae0068041008628840278420802b003c0208043002a00ac46c805500721524234817701a100ae10c8098802b026410c80990a82010c00a870b023a01043b18a0a802b003c020804302aa282c061803904261d8c31187750ee61df417d87410b7229f426e850d048e04e404b40078132003c020802b00860034003803d1f2600543ba86f3006100f651d895905e6237200ac0e500720e240dc800f008225cc46c8f930eea1bcc13681e91036) (ReplayFast.packedGroup 3 0x4c2078411001a3d6c0c28023088217b409e881f041d0036024800501321504004800b0006004c20889810282001c1bd8213001a0a042e9818a801b01240028099000e00241bd819f0a82002c0018013082226040a0840f0c4a1dec2ac8213001e000400b825304aa099401682eb0aae00ec0178039006e02dc26880b500d60e341478fcb001a010c01381df029626bc32081e08027012404c8541002603e4003837b01b6084a009c09900921504001908300f6050400e40118092001404c800706f6084c2a080031c6a1f0407c8e510022007c0e885c90ba6420c1358e5b1c8a34a40098e9e8023001471a8213014a)) (q (ReplayFast.packedGroup 2 0x460248099000e00242a089f90022094c23c401180920024002809901060034003837b0426150400182810ba603e400f400d8012000c841800b0092001404c800706f6029400b8435001a11e410a8e81008a3522006c0090016004400780170f7e208c0f7884c8017012404c800700120dec2a0800f0016) (q (ReplayFast.packedGroup 1 0x4004837b001a067c00582810ba20e3400a400b809202640088411081e0034005800700120dec312877b0ab2084c2a0801704a61f0401682eb0325) (ReplayFast.packedGroup 0 0x30b4e000454d4003954a000602480050132001c2a08003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29916 : (runProg 6 (evenMask 217) (s29916,get4 s29916 0) p29916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4399 u29 29) u93 93) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,(R (R Z5418 u29 29) u93 93),Z801,Z801⟩,⟨Z1712,(R (R Z6334 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7301,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4782 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5558 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1952,(R (R Z6586 u44 44) u108 108),Z1952,Z1952⟩,⟨Z3355,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4952 u29 29) u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5767,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),(R (R Z6874 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3579,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z574,(R (R Z5234 u29 29) u93 93),Z574,Z574⟩,⟨(R u84 Z1434 84),Z6074,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z7089,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4447 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5467 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z6404,Z1768,Z1768⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7364,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4820 u29 29) u93 93) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1088,(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6656,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3425,Z7599,Z3425,Z3425⟩⟩,⟨⟨Z446,(R (R Z4985 u78 78) u114 114),Z446,Z446⟩,⟨(R u57 Z1239 57),(R Z5810 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),Z6923,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3645,(R (R (R Z7843 u44 44) u108 108) u111 111),Z3645,Z3645⟩⟩,⟨⟨Z612,(R Z5287 u115 115),Z612,Z612⟩,⟨Z1584,Z6146,Z1584,Z1584⟩,⟨(R u54 Z2729 54),Z7127,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R Z5504 u117 117) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u115 115),Z6460,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3231,(R (R Z7419 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z4864 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),Z5637,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2048,Z6742,Z2048,Z2048⟩,⟨Z3469,(R (R Z7669 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z488 u78 78),(R Z5022 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1328,(R (R Z5868 u115 115) u124 124),Z1328,Z1328⟩,⟨(R u126 Z2391 126),(R Z6992 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨Z705,(R (R Z5327 u29 29) u93 93),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6208,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2859 120),Z7181,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4693 u115 115) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5533 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,(R (R Z6518 u44 44) u108 108),Z1895,Z1895⟩,⟨Z3317,(R (R Z7464 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4900 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5711 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R Z6840 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3521,(R (R (R Z7727 u44 44) u108 108) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z538,(R (R Z5194 u29 29) u93 93),Z538,Z538⟩,⟨Z1384,Z6012,Z1384,Z1384⟩,⟨Z2427,Z7041,Z2427,Z2427⟩,Z3818⟩,⟨⟨(R u71 Z748 71),Z5365,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,Z6270,Z1657,Z1657⟩,⟨(R u121 Z2949 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u78 78),(R (R Z5423 u29 29) u93 93),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1726,Z6352,Z1726,Z1726⟩,⟨(R u57 Z3021 57),Z7325,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4793 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u29 29),(R (R (R Z5562 u29 29) u93 93) u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1963,Z6602,Z1963,Z1963⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4968 u29 29) u78 78) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5779 u115 115) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2189,Z6886,Z2189,Z2189⟩,⟨Z3610,(R (R Z7783 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z580,(R (R Z5252 u100 100) u114 114),Z580,Z580⟩,⟨(R u126 Z1541 126),(R (R Z6086 u44 44) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2579 54),Z7100,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4462 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z5477 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,Z6420,Z1777,Z1777⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7373 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4829,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R (R (R Z5586 u29 29) u93 93) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩,⟨⟨Z453,(R (R Z4991 u78 78) u100 100),Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R Z5824 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6936 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R Z625 u29 29),(R (R Z5298 u114 114) u115 115),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1589,(R Z6160 u111 111),Z1589,Z1589⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7141 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z5513 u29 29) u93 93),Z935,Z935⟩,⟨Z1831,Z6472,Z1831,Z1831⟩,⟨Z3255,Z7438,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z330 71),Z4869,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5649 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z6773,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3473,Z7677,Z3473,Z3473⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z5032 u78 78) u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1339,Z5968,Z1339,Z1339⟩,⟨Z2404,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2404,Z2404⟩,Z3753⟩,⟨⟨(R u7 Z714 7),(R (R Z5332 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R (R Z6220 u44 44) u108 108),Z1637,Z1637⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7195,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4734 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1919,(R Z6536 u28 28),Z1919,Z1919⟩,⟨Z3321,(R (R Z7475 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z362 71),(R Z4930 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5726 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3546,(R Z7741 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z544,(R Z5204 u117 117),Z544,Z544⟩,⟨Z1390,Z6028,Z1390,Z1390⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7052,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z769,(R Z5376 u114 114),Z769,Z769⟩,⟨(R u1 Z1666 1),(R Z6284 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2954 121),(R (R Z7268 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4345 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4413 u29 29) u93 93) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R (R (R Z5429 u29 29) u93 93) u124 124),Z809,Z809⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u57 Z3031 57),(R (R Z7339 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z267,Z4798,Z267,Z267⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1973 u118 118),(R Z6620 u111 111),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3384,(R (R (R Z7561 u44 44) u108 108) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4973 u29 29) u78 78) u93 93) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5792 u117 117),Z1222,Z1222⟩,⟨(R Z2214 u44 44),Z6893,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3616,(R (R Z7808 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z589,Z5267,Z589,Z589⟩,⟨Z1558,Z6108,Z1558,Z1558⟩,⟨Z2632,Z7107,Z2632,Z2632⟩,Z3915⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨Z859,(R Z5488 u114 114),Z859,Z859⟩,⟨Z1788,Z6428,Z1788,Z1788⟩,⟨(R u126 Z3200 126),(R (R Z7384 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4845 u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R Z5611 u114 114),Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R (R (R Z6690 u44 44) u108 108) u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3445,(R (R Z7629 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z469,(R (R Z5006 u78 78) u114 114),Z469,Z469⟩,⟨(R Z1282 u93 93),(R Z5831 u115 115),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2345 u111 111),Z6953,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3665⟩,⟨⟨(R Z651 u93 93),(R Z5306 u115 115),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1601 u93 93),Z6180,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7152,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4658 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z5519 u29 29) u93 93) u124 124),Z943,Z943⟩,⟨Z1871,Z6492,Z1871,Z1871⟩,⟨(R Z3261 u111 111),(R Z7446 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z334,Z4882,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5673 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2072 120),Z6788,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3498,Z7699,Z3498,Z3498⟩⟩,⟨⟨Z503,(R (R Z5038 u78 78) u117 117),Z503,Z503⟩,⟨Z1358,Z5984,Z1358,Z1358⟩,⟨Z2409,Z7009,Z2409,Z2409⟩,Z3758⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z6240,Z1642,Z1642⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7221,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4254⟩⟩,⟨⟨⟨Z156,(R (R Z4746 u78 78) u115 115),Z156,Z156⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5545 u29 29) u93 93) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1923 u117 117),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3326,(R (R Z7497 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R Z4936 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5737,Z1177,Z1177⟩,⟨Z2136,(R (R Z6852 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3563,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z548,(R Z5218 u117 117),Z548,Z548⟩,⟨Z1421,Z6044,Z1421,Z1421⟩,⟨Z2500,Z7070,Z2500,Z2500⟩,Z3854⟩,⟨⟨Z775,Z5381,Z775,Z775⟩,⟨(R u65 Z1694 65),Z6304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2958 121),(R Z7280 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4418 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z5456,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6384,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z3056 121),(R Z7353 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z286,(R (R Z4813 u29 29) u93 93),Z286,Z286⟩,⟨Z1077,(R (R (R (R Z5573 u29 29) u93 93) u114 114) u117 117),Z1077,Z1077⟩,⟨Z1977,(R (R Z6638 u44 44) u108 108),Z1977,Z1977⟩,⟨Z3413,(R (R Z7584 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4978 u29 29) u78 78) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5803 u114 114) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6910,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3632,(R (R (R Z7827 u44 44) u108 108) u111 111),Z3632,Z3632⟩⟩,⟨⟨(R Z597 u108 108),(R Z5279 u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1574 u29 29),Z6128,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2637 u52 52),Z7120,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z5497 u114 114) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u100 100),(R Z6440 u111 111),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z3206 126),Z7405,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4855 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R Z5628 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z6708 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3452,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z481,(R (R Z5016 u78 78) u115 115),Z481,Z481⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5842 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z6972 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨Z663,Z5318,Z663,Z663⟩,⟨(R Z1605 u93 93),(R Z6196 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2839,(R (R Z7163 u44 44) u108 108),Z2839,Z2839⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4686 u114 114) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R (R Z5526 u29 29) u93 93) u100 100) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6506,Z1885,Z1885⟩,⟨(R u126 Z3294 126),(R (R Z7450 u28 28) u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4888,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5685 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3505,(R (R Z7714 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z519,(R (R Z5046 u78 78) u114 114),Z519,Z519⟩,⟨Z1372,Z6000,Z1372,Z1372⟩,⟨Z2418,(R (R Z7027 u44 44) u108 108),Z2418,Z2418⟩,Z3763⟩,⟨⟨(R u71 Z736 71),(R Z5346 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,(R Z6256 u28 28),Z1652,Z1652⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4278⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4768,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5551 u29 29) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6572,Z1928,Z1928⟩,⟨Z3341,(R Z7512 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4947 u78 78) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),(R Z5749 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6865 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3570,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5227 u29 29) u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1426,Z6060,Z1426,Z1426⟩,⟨(R Z2504 u111 111),Z7076,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3861⟩,⟨⟨Z783,(R (R Z5404 u114 114) u117 117),Z783,Z783⟩,⟨(R u65 Z1701 65),Z6320,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2962 121),(R (R Z7289 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4377 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4400 u29 29) u93 93) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,(R (R Z5420 u29 29) u93 93),Z802,Z802⟩,⟨Z1714,(R (R Z6336 u44 44) u108 108),Z1714,Z1714⟩,⟨Z3018,(R (R Z7303 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4785 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5559 u29 29) u93 93),Z1023,Z1023⟩,⟨Z1954,(R (R Z6588 u44 44) u108 108),Z1954,Z1954⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4960 u78 78) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5775 u114 114) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2186 u108 108),(R (R (R Z6878 u44 44) u108 108) u111 111),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3606,Z7769,Z3606,Z3606⟩⟩,⟨⟨Z575,(R Z5241 u114 114),Z575,Z575⟩,⟨(R u84 Z1437 84),Z6076,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2518 57),Z7095,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4448 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5469 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6408,Z1770,Z1770⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7366 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4822 u29 29) u93 93) u117 117),Z296,Z296⟩,⟨(R u54 Z1089 54),(R (R (R Z5580 u29 29) u93 93) u115 115),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1990 7),(R (R Z6658 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,(R (R Z7608 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z447,(R (R Z4986 u78 78) u115 115),Z447,Z447⟩,⟨(R u57 Z1244 57),(R (R Z5812 u117 117) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z6925,Z2295,Z2295⟩,⟨Z3649,(R (R (R Z7850 u44 44) u108 108) u111 111),Z3649,Z3649⟩⟩,⟨⟨(R Z620 u29 29),(R Z5288 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1585,Z6148,Z1585,Z1585⟩,⟨Z2735,(R Z7128 u28 28),Z2735,Z2735⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4633 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u114 114),(R Z5505 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1819,Z6464,Z1819,Z1819⟩,⟨(R (R Z3232 u61 61) u64 64),Z7428,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4866 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R Z5638 u114 114) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,(R (R Z6744 u44 44) u108 108),Z2052,Z2052⟩,⟨Z3470,Z7673,Z3470,Z3470⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z5023 u78 78) u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1336,Z5956,Z1336,Z1336⟩,⟨(R Z2396 u78 78),(R Z6994 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2860 120),Z7182,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4696 u115 115) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5534 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R (R Z6520 u44 44) u108 108),Z1897,Z1897⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z343 7),(R Z4921 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5717,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3522,(R (R Z7729 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z540,Z5197,Z540,Z540⟩,⟨Z1385,(R (R Z6014 u44 44) u108 108),Z1385,Z1385⟩,⟨Z2454,Z7046,Z2454,Z2454⟩,Z3821⟩,⟨⟨(R Z754 u111 111),Z5366,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1658,Z6272,Z1658,Z1658⟩,⟨(R u121 Z2950 121),(R (R Z7261 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u78 78),(R (R (R Z5425 u29 29) u93 93) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1729,Z6356,Z1729,Z1729⟩,⟨(R u57 Z3022 57),Z7326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4794 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R (R (R Z5564 u29 29) u93 93) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1965,Z6604,Z1965,Z1965⟩,⟨Z3376,(R (R Z7553 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4969 u29 29) u78 78) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R (R Z5784 u117 117) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,⟨Z3611,(R (R Z7787 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨Z583,Z5258,Z583,Z583⟩,⟨(R u126 Z1544 126),(R Z6092 u111 111),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2625,Z7101,Z2625,Z2625⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5480,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨(R u126 Z3195 126),Z7377,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4832 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1104,(R (R Z5592 u100 100) u114 114),Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R (R Z6674 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3437,(R (R Z7619 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z456,(R (R Z4992 u78 78) u100 100),Z456,Z456⟩,⟨(R u121 Z1271 121),(R (R Z5826 u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6939,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5299 u114 114) u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1597,Z6168,Z1597,Z1597⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7146,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4650 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z5514 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6476,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z3258 u111 111),(R (R Z7440 u44 44) u108 108),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4872 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5657 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2059 120),(R (R Z6775 u44 44) u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3489,(R (R (R Z7682 u44 44) u108 108) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z5035 u78 78),Z493,Z493⟩,⟨Z1340,Z5972,Z1340,Z1340⟩,⟨Z2406,Z7002,Z2406,Z2406⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R (R Z5333 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z6224 u111 111),Z1638,Z1638⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7198 u44 44) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4737 u29 29) u78 78) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5540 u29 29) u93 93) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1920 u117 117),(R Z6544 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3322,(R (R Z7479 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4931 u78 78) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5730 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3547,(R Z7743 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z545,Z5207,Z545,Z545⟩,⟨Z1391,Z6032,Z1391,Z1391⟩,⟨(R (R Z2479 u44 44) u64 64),Z7057,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3833⟩,⟨⟨Z770,(R Z5377 u115 115),Z770,Z770⟩,⟨(R u1 Z1672 1),Z6292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4347 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4414 u29 29) u93 93) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z810 u78 78),(R (R Z5430 u29 29) u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6372,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z3032 57),Z7346,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z268,(R (R Z4799 u29 29) u93 93),Z268,Z268⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5570 u29 29) u93 93) u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1974 u118 118),Z6628,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4974 u29 29) u78 78) u93 93) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),Z5795,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2230,Z6895,Z2230,Z2230⟩,⟨Z3618,(R (R (R Z7812 u44 44) u108 108) u111 111),Z3618,Z3618⟩⟩,⟨⟨Z593,(R Z5271 u114 114),Z593,Z593⟩,⟨Z1559,Z6112,Z1559,Z1559⟩,⟨Z2633,Z7110,Z2633,Z2633⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4568 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z5490 u117 117),Z864,Z864⟩,⟨Z1790,Z6432,Z1790,Z1790⟩,⟨(R u126 Z3202 126),(R (R (R Z7392 u44 44) u108 108) u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4849,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,(R Z5619 u114 114),Z1113,Z1113⟩,⟨(R u71 Z2013 71),(R (R (R Z6692 u44 44) u108 108) u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3446,(R Z7633 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z470,(R (R Z5008 u78 78) u117 117),Z470,Z470⟩,⟨Z1288,(R Z5834 u117 117),Z1288,Z1288⟩,⟨Z2346,Z6964,Z2346,Z2346⟩,Z3668⟩,⟨⟨Z653,(R (R Z5308 u117 117) u124 124),Z653,Z653⟩,⟨(R Z1602 u93 93),Z6184,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2825,(R (R Z7154 u44 44) u108 108),Z2825,Z2825⟩,(R (R (R Z4066 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4666 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R (R Z5520 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1876,(R Z6496 u28 28),Z1876,Z1876⟩,⟨(R Z3263 u111 111),(R Z7447 u28 28),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4883 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5679 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2076 120),(R (R Z6789 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3500,Z7705,Z3500,Z3500⟩⟩,⟨⟨Z514,(R Z5041 u78 78),Z514,Z514⟩,⟨(R Z1364 u28 28),Z5988,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2412,Z7016,Z2412,Z2412⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5338 u29 29) u93 93) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,Z6244,Z1644,Z1644⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7223 u44 44) u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4258 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4747 u78 78) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R (R Z6556 u28 28) u44 44) u108 108),Z1924,Z1924⟩,⟨Z3333,(R Z7502 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4938 u29 29) u78 78) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5739 u114 114) u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6857,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3564,(R (R Z7751 u28 28) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z551,(R (R Z5222 u29 29) u93 93),Z551,Z551⟩,⟨(R u84 Z1422 84),Z6048,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2501 u108 108) u111 111),Z7071,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3858⟩,⟨⟨Z777,(R Z5391 u114 114),Z777,Z777⟩,⟨(R u65 Z1695 65),Z6308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2959 121),Z7282,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4420 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z5458 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z6386 u44 44) u108 108),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z3057 121),(R Z7355 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z289,(R (R Z4815 u29 29) u93 93),Z289,Z289⟩,⟨Z1079,(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z6640 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z436,(R Z4980 u78 78),Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5805 u114 114) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6911,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3635,(R (R Z7829 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z599,(R Z5280 u115 115),Z599,Z599⟩,⟨(R Z1577 u29 29),(R Z6130 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u54 Z2720 54),Z7121,(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5498 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6448,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 Z3209 126),(R (R Z7407 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5631,Z1123,Z1123⟩,⟨Z2030,(R Z6721 u28 28),Z2030,Z2030⟩,⟨Z3454,Z7654,Z3454,Z3454⟩⟩,⟨⟨Z482,(R (R Z5017 u78 78) u117 117),Z482,Z482⟩,⟨Z1317,(R (R (R Z5853 u114 114) u115 115) u117 117),Z1317,Z1317⟩,⟨(R u126 Z2382 126),Z6976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5321 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,Z6200,Z1606,Z1606⟩,⟨Z2840,(R (R (R Z7167 u44 44) u108 108) u111 111),Z2840,Z2840⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4689 u114 114),Z87,Z87⟩,⟨(R u84 Z998 84),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z6508,Z1888,Z1888⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7452 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4890 u114 114) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5686 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3506,(R (R Z7719 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z522,(R (R (R Z5047 u78 78) u115 115) u117 117),Z522,Z522⟩,⟨Z1373,Z6004,Z1373,Z1373⟩,⟨Z2423,(R (R (R Z7031 u44 44) u108 108) u111 111),Z2423,Z2423⟩,Z3764⟩,⟨⟨(R u71 Z739 71),(R (R Z5357 u100 100) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1653,Z6260,Z1653,Z1653⟩,⟨(R u57 Z2946 57),Z7242,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4284⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4770 u29 29) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5552 u29 29) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1937,Z6576,Z1937,Z1937⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R Z4948 u78 78) u117 117),Z387,Z387⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5755 u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2171,Z6869,Z2171,Z2171⟩,⟨Z3572,(R (R Z7760 u28 28) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5229 u29 29) u93 93) u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z6064 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z7078 u44 44) u108 108),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3862⟩,⟨⟨Z790,(R Z5407 u114 114),Z790,Z790⟩,⟨(R u65 Z1703 65),Z6324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2963 121),Z7294,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4390 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4402 u29 29) u93 93) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z803,(R (R Z5421 u29 29) u93 93),Z803,Z803⟩,⟨Z1723,(R Z6340 u111 111),Z1723,Z1723⟩,⟨(R u57 Z3019 57),Z7314,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4787 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z5560 u29 29) u93 93) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1957,(R Z6592 u111 111),Z1957,Z1957⟩,⟨Z3372,(R (R Z7535 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4962 u78 78) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R (R Z5777 u114 114) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,(R (R Z6880 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3608,(R (R Z7772 u44 44) u108 108),Z3608,Z3608⟩⟩,⟨⟨Z577,(R Z5243 u117 117),Z577,Z577⟩,⟨(R Z1443 u124 124),Z6080,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z7096,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4453 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z5475 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z6412 u28 28),Z1771,Z1771⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7367 u111 111),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4824 u29 29) u93 93) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u54 Z1092 54),(R (R (R (R Z5582 u29 29) u93 93) u117 117) u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1992 7),(R (R Z6660 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3428,Z7612,Z3428,Z3428⟩⟩,⟨⟨Z450,(R (R Z4987 u78 78) u117 117),Z450,Z450⟩,⟨(R u57 Z1245 57),(R Z5817 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,Z3651⟩,⟨⟨Z621,(R Z5292 u114 114),Z621,Z621⟩,⟨Z1586,Z6152,Z1586,Z1586⟩,⟨Z2738,(R Z7131 u28 28),Z2738,Z2738⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4636 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R Z5511 u29 29) u93 93),Z917,Z917⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7434 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4867,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R Z5639 u114 114) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),Z6758,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3471,(R (R Z7674 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z490,(R (R Z5025 u78 78) u117 117),Z490,Z490⟩,⟨Z1337,Z5960,Z1337,Z1337⟩,⟨Z2402,(R Z6995 u28 28),Z2402,Z2402⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R (R Z5329 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,Z6216,Z1633,Z1633⟩,⟨(R (R Z2877 u115 115) u117 117),(R (R Z7184 u44 44) u108 108),(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩,(R Z4229 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4702 u115 115) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5535 u29 29) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1899,(R Z6524 u111 111),Z1899,Z1899⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),(R Z4926 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5719 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6842 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,(R Z7735 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z541,Z5198,Z541,Z541⟩,⟨Z1388,(R (R Z6016 u44 44) u108 108),Z1388,Z1388⟩,⟨Z2463,Z7047,Z2463,Z2463⟩,Z3823⟩,⟨⟨Z758,(R Z5367 u114 114),Z758,Z758⟩,⟨Z1659,Z6276,Z1659,Z1659⟩,⟨(R u121 Z2952 121),(R Z7262 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z807 u78 78),(R (R (R Z5426 u29 29) u93 93) u115 115),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1734,Z6360,Z1734,Z1734⟩,⟨(R u57 Z3029 57),(R (R Z7328 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4795 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5565 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,Z6612,Z1968,Z1968⟩,⟨Z3378,(R Z7554 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4971 u29 29) u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5785 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u44 44),Z6889,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3613,(R (R (R Z7791 u44 44) u108 108) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z584,(R Z5262 u114 114),Z584,Z584⟩,⟨(R (R Z1547 u78 78) u93 93),Z6100,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2629,(R (R Z7103 u44 44) u108 108),Z2629,Z2629⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4554,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5484 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6424,Z1782,Z1782⟩,⟨(R u126 Z3198 126),Z7378,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4834 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5598,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6680 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3441,(R (R Z7623 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z459,(R (R (R Z4996 u78 78) u100 100) u114 114),Z459,Z459⟩,⟨(R u121 Z1276 121),(R Z5827 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u111 111),Z6940,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3661⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5301 u114 114) u124 124),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1598,Z6172,Z1598,Z1598⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7148 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4652 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5515 u29 29) u93 93) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6480 u44 44) u108 108),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3259,(R Z7444 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u71 Z332 71),Z4875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2064 120),(R Z6783 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3491,(R Z7691 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z496,(R (R Z5036 u78 78) u114 114),Z496,Z496⟩,⟨Z1341,Z5976,Z1341,Z1341⟩,⟨Z2407,Z7003,Z2407,Z2407⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5334 u29 29) u93 93) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z6232,Z1639,Z1639⟩,⟨(R u120 Z2914 120),Z7208,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4742 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5541 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1921 u117 117),(R Z6548 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3323,Z7494,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4933 u78 78) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5731,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z6847 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3548,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z546,Z5214,Z546,Z546⟩,⟨Z1392,Z6036,Z1392,Z1392⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7062,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3835⟩,⟨⟨Z771,(R Z5378 u117 117),Z771,Z771⟩,⟨(R u65 Z1689 65),Z6296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2956 121),Z7278,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4353 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4415 u29 29) u93 93) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z5437 u114 114),Z811,Z811⟩,⟨(R Z1760 u100 100),Z6376,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z269,(R Z4807 u114 114),Z269,Z269⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5571 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),Z6632,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4975 u29 29) u78 78) u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1224 120),(R Z5796 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2235,(R (R Z6897 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3619,(R (R Z7814 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z594 u108 108),(R Z5273 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1560,Z6116,Z1560,Z1560⟩,⟨(R Z2634 u52 52),Z7112,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4570 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R (R Z5494 u114 114) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,(R (R Z6434 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u126 Z3203 126),(R Z7401 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4851,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R Z6698 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3447,Z7637,Z3447,Z3447⟩⟩,⟨⟨Z476,(R Z5011 u78 78),Z476,Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5838 u114 114) u115 115),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u111 111),Z6965,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3689⟩,⟨⟨Z654,(R (R Z5313 u29 29) u93 93),Z654,Z654⟩,⟨(R Z1603 u93 93),Z6188,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2836,(R (R Z7159 u44 44) u108 108),Z2836,Z2836⟩,(R (R (R Z4068 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z6500,Z1879,Z1879⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7448 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4884 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5680 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),Z6800,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3501,(R (R Z7708 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z515,(R (R (R Z5042 u78 78) u114 114) u115 115),Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5992 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R (R Z7018 u44 44) u108 108),Z2413,Z2413⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R (R Z5339 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6248,Z1649,Z1649⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7232,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z4749 u78 78) u124 124),Z163,Z163⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5549 u29 29) u93 93) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1925,(R (R Z6560 u28 28) u111 111),Z1925,Z1925⟩,⟨Z3337,Z7505,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),(R Z4941 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z5742 u114 114),Z1184,Z1184⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6859 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3566,(R Z7753 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z557,(R (R (R Z5223 u29 29) u93 93) u100 100),Z557,Z557⟩,⟨Z1423,Z6052,Z1423,Z1423⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7072 u28 28),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3859⟩,⟨⟨Z779,Z5396,Z779,Z779⟩,⟨(R u65 Z1698 65),(R Z6312 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2960 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R Z5460 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z6392 u111 111),Z1765,Z1765⟩,⟨(R u121 Z3060 121),(R Z7356 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z292,(R (R Z4816 u29 29) u93 93),Z292,Z292⟩,⟨(R u54 Z1080 54),(R (R (R Z5576 u29 29) u93 93) u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1984 7),(R Z6644 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z440,(R Z4982 u78 78),Z440,Z440⟩,⟨(R u120 Z1228 120),(R Z5806 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2239 u108 108),(R (R Z6913 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3642,(R (R (R Z7837 u44 44) u108 108) u111 111),Z3642,Z3642⟩⟩,⟨⟨Z603,(R Z5281 u117 117),Z603,Z603⟩,⟨Z1578,Z6136,Z1578,Z1578⟩,⟨(R u54 Z2722 54),Z7122,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4600 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R Z5499 u115 115) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6452,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7416,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4862 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R Z5632 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2035,Z6725,Z2035,Z2035⟩,⟨Z3456,(R (R Z7656 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z486,(R (R Z5019 u78 78) u124 124),Z486,Z486⟩,⟨Z1322,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1322,Z1322⟩,⟨(R u126 Z2386 126),Z6985,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5322 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z6204,Z1614,Z1614⟩,⟨(R Z2848 u56 56),(R (R Z7169 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4098 u78 78) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4691 u114 114),Z88,Z88⟩,⟨(R u84 Z999 84),(R (R (R (R Z5530 u29 29) u93 93) u100 100) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z6512,Z1893,Z1893⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7461,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4893 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5692 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3517,(R Z7720 u111 111),Z3517,Z3517⟩⟩,⟨⟨Z529,(R (R (R Z5052 u78 78) u117 117) u124 124),Z529,Z529⟩,⟨Z1375,Z6006,Z1375,Z1375⟩,⟨Z2425,(R (R Z7033 u44 44) u108 108),Z2425,Z2425⟩,Z3786⟩,⟨⟨(R u71 Z742 71),Z5363,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,Z6264,Z1654,Z1654⟩,⟨(R u57 Z2947 57),(R (R Z7244 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4774,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5553 u29 29) u93 93) u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u54 Z1940 54),Z6580,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4950 u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5757 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2180,(R (R Z6870 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3574,(R Z7762 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5230 u29 29) u93 93) u115 115),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z6068,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2506 u108 108),Z7081,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3863⟩,⟨⟨Z791,(R Z5411 u115 115),Z791,Z791⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2964 121),(R Z7297 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4403 u29 29) u93 93) u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z804,(R (R Z5422 u29 29) u93 93),Z804,Z804⟩,⟨Z1724,Z6348,Z1724,Z1724⟩,⟨(R u57 Z3020 57),(R (R Z7316 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4788,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R (R Z5561 u29 29) u93 93) u115 115),Z1046,Z1046⟩,⟨Z1961,Z6600,Z1961,Z1961⟩,⟨Z3373,(R (R Z7548 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4966 u29 29) u78 78) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1212 120),(R Z5778 u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u108 108),Z6884,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3609,(R (R Z7778 u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z578,(R Z5247 u100 100),Z578,Z578⟩,⟨(R u126 Z1539 126),Z6084,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2567 54),Z7099,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z5476 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6416,Z1773,Z1773⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7370,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4825 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u54 Z1095 54),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1993 7),(R Z6664 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3430,(R (R Z7614 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z452,(R Z4990 u78 78),Z452,Z452⟩,⟨(R u121 Z1265 121),(R Z5818 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6928 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3654⟩,⟨⟨(R Z623 u29 29),(R Z5296 u124 124),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1588,(R (R Z6154 u44 44) u108 108),Z1588,Z1588⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R (R Z5512 u29 29) u93 93),Z928,Z928⟩,⟨Z1825,Z6470,Z1825,Z1825⟩,⟨(R (R Z3234 u61 61) u64 64),Z7437,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5642 u114 114),Z1129,Z1129⟩,⟨(R Z2054 u56 56),(R (R Z6760 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3472,(R Z7675 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R Z491 u78 78),(R Z5028 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1338,Z5964,Z1338,Z1338⟩,⟨Z2403,(R Z6996 u28 28),Z2403,Z2403⟩,Z3752⟩,⟨⟨(R u7 Z713 7),(R (R Z5330 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,(R (R Z6218 u44 44) u108 108),Z1635,Z1635⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7185 u111 111),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4730 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R (R (R Z5536 u29 29) u93 93) u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z6532,Z1902,Z1902⟩,⟨Z3320,(R (R Z7470 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),(R Z4927 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5724,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6843 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z543,(R Z5202 u114 114),Z543,Z543⟩,⟨Z1389,(R Z6020 u111 111),Z1389,Z1389⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7049 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨Z768,Z5372,Z768,Z768⟩,⟨(R u1 Z1663 1),(R (R Z6280 u44 44) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2953 121),Z7265,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u78 78),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1743,(R Z6364 u28 28),Z1743,Z1743⟩,⟨(R u57 Z3030 57),Z7337,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z247,(R Z4797 u124 124),Z247,Z247⟩,⟨(R Z1072 u117 117),(R (R (R Z5566 u29 29) u93 93) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1971 u118 118),(R (R Z6614 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3382,(R (R Z7557 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4972 u29 29) u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5790 u114 114),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2213 u44 44),Z6890,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3615,(R (R Z7799 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z586,(R Z5264 u117 117),Z586,Z586⟩,⟨Z1553,Z6104,Z1553,Z1553⟩,⟨Z2630,Z7106,Z2630,Z2630⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4560,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z5487,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z6426,Z1787,Z1787⟩,⟨(R u126 Z3199 126),(R (R Z7379 u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z313 7),Z4837,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1108,(R Z5602 u114 114),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6688,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3443,(R (R (R Z7627 u44 44) u108 108) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z462,(R Z5004 u78 78),Z462,Z462⟩,⟨(R u121 Z1277 121),(R (R Z5828 u115 115) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u111 111),(R (R Z6942 u44 44) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3663⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5302 u114 114),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1600 u93 93),Z6176,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7151,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4654 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5517 u29 29) u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6484 u111 111),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z3260 u111 111),(R Z7445 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u71 Z333 71),Z4876,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5672 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2070 120),Z6787,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3495,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z499,(R (R Z5037 u78 78) u115 115),Z499,Z499⟩,⟨Z1355,Z5980,Z1355,Z1355⟩,⟨Z2408,(R (R Z7005 u44 44) u108 108),Z2408,Z2408⟩,Z3757⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5335 u29 29) u93 93) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z6236,Z1640,Z1640⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z7211 u44 44) u108 108),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4252⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u78 78) u114 114),Z141,Z141⟩,⟨(R u84 Z1008 84),(R (R Z5544 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1922 u117 117),(R Z6552 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4935 u78 78) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R Z5732 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3550,(R Z7749 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z547,(R Z5216 u114 114),Z547,Z547⟩,⟨Z1393,Z6040,Z1393,Z1393⟩,⟨Z2495,(R (R Z7064 u44 44) u108 108),Z2495,Z2495⟩,Z3840⟩,⟨⟨Z774,(R Z5380 u124 124),Z774,Z774⟩,⟨(R u65 Z1692 65),Z6300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2957 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4416 u29 29) u93 93) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5439 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6380,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z3034 57),(R (R Z7349 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z270,(R Z4809 u117 117),Z270,Z270⟩,⟨Z1076,(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),Z1076,Z1076⟩,⟨(R Z1976 u118 118),Z6636,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3388,Z7582,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4977 u29 29) u78 78) u93 93) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R (R Z5802 u114 114) u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6900,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3620,(R (R Z7823 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z596 u108 108),Z5276,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1562,Z6120,Z1562,Z1562⟩,⟨(R Z2635 u52 52),(R (R Z7114 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4576 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R (R Z5495 u114 114) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1802,(R (R Z6436 u44 44) u108 108),Z1802,Z1802⟩,⟨(R u126 Z3205 126),Z7404,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4853 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R Z5626 u114 114),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R (R Z6700 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3451,(R Z7646 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z480,(R (R Z5015 u78 78) u114 114),Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5839 u114 114) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R (R Z6967 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3696⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨Z1604,Z6192,Z1604,Z1604⟩,⟨Z2838,Z7162,Z2838,Z2838⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4676 u114 114) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5524 u29 29) u93 93) u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1882,Z6504,Z1882,Z1882⟩,⟨(R u126 Z3293 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4885 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5683 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R (R Z6802 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3503,Z7712,Z3503,Z3503⟩⟩,⟨⟨Z518,(R (R (R Z5043 u78 78) u114 114) u117 117),Z518,Z518⟩,⟨Z1370,Z5996,Z1370,Z1370⟩,⟨Z2415,(R (R Z7023 u44 44) u108 108),Z2415,Z2415⟩,Z3762⟩,⟨⟨(R u71 Z733 71),Z5341,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,Z6252,Z1651,Z1651⟩,⟨(R u57 Z2940 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4274⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4750 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5550 u29 29) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u54 Z1927 54),(R Z6568 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3339,Z7506,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4946 u78 78) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1196,(R Z5746 u115 115),Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),Z6863,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3569,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5224 u29 29) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z6056,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2503 u108 108) u111 111),Z7075,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3860⟩,⟨⟨Z780,(R Z5397 u114 114),Z780,Z780⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2961 121),(R (R (R Z7287 u44 44) u108 108) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5463,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z6400,Z1767,Z1767⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4818 u29 29) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1082,(R (R (R (R Z5577 u29 29) u93 93) u115 115) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6652,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3424,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z441,(R Z4983 u78 78),Z441,Z441⟩,⟨Z1235,(R (R Z5807 u115 115) u117 117),Z1235,Z1235⟩,⟨(R (R Z2240 u108 108) u111 111),Z6920,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3644,(R (R Z7839 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z606,(R Z5286 u114 114),Z606,Z606⟩,⟨(R Z1579 u29 29),Z6138,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u54 Z2723 54),(R (R Z7124 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5502 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6456 u28 28),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),(R Z4863 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R Z5634 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,(R (R Z6727 u44 44) u108 108),Z2041,Z2041⟩,⟨Z3458,Z7667,Z3458,Z3458⟩⟩,⟨⟨(R Z487 u78 78),(R Z5020 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R (R Z5859 u114 114) u117 117),Z1326,Z1326⟩,⟨(R u126 Z2388 126),Z6986,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3715⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5326,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2850 u56 56),Z7179,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4100 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4692 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5532 u29 29) u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,Z6516,Z1894,Z1894⟩,⟨(R u126 Z3306 126),Z7463,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4894 u115 115) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z6835 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3519,(R (R Z7723 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z535,(R (R Z5053 u78 78) u117 117),Z535,Z535⟩,⟨Z1378,Z6008,Z1378,Z1378⟩,⟨Z2426,Z7040,Z2426,Z2426⟩,Z3789⟩,⟨⟨(R u71 Z745 71),Z5364,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,Z6268,Z1656,Z1656⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7251 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4778 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,⟨Z3353,(R (R Z7518 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R Z4951 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u56 56),(R Z5764 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u108 108),(R Z6871 u111 111),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3575,(R (R (R (R Z7763 u28 28) u44 44) u108 108) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z573,(R (R (R Z5231 u29 29) u93 93) u117 117),Z573,Z573⟩,⟨Z1432,Z6072,Z1432,Z1432⟩,⟨(R u57 Z2509 57),Z7088,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨Z794,(R Z5414 u117 117),Z794,Z794⟩,⟨Z1706,Z6332,Z1706,Z1706⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7300,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29916 ok29916)
