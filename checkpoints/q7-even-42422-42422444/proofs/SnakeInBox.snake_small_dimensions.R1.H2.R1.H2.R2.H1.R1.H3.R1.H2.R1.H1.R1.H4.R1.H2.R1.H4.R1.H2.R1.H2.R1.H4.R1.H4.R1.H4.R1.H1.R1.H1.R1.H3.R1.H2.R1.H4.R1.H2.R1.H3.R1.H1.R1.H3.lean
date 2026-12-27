import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s23921 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8412679162496524402732) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 103915728511117) (lf 1035947767908483148) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101305045) (lf 891820490707484740) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 1812111379) (lf 8486466143189543338036) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 1103490769484300296) (lf 12953526453) (lf 12953526453)) (lf 1099005867797004452) (lf 94567328743468)) (node (node (lf 981871590588432522) (lf 9371981917422762115126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 8560009900915381501960) (lf 15235342531) (lf 15235342531)) (lf 2023603) (lf 7822230220953321111580)) (node (node (lf 12148056227) (lf 8412670166292385923136) (lf 12148056227) (lf 12148056227)) (node (lf 5839167571) (lf 1044936278552674324) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 9150566931048665137180))) (node (node (node (lf 2483200005) (lf 819754093328646196) (lf 2483200005) (lf 2483200005)) (node (lf 1450159) (lf 9150548947436481200212) (lf 1450159) (lf 1450159)) (node (lf 140202833862815) (lf 7674737351848366751806) (lf 140202833862815) (lf 140202833862815)) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 100060390441014) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 134702523793446) (lf 12685058221) (lf 12685058221)) (lf 1108013067185963206) (lf 1035927978913873974)) (node (node (lf 6936696433977169445004) (lf 139646433034298) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276495052932) (lf 882806691161735176) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800631) (lf 864776894657544220)) (node (node (lf 12282290339) (lf 9371972915721065496640) (lf 12282290339) (lf 12282290339)) (node (lf 186922681647172) (lf 828750302701420570) (lf 186922681647172) (lf 186922681647172)) (lf 3277079) (lf 8412526040109193527340))) (node (node (node (lf 145140366778372) (lf 1116991671687921716) (lf 145140366778372) (lf 145140366778372)) (node (lf 819754100241744018) (lf 9150566962934502342742) (lf 819754100241744018) (lf 819754100241744018)) (lf 1585320401457250336) (lf 3506547)) (node (node (lf 152835740327954) (lf 1008906378532159542) (lf 152835740327954) (lf 152835740327954)) (node (lf 864796144030826654) (lf 1103509466014089296) (lf 864796144030826654) (lf 864796144030826654)) (lf 16712016103) (lf 139647037456456)) (node (node (lf 4362346525) (lf 1026938369496236090) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 5903624713299868942348) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161192) (lf 9150449837458353291292)) (node (node (lf 12416491657) (lf 1144030862041055304) (lf 12416491657) (lf 12416491657)) (node (lf 14967038103) (lf 936849888300892192) (lf 14967038103) (lf 14967038103)) (lf 3309863) (lf 1144008871808286764))) (node (node (node (lf 1695879) (lf 954862082686812212) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 9372063002007264231514) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876195) (lf 3441023)) (node (node (lf 1220745) (lf 8265105215404137693238) (lf 1220745) (lf 1220745)) (node (lf 141300197630113) (lf 828744803935240200) (lf 141300197630113) (lf 141300197630113)) (lf 17248690353) (lf 1144037459715145824)) (node (node (lf 3422871587) (lf 1008911876090298432) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 7674638245168773726220) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563509310) (lf 1144000075715411996)) (node (node (lf 11611234467) (lf 1144040757645852744) (lf 11611234467) (lf 11611234467)) (node (lf 1558297154224275530) (lf 936849888703545382) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391803) (lf 1116987273641525292)))) (node (node (node (node (lf 1335429) (lf 9150566939844758159404) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 1035951066443415628) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1826911) (lf 936857586492899398) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 10403111059) (lf 8486484157588052852788) (lf 10403111059) (lf 10403111059)) (node (lf 1581241) (lf 1103489670241091596) (lf 1581241) (lf 1581241)) (lf 61029942616163) (lf 98965106786356)) (node (node (lf 15944730714125) (lf 954868679756480570) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8560027915313891016712) (lf 1613893) (lf 1613893)) (lf 1108019663920054450) (lf 8486313007608072929308)) (node (node (lf 15369347237) (lf 8043744292016778559552) (lf 15369347237) (lf 15369347237)) (node (lf 14430150867) (lf 8560181044298291658772) (lf 14430150867) (lf 14430150867)) (lf 3293443) (lf 9150593952646429409308))) (node (node (node (lf 10000375941) (lf 8412535051706494795828) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 9150566961834990714964) (lf 12953460909) (lf 12953460909)) (node (lf 140202699612367) (lf 8560289158177139441734) (lf 140202699612367) (lf 140202699612367)) (lf 3514795)) (node (node (lf 99516339626131) (lf 1008906378532044854) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 134702523875376) (lf 1564735) (lf 1564735)) (lf 1108013067185733798) (lf 105562176553024)) (node (node (lf 8117414155484147122316) (lf 123151745384506) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 1044936277747367944) (lf 56630687899719) (lf 56630687899719)) (lf 17114800375) (lf 981870486714007580)) (node (node (lf 8486322024707295297670) (lf 117653516157000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832804037) (lf 828752501724708890) (lf 14832804037) (lf 14832804037)) (lf 3277083) (lf 819749695013699628))) (node (node (node (lf 1400971) (lf 8043645206227906461748) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 8486529212276024311894) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101321377) (lf 3408249)) (node (node (lf 12282159251) (lf 981884780365316150) (lf 12282159251) (lf 12282159251)) (node (lf 9371810785588483047582) (lf 5903588682303826657288) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2040041) (lf 125353386082380)) (node (node (lf 10805829789) (lf 1026943867054456890) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 5903633720499123699724) (lf 57729259970569) (lf 57729259970569)) (lf 9445854497302812360888) (lf 981870486714122268)) (node (node (lf 15637881009) (lf 1144031961552699464) (lf 15637881009) (lf 15637881009)) (node (lf 9076798001593970114710) (lf 8560172043696106668064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260715) (lf 7896071249239915102252))) (node (node (node (lf 927837191354269830) (lf 1026919677798481972) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 7010591510958326464662) (lf 9371981940512506298464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1859779) (lf 85770967138332)) (node (node (lf 1515657) (lf 8265123229802647207990) (lf 1515657) (lf 1515657)) (node (lf 9445602264933595480224) (lf 8559964864919107715080) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17181573296) (lf 1144039659006836836)) (node (node (lf 15235063971) (lf 1144019866924679232) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 7010456383720266088468) (lf 14027448523) (lf 14027448523)) (lf 1153061708849987774) (lf 8412670146501176623132)) (node (node (lf 26941055131685) (lf 1026937269984591948) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610379350219) (lf 8560289140584953397286) (lf 122610379350219) (lf 122610379350219)) (lf 3350935) (lf 981879282807177260)))) (node (node (node (node (lf 1335435) (lf 8486529189186280128556) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 1117018059967332428) (lf 11879702695) (lf 11879702695)) (node (lf 69825364451415) (lf 936859785516154954) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 1220629) (lf 8486511179185817124916) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1103489670777962516) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616103) (lf 1116991672695062580)) (node (node (lf 1279038238836817932) (lf 1116998268757737530) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 828755799051681800) (lf 55531042054213) (lf 55531042054213)) (lf 2007221) (lf 7084369465202851627036)) (node (node (lf 99517413499013) (lf 9150566950839874437184) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698602707) (lf 7231844335302459260950) (lf 14698602707) (lf 14698602707)) (lf 3383707) (lf 9371972895929856196636))) (node (node (node (lf 13221666949) (lf 864790088797077556) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 9371954912317672259668) (lf 3959857203) (lf 3959857203)) (lf 9371954918371161194702) (lf 3244399)) (node (node (lf 12147925125) (lf 864791189114060854) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 134705745166440) (lf 69823216705591) (lf 69823216705591)) (lf 57731273498697) (lf 9060319304)) (node (node (lf 14966595743) (lf 139646433067066) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 7674701293364533772296) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17114783975) (lf 1144000075715264540)) (node (node (lf 15637733541) (lf 126450682921032) (lf 15637733541) (lf 15637733541)) (node (lf 52232641470535) (lf 828753601639006240) (lf 52232641470535) (lf 52232641470535)) (lf 3490077) (lf 8412535047308448284716))) (node (node (node (lf 774704907278172292) (lf 9371810779537410097204) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915996881045) (lf 9372062999808240975958) (lf 103915996881045) (lf 103915996881045)) (lf 17248821457) (lf 3506553)) (node (node (lf 14429905047) (lf 1116992771199696950) (lf 14429905047) (lf 14429905047)) (node (lf 175926223028272) (lf 5903624711100845686792) (lf 175926223028272) (lf 175926223028272)) (lf 15168258218) (lf 981902375571374166)) (node (node (lf 15100813469) (lf 1035953265466703930) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 1116978477548503068)) (node (node (lf 1044936280432230564) (lf 1144034160575987784) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1843415) (lf 828753601907441700) (lf 1843415) (lf 1843415)) (lf 3424565) (lf 8486367059599694495788))) (node (node (node (lf 270345) (lf 7896161325630509187124) (lf 270345) (lf 270345)) (node (lf 9076653869361651826838) (lf 9372063007504822370404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6778806341) (lf 85771235721244)) (node (node (lf 50031738724379) (lf 9371927874227233570870) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 6125039683181291503624) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 7822194192156302082076)) (node (node (lf 8338730055520019054755) (lf 1008911876090331200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 7010483405318030360596) (lf 14966972619) (lf 14966972619)) (lf 2105599) (lf 8043744272225569259548)) (node (node (lf 3288702989) (lf 981902372551442508) (lf 3288702989) (lf 3288702989)) (node (lf 999920078253867210) (lf 936849889374634032) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506497) (lf 1116987273641558060)))) (node (node (node (node (lf 1597603) (lf 9371981911925203976236) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 1144050653250650188) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862875) (lf 1044957171689521246) (lf 140202833862875) (lf 140202833862875)) (lf 3490139)) (node (node (lf 46732801187861) (lf 9150611980239078457396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1103489671583268896) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029808136231) (lf 954863185621057590)) (node (node (lf 103914654638221) (lf 123151745351738) (lf 103914654638221) (lf 103914654638221)) (node (lf 125358554259650) (lf 7453277314084833198088) (lf 125358554259650) (lf 125358554259650)) (lf 8121147479) (lf 8043600157037493141532)) (node (node (lf 1368103) (lf 9150593972437638709312) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 999900282413105174) (lf 14698569875) (lf 14698569875)) (lf 3293461) (lf 810742496027377708))) (node (node (node (lf 1237127) (lf 981883680853540916) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 9371981933915436531796) (lf 12148170915) (lf 12148170915)) (lf 1843297) (lf 3482023)) (node (node (lf 117108525670533) (lf 8412580088802280210486) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117039) (lf 1103509465208782916) (lf 140200686117039) (lf 140200686117039)) (lf 136904835916005) (lf 125353386082376)) (node (node (lf 12819095703) (lf 1117009263874179130) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 7674737322161552801800) (lf 44535120453701) (lf 44535120453701)) (lf 16577781943) (lf 8043645193033766928412)) (node (node (lf 15637733513) (lf 1008922871206674504) (lf 15637733513) (lf 15637733513)) (node (lf 12618104419007622332438) (lf 7231916398394055458848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227941) (lf 94563100737580))) (node (node (node (lf 1302667) (lf 981883680853655604) (lf 1302667) (lf 1302667)) (node (lf 9002857884217955877012) (lf 8486529214475047567450) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6913040483) (lf 3416479)) (node (node (lf 1237141) (lf 8412670160794827784246) (lf 1237141) (lf 1237141)) (node (lf 106115691421857) (lf 7305577260705321746440) (lf 106115691421857) (lf 106115691421857)) (lf 24562753638) (lf 1144031962157006934)) (node (node (lf 2617548835) (lf 105558217130048) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 7305631306099873546252) (lf 14698504387) (lf 14698504387)) (lf 2089087) (lf 981870486714155036)) (node (node (lf 1044936280432214152) (lf 1144037459110920264) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 2040033) (lf 855785095410728998) (lf 2040033) (lf 2040033)) (lf 3408183) (lf 963864884029227052))) (node (node (node (lf 663585) (lf 9150539922645040398388) (lf 663585) (lf 663585)) (node (lf 12953526455) (lf 1103469878763061256) (lf 12953526455) (lf 12953526455)) (lf 6778560549) (lf 1026906486276390940)) (node (node (lf 120407194820755) (lf 9371954895824997842998) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 7231844327605877866504) (lf 14161584323) (lf 14161584323)) (lf 2023669) (lf 810733698726395932)) (node (node (lf 10773132750418740527108) (lf 1144019866924712000) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6510223433) (lf 828759098391920660) (lf 6510223433) (lf 6510223433)) (lf 17249018049) (lf 9371909845535072895004)) (node (node (lf 97318390292621) (lf 1117010363385823308) (lf 97318390292621) (lf 97318390292621)) (node (lf 999919527894007962) (lf 891817192172601406) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342663) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 1106053) (lf 8486466138791496826924) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1117012562409111628) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101304989) (lf 936856486981271620) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 5570207763) (lf 9150548929844295155764) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 1103496267042521096) (lf 12953526453) (lf 12953526453)) (lf 1099004218327990436) (lf 1026915282369413164)) (node (node (lf 1286173) (lf 9372062982216054931510) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 6493992579054663139336) (lf 14161633475) (lf 14161633475)) (lf 1859795) (lf 8043591149838238384156)) (node (node (lf 15369281699) (lf 8486457142587358347328) (lf 15369281699) (lf 15369281699)) (node (lf 6107603027) (lf 7305793440084505690132) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 9371927859933582409756))) (node (node (node (lf 4630683653) (lf 7822239241346715402292) (lf 4630683653) (lf 4630683653)) (node (lf 12953460911) (lf 8265123246295321624660) (lf 12953460911) (lf 12953460911)) (node (lf 122610245099727) (lf 8560181067388035842110) (lf 122610245099727) (lf 122610245099727)) (lf 3408225)) (node (node (lf 10537312403) (lf 100060658876470) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 1103489671985922086) (lf 12685058205) (lf 12685058205)) (lf 1108013067185963174) (lf 9060286522)) (node (node (lf 8117288054694580748428) (lf 116553870311482) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125358554259588) (lf 891813890416492552) (lf 125358554259588) (lf 125358554259588)) (lf 7986798679) (lf 85766739279900)) (node (node (lf 12282355879) (lf 9371981922920320254016) (lf 12282355879) (lf 12282355879)) (node (lf 186922681647124) (lf 7010483408616565243930) (lf 186922681647124) (lf 186922681647124)) (lf 3293463) (lf 9150395803058917769260))) (node (node (node (lf 1122437) (lf 1144013269854797876) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 9371927891819419615318) (lf 1482805) (lf 1482805)) (lf 193520556703776) (lf 3539315)) (node (node (lf 152837887811602) (lf 1026920777310076982) (lf 152837887811602) (lf 152837887811602)) (node (lf 1144019871287656622) (lf 5460866824533992112136) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16712016101) (lf 116557292929100)) (node (node (lf 6509830173) (lf 1035945568885194810) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 828743704692031500) (lf 57729259986953) (lf 57729259986953)) (lf 206716307161192) (lf 9371810766343270563868)) (node (node (lf 15637880997) (lf 1026938369496236104) (lf 15637880997) (lf 15637880997)) (node (lf 16577650887) (lf 1044936279357980704) (lf 16577650887) (lf 16577650887)) (lf 3162411) (lf 864785691287486508))) (node (node (node (lf 1433759) (lf 963869282075770932) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 8486529217773582450784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789635) (lf 3506559)) (node (node (lf 1515669) (lf 8412679167994082541622) (lf 1515669) (lf 1515669)) (node (lf 7121298999747529801888) (lf 7231799291609604079624) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17181769936) (lf 1035953267681312868)) (node (node (lf 11208532131) (lf 1026926274868215872) (lf 11208532131) (lf 11208532131)) (node (lf 5167996941) (lf 936849886958714892) (lf 5167996941) (lf 5167996941)) (lf 140204310257855) (lf 7896161312436369653788)) (node (node (lf 11745452195) (lf 1144050653250650184) (lf 11745452195) (lf 11745452195)) (node (lf 1558297154224275482) (lf 999900283486847014) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955) (lf 1144008871808401452)))) (node (node (node (node (lf 1597573) (lf 9371927868729675431980) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 1117015860944044108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332690034775) (lf 999907981276201030) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 12013756563) (lf 9150566944242804670516) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1103490769752735756) (lf 16711688377) (lf 16711688377)) (lf 57731273482311) (lf 98965375254580)) (node (node (lf 18143888187405) (lf 981890277923356730) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692867) (lf 6494001586253917896712) (lf 46734143692867) (lf 46734143692867)) (lf 2040053) (lf 9150395794262824747036)) (node (node (lf 12148056197) (lf 8412679173491640680512) (lf 12148056197) (lf 12148056197)) (node (lf 14698586323) (lf 8560226080294565445652) (lf 14698586323) (lf 14698586323)) (lf 3449251) (lf 9371954881531346681884))) (node (node (node (lf 11074117765) (lf 8486322028001467220020) (lf 11074117765) (lf 11074117765)) (node (lf 1581233) (lf 9371927890719907987540) (lf 1581233) (lf 1581233)) (lf 140202699612319) (lf 3539297)) (node (node (lf 117110136283283) (lf 1026920777309962294) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 134703329247300) (lf 35738356244535) (lf 35738356244535)) (lf 1108012517094375590) (lf 105562445021248)) (node (node (lf 8117414157133615890572) (lf 125351037075514) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468220762355195970) (lf 101164197462024) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 16712130791) (lf 1026906483658801180)) (node (node (lf 11879637157) (lf 119852807848008) (lf 11879637157) (lf 11879637157)) (node (lf 14295802005) (lf 828755800259641370) (lf 14295802005) (lf 14295802005)) (lf 3375389) (lf 819749695282135084))) (node (node (node (lf 1663115) (lf 8412580087702768582708) (lf 1663115) (lf 1663115)) (node (lf 169328347742228) (lf 9150611998930776129622) (lf 169328347742228) (lf 169328347742228)) (lf 123710025113761) (lf 3424633)) (node (node (lf 14429642899) (lf 1008906378532192310) (lf 14429642899) (lf 14429642899)) (node (lf 1144019320927797406) (lf 828739306377019400) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1851594) (lf 125353654517836)) (node (node (lf 106113677910173) (lf 1035951066443415610) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 828747003226963980) (lf 57729796874249) (lf 57729796874249)) (lf 2105589) (lf 1008892084880998428)) (node (node (lf 15637815433) (lf 1008926169741606984) (lf 15637815433) (lf 15637815433)) (node (lf 15101255893) (lf 7674737335355692335136) (lf 15101255893) (lf 15101255893)) (lf 3326251) (lf 8043645201829859950636))) (node (node (node (lf 106505) (lf 1035926877187440692) (lf 106505) (lf 106505)) (node (lf 9076653869361651925158) (lf 9372063005305799114848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1859747) (lf 85771235573788)) (node (node (lf 828750302433935496) (lf 8412697182392592056374) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9445602264933327044768) (lf 5903651732698609958920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140753059315888) (lf 1144040758250029158)) (node (node (lf 11476983971) (lf 954868679756578880) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 7231817312605183361044) (lf 14027448519) (lf 14027448519)) (lf 140754602934462) (lf 8486457122796149047324)) (node (node (lf 3020251173) (lf 1035944469373550668) (lf 3020251173) (lf 3020251173)) (node (lf 122610245066955) (lf 1044936280029069354) (lf 122610245066955) (lf 122610245066955)) (lf 3375425) (lf 1008900880974053420)))) (node (node (node (node (lf 1597579) (lf 9150611975841031946284) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 1144039658134208588) (lf 12819243183) (lf 12819243183)) (node (lf 1576312652513886294) (lf 999913478834339920) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3359067)) (node (node (lf 46732801122323) (lf 9150593965840568942644) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414164371814629418) (lf 134702523662358) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 57731273252903) (lf 1116991672963498036)) (node (node (lf 1279039888305586188) (lf 5100863546) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 828759097586614280) (lf 55531042086981) (lf 55531042086981)) (lf 2023543) (lf 819740898920677404)) (node (node (lf 125906229502117) (lf 9371927879724791709760) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134467) (lf 7674566193072293806102) (lf 14430134467) (lf 14430134467)) (lf 3260681) (lf 9371981903129110954012))) (node (node (node (lf 13221798021) (lf 98960878813236) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 8486529211176512684116) (lf 3557187603) (lf 3557187603)) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 14295408773) (lf 7822284278442500816950) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372719) (lf 16443179118) (lf 106115691372719) (lf 106115691372719)) (lf 66527500755017) (lf 116557292929096)) (node (node (lf 10671579287) (lf 981901273039798330) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575395639430) (lf 8560145008904202862600) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114783959) (lf 864776895194464284)) (node (node (lf 12416589991) (lf 136347495530568) (lf 12416589991) (lf 12416589991)) (node (lf 52232641470487) (lf 7674593220167616217120) (lf 52232641470487) (lf 52232641470487)) (lf 3522845) (lf 9371765739143089799212))) (node (node (node (lf 85771370446980) (lf 98961147363380) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424759972) (lf 8412724223781565628506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101206689) (lf 3539321)) (node (node (lf 118209782145171) (lf 1144014369366573110) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028256) (lf 6493920521460625080328) (lf 175926223028256) (lf 175926223028256)) (lf 827469) (lf 981902375839809622)) (node (node (lf 123708011454621) (lf 1117018059967332410) (lf 123708011454621) (lf 123708011454621)) (node (lf 181424519471170) (lf 828750301761896460) (lf 181424519471170) (lf 181424519471170)) (lf 2007229) (lf 1144000075715379228)) (node (node (lf 1044931881714614408) (lf 1026943867054456904) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 2040023) (lf 936849888569327652) (lf 2040023) (lf 2040023)) (lf 3506485) (lf 9371810775139363586092))) (node (node (node (lf 401417) (lf 8043735278220454035508) (lf 401417) (lf 401417)) (node (lf 106115288719541) (lf 9372063008604333998182) (lf 106115288719541) (lf 106115288719541)) (lf 6778806309) (lf 954848891969896476)) (node (node (lf 1270064574820999186) (lf 8412724203990356328502) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5033746499) (lf 6493974564656153624584) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 8412490002516081475612)) (node (node (lf 1351717) (lf 1026926274868248640) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 7231844334202947633172) (lf 14966972615) (lf 14966972615)) (lf 17249067233) (lf 8265105201110486532124)) (node (node (lf 3020201997) (lf 1008923970718318668) (lf 3020201997) (lf 3020201997)) (node (lf 999920078253867162) (lf 999900284157935664) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881) (lf 1144008871808434220)))) (node (node (node (node (lf 7158066364012550996100) (lf 819754092120686644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 8043744303011894837332) (lf 1450033) (lf 1450033)) (node (lf 123710025195679) (lf 7305793463174249873470) (lf 123710025195679) (lf 123710025195679)) (lf 3539291)) (node (node (lf 46732801122309) (lf 9371972909123995729972) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559221) (lf 1103490771094913056) (lf 12953559221) (lf 12953559221)) (lf 108203214755541699262988326) (lf 963870384875814966)) (node (node (lf 121506840682637) (lf 125351037042746) (lf 121506840682637) (lf 121506840682637)) (node (lf 116561454579844) (lf 7674638242969750470664) (lf 116561454579844) (lf 116561454579844)) (lf 8121147447) (lf 8264961085922410414108)) (node (node (lf 161631833481250) (lf 9371954901322555981888) (lf 161631833481250) (lf 161631833481250)) (node (lf 8043744303020015894674) (lf 1044936278686892054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162391) (lf 7822230229749414133804))) (node (node (node (lf 1368199) (lf 1008905279020417076) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 9372062998708729348180) (lf 12148170899) (lf 12148170899)) (lf 193520556818512) (lf 3359091)) (node (node (lf 117110136283269) (lf 9150449851752004452406) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200686117023) (lf 1103496271203270726) (lf 140200686117023) (lf 140200686117023)) (lf 15638257893) (lf 125353654517832)) (node (node (lf 14966841503) (lf 1144030862041055290) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 8191246156226359771144) (lf 57729259987013) (lf 57729259987013)) (lf 16577650871) (lf 8265006121918684200988)) (node (node (lf 12416589989) (lf 1026937269984591944) (lf 12416589989) (lf 12416589989)) (node (lf 14430134471) (lf 7305703374689027883040) (lf 14430134471) (lf 14430134471)) (lf 3309861) (lf 981879282807029804))) (node (node (node (lf 1433739) (lf 1008905279020531764) (lf 1433739) (lf 1433739)) (node (lf 9002857885867424645268) (lf 9150612001129799385178) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6913024067) (lf 3359103)) (node (node (lf 1319063) (lf 9150539923744552026166) (lf 1319063) (lf 1319063)) (node (lf 106115691323553) (lf 7674512142180183867400) (lf 106115691323553) (lf 106115691323553)) (lf 17248886993) (lf 1117012563684425818)) (node (node (lf 2885984291) (lf 954868679756546112) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 7674566187574735667212) (lf 981897982089117834) (lf 981897982089117834)) (lf 69826975227999) (lf 1008892084881031196)) (node (node (lf 1400875) (lf 1035953265466703944) (lf 1400875) (lf 1400875)) (node (lf 136354475983060) (lf 882806693175001126) (lf 136354475983060) (lf 136354475983060)) (lf 3424567) (lf 981879282807144492))) (node (node (node (lf 663601) (lf 9371900851529957670964) (lf 663601) (lf 663601)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (lf 13134550210374361710628) (lf 1116978478823964700)) (node (node (lf 711654513434574986) (lf 8486529194683838267446) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 7305631303900850290696) (lf 15235326147) (lf 15235326147)) (lf 2007267) (lf 7084360458003596869660)) (node (node (lf 10773348923200854310916) (lf 7896161332227578953792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206735) (lf 7231916391796985692180) (lf 15101206735) (lf 15101206735)) (lf 2105569) (lf 8265123215508996046876)) (node (node (lf 103915460059301) (lf 1144031961552699468) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101305051) (lf 936853188446388286) (lf 15101305051) (lf 15101305051)) (lf 3457353) (lf 8412670155297269645356))))) (node (node (node (node (node (lf 1138821) (lf 8265123224305089069100) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 1144034160575987788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832803997) (lf 1044942878038360132) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 1812127763) (lf 8265123228703135580212) (lf 1812127763) (lf 1812127763)) (node (lf 1515701) (lf 1103509461182251016) (lf 1515701) (lf 1515701)) (lf 1099005867796758692) (lf 1116987274648551468)) (node (node (lf 18143888236565) (lf 105557948629050) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 828752500516749320) (lf 15235375299) (lf 15235375299)) (lf 1859763) (lf 8264952078723155656732)) (node (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (node (lf 6107619411) (lf 8560172037099036901396) (lf 6107619411) (lf 6107619411)) (lf 3252619) (lf 8412724189696705167388))) (node (node (node (lf 9463472261) (lf 8043600170231632674868) (lf 9463472261) (lf 9463472261)) (node (lf 12953460909) (lf 8412697198885266473044) (lf 12953460909) (lf 12953460909)) (node (lf 140202699612375) (lf 8560226103384309628990) (lf 140202699612375) (lf 140202699612375)) (lf 3440993)) (node (node (lf 12147925139) (lf 954863182198292534) (lf 12147925139) (lf 12147925139)) (node (lf 12684992669) (lf 1103490771497566246) (lf 12684992669) (lf 12684992669)) (lf 1044962122311188646) (lf 126452897726522)) (node (node (lf 8117414157133615939732) (lf 117653516156986) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 936849886690279432) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 85767007715356)) (node (node (lf 15503646887) (lf 9372062987713613070400) (lf 15503646887) (lf 15503646887)) (node (lf 1531270608053633044) (lf 7231844337501482516506) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326231) (lf 819749694074175532))) (node (node (node (lf 1155211) (lf 864790089602433076) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 8412724221582542372950) (lf 169328347856932) (lf 169328347856932)) (lf 123710025212113) (lf 3252619)) (node (node (lf 1252047979033059346) (lf 1144014369366540342) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1144019871287656606) (lf 5534653800828964536328) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1908965) (lf 116557561364556)) (node (node (lf 53330676293661) (lf 1026940568519524410) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (lf 25233924214) (lf 85767007830044)) (node (node (lf 15637717129) (lf 1035945568885194824) (lf 15637717129) (lf 15637717129)) (node (lf 14430036119) (lf 7305793446681575456800) (lf 14430036119) (lf 14430036119)) (lf 3195179) (lf 864785691555921964))) (node (node (node (lf 1695903) (lf 981883680853688372) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 9150612004428334268512) (lf 105015777091763) (lf 105015777091763)) (lf 15369789603) (lf 3539327)) (node (node (lf 1319049) (lf 8486466144289054965814) (lf 1319049) (lf 1319049)) (node (lf 9445602264933595545776) (lf 7305586267904576503816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17181769904) (lf 1117018060974129252)) (node (node (lf 11476967587) (lf 1035933474257174592) (lf 11476967587) (lf 11476967587)) (node (lf 5436448837) (lf 999900281742016524) (lf 5436448837) (lf 5436448837)) (lf 140754603131102) (lf 8043735265026314502172)) (node (node (lf 783720904639398026) (lf 981901273039798348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1558297154224209946) (lf 1044936279760633894) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506491) (lf 954857684640301100)))) (node (node (node (node (lf 1204359) (lf 8412724198492798189612) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 1144037459110920268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 69825498701915) (lf 1044943977549987910) (lf 69825498701915) (lf 69825498701915)) (lf 3359063)) (node (node (lf 14161240211) (lf 9371927873127721943092) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 1103496267310956556) (lf 16711688377) (lf 16711688377)) (lf 57731273482279) (lf 981883683873701940)) (node (node (lf 1279039888305635348) (lf 1008911876090232890) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 828753600028393480) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 9371756723147742019612)) (node (node (lf 15369412773) (lf 8265123235300205346880) (lf 15369412773) (lf 15369412773)) (node (lf 14295916739) (lf 828747003898052630) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 8486529180390187106332))) (node (node (node (lf 13221601413) (lf 9150404814656219037748) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 8412724220483030745172) (lf 1466419) (lf 1466419)) (lf 140202699579599) (lf 3391845)) (node (node (lf 12147990677) (lf 1116992771199549494) (lf 12147990677) (lf 12147990677)) (node (lf 69823350956091) (lf 134703463465030) (lf 69823350956091) (lf 69823350956091)) (lf 1908841) (lf 954868683447631936)) (node (node (lf 10805829787) (lf 126450682921018) (lf 10805829787) (lf 10805829787)) (node (lf 118211393151171) (lf 7231979435594699227144) (lf 118211393151171) (lf 118211393151171)) (lf 16712130775) (lf 1035913683047759900)) (node (node (lf 12416508069) (lf 123151745384520) (lf 12416508069) (lf 12416508069)) (node (lf 9003002017000365523092) (lf 828752502127362080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391773) (lf 8043600165833586163756))) (node (node (node (lf 1155085) (lf 8486367063997741006900) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 9371972927815693402198) (lf 103915996995749) (lf 103915996995749)) (lf 15101305041) (lf 3449251)) (node (node (lf 12282224791) (lf 1026920777310109750) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 7305541231908302716936) (lf 1581121) (lf 1581121)) (lf 1851562) (lf 981901276328181844)) (node (node (lf 12953329823) (lf 1117015860944044090) (lf 12953329823) (lf 12953329823)) (node (lf 12101532530700077023300) (lf 7010456379322219577356) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2105565) (lf 1026906483658915868)) (node (node (lf 15637880969) (lf 1026940568519524424) (lf 15637880969) (lf 15637880969)) (node (lf 16711868629) (lf 8560181050895361425440) (lf 16711868629) (lf 16711868629)) (lf 3375413) (lf 8265006130714777223212))) (node (node (node (lf 270349) (lf 1116991671688069172) (lf 270349) (lf 270349)) (node (lf 9076653869361651925142) (lf 9150621013826612281444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 85770967253020)) (node (node (lf 1269787) (lf 8486484158687564480566) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 828747002958528520) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 974931) (lf 774704902646890524)) (node (node (lf 12013887651) (lf 963875879145537600) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 7305604288900155785236) (lf 14966989007) (lf 14966989007)) (lf 140204243140798) (lf 9150539909450900865052)) (node (node (lf 3020251149) (lf 1117009263874179148) (lf 3020251149) (lf 3020251149)) (node (lf 122610245001371) (lf 882806693846089776) (lf 122610245001371) (lf 122610245001371)) (lf 3408193) (lf 1026915279751970860)))) (node (node (node (node (lf 1335443) (lf 9371972904725949218860) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 1117019159478976588) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195735) (lf 1044949475108126800) (lf 123710025195735) (lf 123710025195735)) (lf 3391835)) (node (node (lf 29139004465157) (lf 9371954894725486215220) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371814629402) (lf 1103478676466827296) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029808365607) (lf 100064618414134)) (node (node (lf 103914654638235) (lf 117653516124218) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377182403) (lf 7010555456314998652936) (lf 125908377182403) (lf 125908377182403)) (lf 8523817079) (lf 819740899189112860)) (node (node (lf 125905692565637) (lf 8412724209487914467392) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 828753600967917590) (lf 14430134419) (lf 14430134419)) (lf 3178773) (lf 9372062967922403770396))) (node (node (node (lf 7231862348606289805445) (lf 98961147248692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 9150611997831264501844) (lf 3959873587) (lf 3959873587)) (lf 9371954918371161194654) (lf 3309935)) (node (node (lf 14295670933) (lf 8043645207327418089526) (lf 14295670933) (lf 14295670933)) (node (lf 106115691372703) (lf 1103490773510832196) (lf 106115691372703) (lf 106115691372703)) (lf 66527500738633) (lf 117656804573256)) (node (node (lf 12819095707) (lf 1008922871206674490) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442438) (lf 8560172030501967134728) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17114783927) (lf 864776895462899740)) (node (node (lf 11879637129) (lf 139646433067080) (lf 11879637129) (lf 11879637129)) (node (lf 52232641372183) (lf 828755800662294560) (lf 52232641372183) (lf 52232641372183)) (lf 3178789) (lf 864785690750566444))) (node (node (node (lf 94567463469188) (lf 954862082686779444) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759956) (lf 8486511200076538052698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 8043735279319965663286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926222913568) (lf 828743704423596040) (lf 175926222913568) (lf 175926222913568)) (lf 827437) (lf 1008923973335646294)) (node (node (lf 15101075617) (lf 1144039658134208570) (lf 15101075617) (lf 15101075617)) (node (lf 13893198019) (lf 7010483400919983849484) (lf 13893198019) (lf 13893198019)) (lf 1810621) (lf 954848888547278876)) (node (node (lf 1044936279761125512) (lf 1035951066443415624) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1843413) (lf 828755801064947750) (lf 1843413) (lf 1843413)) (lf 3522869) (lf 94563100852268))) (node (node (node (lf 663561) (lf 8265096207105371308084) (lf 663561) (lf 663561)) (node (lf 12416639157) (lf 1103458883646619656) (lf 12416639157) (lf 12416639157)) (lf 7047258181) (lf 954848892238331932)) (node (node (lf 120407194837147) (lf 8486511180285328752694) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 828750301493461000) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 8486276978811053899804)) (node (node (lf 55528894275619) (lf 1035933474257207360) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 17249067201) (lf 8412679153700431380508)) (node (node (lf 97318390292645) (lf 1026938369496236108) (lf 97318390292645) (lf 97318390292645)) (node (lf 999920078253801626) (lf 8191246178216592326704) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567) (lf 7896161321232462676012)))) (node (node (node (node (lf 1409359877) (lf 7084369478396991160372) (lf 1409359877) (lf 1409359877)) (node (lf 4362477613) (lf 8265105231896812109908) (lf 4362477613) (lf 4362477613)) (node (lf 140202833862871) (lf 7674728344649111994430) (lf 140202833862871) (lf 140202833862871)) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 9371981916323250487348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559213) (lf 1103509462792863776) (lf 12953559213) (lf 12953559213)) (lf 128108608643271) (lf 1008906381149601846)) (node (node (lf 103914386137229) (lf 126450682888250) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357547602052) (lf 8560081958509419560968) (lf 125357547602052) (lf 125357547602052)) (lf 8523800679) (lf 8412535038512355262492)) (node (node (lf 161635054706722) (lf 8486529200181396406336) (lf 161635054706722) (lf 161635054706722)) (node (lf 1744981) (lf 7305766419586253045782) (lf 1744981) (lf 1744981)) (lf 3211543) (lf 8043591158634331406380))) (node (node (node (lf 1630343) (lf 1026919677798334516) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 8265123247394833252438) (lf 12282388643) (lf 12282388643)) (lf 193520556818464) (lf 3391859)) (node (node (lf 7822230220957683957892) (lf 9371810780636921724982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200551833775) (lf 1103509465343000646) (lf 140200551833775) (lf 140200551833775)) (lf 16712016103) (lf 126452897726536)) (node (node (lf 8191210140627843104918) (lf 981902372551442490) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 8560289124092278980616) (lf 40136939708425) (lf 40136939708425)) (lf 9372063017957162926262) (lf 8412580074508629049372)) (node (node (lf 11879620745) (lf 1035944469373550664) (lf 11879620745) (lf 11879620745)) (node (lf 14430134423) (lf 855785095008075808) (lf 14430134423) (lf 14430134423)) (lf 3227943) (lf 1008900880973905964))) (node (node (node (lf 1302663) (lf 1026919677798449204) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 9371972930014716657754) (lf 1499191) (lf 1499191)) (lf 6913024035) (lf 3383707)) (node (node (lf 1237129) (lf 9371900852629469298742) (lf 1237129) (lf 1237129)) (node (lf 141300197744801) (lf 8559955857719852957704) (lf 141300197744801) (lf 141300197744801)) (lf 17248886961) (lf 1035951068658057312)) (node (node (lf 6644080675) (lf 963875879145504832) (lf 6644080675) (lf 6644080675)) (node (lf 5436448843) (lf 828753600296828940) (lf 5436448843) (lf 5436448843)) (lf 1720444884563640414) (lf 1026906483658948636)) (node (node (lf 163830185680930) (lf 1117018059967332424) (lf 163830185680930) (lf 163830185680930)) (node (lf 1794139) (lf 891813892429758502) (lf 1794139) (lf 1794139)) (lf 3522871) (lf 1008900880974020652))) (node (node (node (lf 1204243) (lf 8043744285419708792884) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 134702523547656) (lf 1515703) (lf 1515703)) (lf 128108474179749) (lf 94567060275244)) (node (node (lf 981871590655615114) (lf 9150611981338590085174) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624729795) (lf 7453205256490795139080) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 810733699665920028)) (node (node (lf 10773348927599370608644) (lf 8043735284817523802176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15034097870) (lf 891813891221798932) (lf 15034097870) (lf 15034097870)) (lf 2105537) (lf 8412697168098940895260)) (node (node (lf 95119232770189) (lf 1008926169741606988) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832853205) (lf 999903583229689918) (lf 14832853205) (lf 14832853205)) (lf 3195211) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 1204357) (lf 8412697176895033917484) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 1026943867054456908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008927827197329564) (lf 107764488454212) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473749)) (node (node (lf 10403094675) (lf 8412697181293080428596) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 134702523580428) (lf 16711622837) (lf 16711622837)) (lf 1892455) (lf 1116987274916986924)) (node (node (lf 18143888236557) (lf 105558217064506) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 7231862342004387381256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1728691) (lf 8412526031313100505116)) (node (node (lf 11611185285) (lf 9371900858127027437632) (lf 11611185285) (lf 11611185285)) (node (lf 5839151171) (lf 7674737328758622568468) (lf 5839151171) (lf 5839151171)) (lf 3260675) (lf 8486511165991677591580))) (node (node (node (lf 13221568645) (lf 8264961099116549947444) (lf 13221568645) (lf 13221568645)) (node (lf 1450157) (lf 8486484175180238897236) (lf 1450157) (lf 1450157)) (node (lf 122610245099679) (lf 891820485741428804) (lf 122610245099679) (lf 122610245099679)) (lf 3490145)) (node (node (lf 14295408787) (lf 981884780365168694) (lf 14295408787) (lf 14295408787)) (node (lf 864795044384964764) (lf 134701315375142) (lf 864795044384964764) (lf 864795044384964764)) (lf 9076843046387410583718) (lf 136348770959418)) (node (node (lf 8117414157133615939724) (lf 119852807847994) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47833655337027) (lf 999900281473581064) (lf 47833655337027) (lf 47833655337027)) (lf 7986667575) (lf 954848888547131420)) (node (node (lf 127005875298467) (lf 116553870311496) (lf 127005875298467) (lf 127005875298467)) (node (lf 186922681532436) (lf 7305631313796454940698) (lf 186922681532436) (lf 186922681532436)) (lf 3244315) (lf 7084369473998944649260))) (node (node (node (lf 1269899) (lf 7822284277342989189172) (lf 1269899) (lf 1269899)) (node (lf 169328347856916) (lf 9150593984532266614870) (lf 169328347856916) (lf 169328347856916)) (lf 15101321425) (lf 3375481)) (node (node (lf 152837888065559) (lf 954863182198439990) (lf 152837888065559) (lf 152837888065559)) (node (lf 1144019871287591070) (lf 5682227753418909384712) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16712016101) (lf 123154362794060)) (node (node (lf 6510092321) (lf 1117012562409111610) (lf 6510092321) (lf 6510092321)) (node (lf 44535120437257) (lf 7305577262904345001996) (lf 44535120437257) (lf 44535120437257)) (lf 25233924200) (lf 954848888547246108)) (node (node (lf 12416589961) (lf 1117010363385823304) (lf 12416589961) (lf 12416589961)) (node (lf 16577650839) (lf 7674728328156437577760) (lf 16577650839) (lf 16577650839)) (lf 3244331) (lf 7822284272944942678060))) (node (node (node (lf 1695919) (lf 1008905279020564532) (lf 1695919) (lf 1695919)) (node (lf 135802505339063) (lf 9371972933313251541088) (lf 135802505339063) (lf 135802505339063)) (lf 1892579) (lf 810733704162213916)) (node (node (lf 1515681) (lf 9371909859828724056118) (lf 1515681) (lf 1515681)) (node (lf 9445602264933595545760) (lf 7674521149379438624776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15570960560) (lf 1117018061242564708)) (node (node (lf 12013838499) (lf 1116998268757803072) (lf 12013838499) (lf 12013838499)) (node (lf 5436448781) (lf 1044936278015803404) (lf 5436448781) (lf 5436448781)) (lf 140754603131070) (lf 8265096193911231774748)) (node (node (lf 1417261) (lf 1008922871206674508) (lf 1417261) (lf 1417261)) (node (lf 1558295504352788506) (lf 7305793449980110340134) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522875) (lf 963864884029259820)))) (node (node (node (node (lf 1597575) (lf 9371954890327439704108) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 1035953265466703948) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701911) (lf 108864000081990) (lf 69825498701911) (lf 69825498701911)) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 8412724202890844700724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 1103509461450686476) (lf 2039993) (lf 2039993)) (lf 61029942616135) (lf 981883684142137396)) (node (node (lf 1279039888305635340) (lf 1026926274868150330) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 8560036922513145774088) (lf 55530505183301) (lf 55530505183301)) (lf 2007253) (lf 819740897981153308)) (node (node (lf 15369281669) (lf 8412697187890150195264) (lf 15369281669) (lf 15369281669)) (node (lf 14295916691) (lf 828750302432985110) (lf 14295916691) (lf 14295916691)) (lf 3547567) (lf 9150611967044938924060))) (node (node (node (lf 11074183301) (lf 9371765743541136310324) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 9150593983432754987092) (lf 3691421747) (lf 3691421747)) (lf 140202699579551) (lf 3457383)) (node (node (lf 14295474325) (lf 864791188845625398) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956087) (lf 134704134553680) (lf 69823350956087) (lf 69823350956087)) (lf 66527500755045) (lf 1035933476472012864)) (node (node (lf 12819112095) (lf 136347495530554) (lf 12819112095) (lf 12819112095)) (node (lf 963883583311200390) (lf 7305766411889671651336) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712130743) (lf 1116978477548388380)) (node (node (lf 11208532105) (lf 125351037075528) (lf 11208532105) (lf 11208532105)) (node (lf 1761367) (lf 7674584212968361459744) (lf 1761367) (lf 1761367)) (lf 3440925) (lf 8264961094718503436332))) (node (node (node (lf 95118293049477) (lf 9150449850652492824628) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996995733) (lf 9371981935014948159574) (lf 103915996995733) (lf 103915996995733)) (lf 123709890896033) (lf 3473785)) (node (node (lf 14429708439) (lf 1035927976699068470) (lf 14429708439) (lf 14429708439)) (node (lf 35738356162593) (lf 5682263782215928414216) (lf 35738356162593) (lf 35738356162593)) (lf 1654954) (lf 1026937272333533268)) (node (node (lf 12953329821) (lf 1144037459110920250) (lf 12953329821) (lf 12953329821)) (node (lf 12101532530700077006856) (lf 7231817308207136849932) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2105533) (lf 1035913683047874588)) (node (node (lf 828759099600830600) (lf 1117012562409111624) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1761493) (lf 8560226086891635212320) (lf 1761493) (lf 1761493)) (lf 3391797) (lf 8412580083304722071596))) (node (node (node (lf 401421) (lf 1144013269854945332) (lf 401421) (lf 401421)) (node (lf 9076626847213796245654) (lf 9371981942711529554020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047258211) (lf 85770967285788)) (node (node (lf 32437539397651) (lf 9150566945342316298294) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 6051252706886319079432) (lf 4765294659) (lf 4765294659)) (lf 974899) (lf 774704902915325980)) (node (node (lf 15235113123) (lf 981890277923455040) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 828750302298767380) (lf 13893198023) (lf 13893198023)) (lf 17249067257) (lf 9371900838335818137628)) (node (node (lf 3288703013) (lf 1144030862041055308) (lf 3288703013) (lf 3288703013)) (node (lf 120410684874907) (lf 891813893100847152) (lf 120410684874907) (lf 120410684874907)) (lf 3440961) (lf 1035922479140929580)))) (node (node (node (node (lf 1597587) (lf 9150620983040286703660) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 1144040757645852748) (lf 12819226795) (lf 12819226795)) (node (lf 123710025195727) (lf 114361558220880) (lf 123710025195727) (lf 123710025195727)) (lf 3440987)) (node (node (lf 46731190509573) (lf 8486529193584326639668) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414164371814563866) (lf 134702523744288) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 56631493189671) (lf 100064886882358)) (node (node (lf 103914386186389) (lf 119852807815226) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 7231916385199915925512) (lf 125908377182341) (lf 125908377182341)) (lf 8121147495) (lf 7822239228152575868956)) (node (node (lf 8412526040113556504708) (lf 8486511185782886891584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569923) (lf 936849887629803542) (lf 14698569923) (lf 14698569923)) (lf 3195157) (lf 810742495758942252))) (node (node (node (lf 1122439) (lf 954862082686664756) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 9371972926716181774420) (lf 12282405043) (lf 12282405043)) (lf 9371954918370892693662) (lf 3342703)) (node (node (lf 99516339626117) (lf 8265006136212335362102) (lf 99516339626117) (lf 99516339626117)) (node (lf 140200686117047) (lf 1103496271069052996) (lf 140200686117047) (lf 140200686117047)) (lf 15638257893) (lf 123154362794056)) (node (node (lf 14966579355) (lf 1026937269984591930) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 882780301137838088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577781975) (lf 7822284264148849655836)) (node (node (lf 15637815463) (lf 981901273039798344) (lf 15637815463) (lf 15637815463)) (node (lf 12618104422856248672326) (lf 828759099197227040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195173) (lf 94562832302124))) (node (node (node (lf 94568470126730) (lf 963869282075738164) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002839869819446395028) (lf 9150593986731289870426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1859683) (lf 3219847)) (node (node (lf 10134659209) (lf 8265096208204882935862) (lf 10134659209) (lf 10134659209)) (node (lf 106115691421881) (lf 7231790284410349322248) (lf 106115691421881) (lf 106115691421881)) (lf 630829) (lf 1035945571099918422)) (node (node (lf 1008911880453079196) (lf 1144050653250650170) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698537163) (lf 7231844329804901122060) (lf 14698537163) (lf 14698537163)) (lf 140753864720572) (lf 963856087936237596)) (node (node (lf 1044936280432230536) (lf 1117015860944044104) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 2040021) (lf 828759099599880230) (lf 2040021) (lf 2040021)) (lf 3359031) (lf 954857684640268332))) (node (node (node (lf 401441) (lf 8412670159695316156468) (lf 401441) (lf 401441)) (node (lf 12416639157) (lf 1103464381204840456) (lf 12416639157) (lf 12416639157)) (lf 7047258149) (lf 981870490002604060)) (node (node (lf 120407060603027) (lf 9150593966940080570422) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 7010483398720960593928) (lf 13624713411) (lf 13624713411)) (lf 1666396739890462770) (lf 6715425576528734748700)) (node (node (lf 55528894341157) (lf 1116998268757835840) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395977) (lf 828753600833699860) (lf 53331750395977) (lf 53331750395977)) (lf 2105593) (lf 8486466129995403804700)) (node (node (lf 103915728511147) (lf 1035945568885194828) (lf 103915728511147) (lf 103915728511147)) (node (lf 990912328639266970) (lf 882809992917844030) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260743) (lf 8043735273822407524396)))) (node (node (node (node (lf 1409392645) (lf 819754093060210740) (lf 1409392645) (lf 1409392645)) (node (lf 11879702701) (lf 8412679184486756958292) (lf 11879702701) (lf 11879702701)) (node (lf 140202833862863) (lf 8560172060188781084734) (lf 140202833862863) (lf 140202833862863)) (lf 3342687)) (node (node (lf 10182981046450943836164) (lf 9372062981116543303732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559197) (lf 1103489671851704356) (lf 12953559197) (lf 12953559197)) (lf 135805324288199) (lf 1026920779927552054)) (node (node (lf 121506572181645) (lf 136347495497786) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 855785093397463048) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800663) (lf 9371765730346996776988)) (node (node (lf 161635054829607) (lf 9150611986836148224064) (lf 161635054829607) (lf 161635054829607)) (node (lf 46734814781461) (lf 7674728322658879438870) (lf 46734814781461) (lf 46734814781461)) (lf 3227927) (lf 8264952087519248678956))) (node (node (node (lf 1122313) (lf 1035926877187293236) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8412697199984778100822) (lf 12282388627) (lf 12282388627)) (lf 1585320401457250336) (lf 3424627)) (node (node (lf 1237015) (lf 100060658991158) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 134703462858822) (lf 140200551833759) (lf 140200551833759)) (lf 1908967) (lf 136348502523976)) (node (node (lf 1318945) (lf 1008923970718318650) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 1044909887723470856) (lf 57729796874311) (lf 57729796874311)) (lf 2039929) (lf 8486367050803601473564)) (node (node (lf 15637815461) (lf 1117009263874179144) (lf 15637815461) (lf 15637815461)) (node (lf 14967038151) (lf 891813892027105312) (lf 14967038151) (lf 14967038151)) (lf 3260711) (lf 1026915279751823404))) (node (node (node (lf 1433735) (lf 1144013269854912564) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 9371981937213971415130) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 3408255)) (node (node (lf 1319061) (lf 8043744286519220420662) (lf 1319061) (lf 1319061)) (node (lf 106115557105825) (lf 5903633718300100444168) (lf 106115557105825) (lf 106115557105825)) (lf 15638077617) (lf 1117015861950873696)) (node (node (lf 2886000675) (lf 981890277923422272) (lf 2886000675) (lf 2886000675)) (node (lf 5167996997) (lf 828759097855049740) (lf 5167996997) (lf 5167996997)) (lf 1720444884563640382) (lf 1116978477548535836)) (node (node (lf 11745468587) (lf 1144039658134208584) (lf 11745468587) (lf 11745468587)) (node (lf 52232909905947) (lf 909828290939273254) (lf 52232909905947) (lf 52232909905947)) (lf 3359035) (lf 1026915279751938092))) (node (node (node (lf 1543675923) (lf 8412679166894570913844) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1103489669972656136) (lf 16711622839) (lf 16711622839)) (lf 1099005867797004484) (lf 94567060308012)) (node (node (lf 981870491076804746) (lf 9371972910223507357750) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 7674566185375712411656) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 810733699934355484)) (node (node (lf 11611185315) (lf 8265096213702441074752) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 936849887495585812) (lf 1728595) (lf 1728595)) (lf 17248821441) (lf 8486484144393913319452)) (node (node (lf 103915460059277) (lf 1026940568519524428) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832853149) (lf 1044939579503476798) (lf 14832853149) (lf 14832853149)) (lf 3293515) (lf 8043744281021662281772))))))
set_option maxRecDepth 524288 in
private def p23921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c414c4d4d844a0b926a5c145021d35262f18d478c9615126a2c38307cd339610b8ce49a8700b40294b6180ea01ac0398b609a8304c46854d3f88ce132a69ec403025504ce211839107e10226099808901f534ee04580fa9a73097c060408d81f603f404683f0824711ac0914d37880a155a180c5350ac90bfe18082ff0a11168e151825282f305e42dd85a285c3046c02942df85c20b7c2ab4d3586d60cc2699c60f0c2e0f82698c41f1a5f15cc2b24d2d87060f82695c4fd0a9134a611b82529993118423f4585893216146644d27804a014a270c4e10aad3496033837c9a4715d42b34d2182760b0268fc02900a53476152820a9a37084c09d8d0a8c6f056c0ee863702f5346623384d09a2f0bbc1954d1580660c6a689c46109a134162cb809e833f16840cf432f86e60cba66cc23105251976061849d000119661b5837c89b7136c2ab46578bca18641f0411f823e014a32ac2f50635193600c831c8c8b030c68280f28c8714cc2b246418232014231fc6110c7518e617d82f90a1110762b98533083a159231bc5b90b8d18d6313843a84e30e0c18683a084d309a428082708c53146c66c416985fa05a2307c64d0c7d17d6326860e8bb719342ed45ad8cb216b22dcc6450b71160632a85808be717d42f945e78bea179a2eac5f50ba916ce2fa85b28c4f18a431346198c521862308c6290c21182631486088b6318a42d8462f8c7218ba2fdc6390bf5161e32e85868bd317a431b461f8bd2187a30ec61d0c6916ee30e85ba8b07195c2c145b78cae16da27bc64309ed18ee32084f68b0f18ec27b40018b0e00022c1c583000116062c0800098cb01246324c5d8a16317262bc04918ad310e01e8c4286b7012c1ad4055808a0152240c50d0901095e288825684b3144412c41a9807606a20f2c04903c905ae024816a866300f419840d580720352029c04500a50146022805080af011402b44858a1a1212241c50d09050eb628783ac84ab144412a425b8a22096a129c51104a51526285854881f7011c07d40ff808e03fa199c03d06650cd601e8334865f00f41974c5585fa3152619c03b1865048e234801a8243048c2aa8120866f00f419b45c987220fda2d4c5710ad50bae2e485a885c70bac2a782e28b83103c3ff4589800216242e04d1180fe0302190c0190641343e064808e9a1b0db42744d0b86da01a2684c70f055e1c82683c22100d117f632b85fc8c7b196431e84f69a0b167c2d345f98bd217e2681ccf905a934061c2840b07c533fe2058a6699fb04d410982c699f70ab416846338cbe178632c85e08b9318cc2e44cf98c9617ba2c4c61d0b1116362c6860899ef317c21e4cf58a2a150a679c65f0c2b196430a4c8b8b3e171a2efcc8b0bbd192e326864a99e3184431486628c0719643014cef8462091a676c2d11927324c2ef4ceb995e0912674c51f081e1582673c2310489339609a82ca99c7194c61c4ce184560b9266fc24519bb17542fa86530a89336e11a82b10529196e32e865b195133661188cd7852a177c32e86470a8518c611886308b8719542e14631848a31fc14a45bd8cba177a2c2c5bd0b0a18c426c4cd580ca0b2a669c24519a332bc2a14cb19962150a667c4c909c9171632b85c4999b054c1764ccb808a009402846f58dea1c240bb878c9993057c0ce4cc780960da4034459f8c8a167a662c1b109c9166e32a859a8b7f0b6c16340fd808e03f22d0c5a10c6616fa2cbc6570b2d0b1611582ec8203011c08042c3858a018c16145dd8ae2159a2c7c58f0bb9330e1238c7f98fe177a660c3a3197f18242a2858d8b1a19422c8c591191932f628a8ca90b23164432d4cbb852a13d41f1436786ce10fa65cc0d104dd32de28b84b30a8132d6078810c99671824118858d0ba6091a654c5150ac1162e2a08c630c96162c2f78ca898e731cc2ef4cb1848e32be32485cf8cb2173a656c6490a89327e2888c9e9957192c2c585ef05a116462c886470a8932a61ba84e9194f086c1684ca587020e8a651c2a30aad32862918329076d327e11b8254993b142c2bb84c90a91326e32d85910b9a091a64cc4f5048d325e28a8544992b051421e4c938b2217aa648c6050745323e1c183e2991b14842b04c8b8b2217ac16945d78cba175a644c43b190f180c32c8622990b05141694c83870a0f8a2e8c5d105a6162c2f74c818cb631fe32e85cc98fb08bc123463f8c7e13da302c64d0c09184e309865d0b5531ee294856698f3180463bc65d0c2531d63098c738cba191a638c58b0bb6098a637c3b70c02183632e860c98db16bc635c64d0ba131a6111806898cf0a7c2ab4c65842e0792631c54118c310ec62fc64b0c9a189223fc50d08fd31762b7854898b70e041d04c59800e005c18d4c5782ca07ec0f24c4985fa312224fc29d0aad127631985a082d300f41b78331093a127c284416782ce05a42844c55807a0dbc1974c538a5214b42184c51826210ca627c40d087d313602e81569897018c0ab4c4980960dbc1ad4c478a2206342424c4580960bdc622443586d600f417a8330886310d40328430988b0da41ad4c4386d60cba620c2a50aad05ae0b581e48c5b19643164c3f8abe191c61ec65d0cb530ee28c85449873146c2a24c37871a0e3c00d4c35846a0aac1494c3382d608540d44c31881630be1c283e0985b0ddc615c3290699) (q (ReplayFast.packedGroup 6 0x33d208ec0030239390628d86cf99a231f2361c00f0006143c286831e8d631ac4361830f0d9d38fe66e8cee978f2f041a08bbe978b2f141a08bc69c7b003c001831a9c772ca419d8b209c6719242e78c7c971300f401b8ad906962e2457586d89c13375426d4df9801e000c1ea831a98cf15042c38646967f119c2554ad3806e137c03b8ad2966f2cfc19d8b3698bb117c24046e3896612d437144a98b9e092a252c4a909fa1292614cc2906920cf46064c2998020d0c6024bfd98122fa619e8c02974f01841be411d823a0142270c4db09c2075a5a8cb51174e04245ac4b51821604145a84b3d8a8e163462d4b3b8ae2155a575c00f0006131418e4ae98a2a1572572c57d18cd1b962988e328d2333dc2a346858d0a1a440bb86e4959f173c1224ac99bf2151a563c6eb15a22b0c0838ace8dd71bac564810915d51bae0858105158d1abe36b8b228517132414546a5807a00dc591833f16511a8601e803715ba0cfc56c46998af238ea310c03d007200dc574833f15c90a2e147828b0aee1a92145c28b00c2017c02e828f0af238ec16486c10d2a1aa415783d3086e2ff22bcc52918b90a2e14585790c4213242a4852b0d321a8435e8e3f00761abc5f146d9807a1b641a0834717051b6601e803715b20ce456b46d786820d1c60046af89263062350c03d006e1a84614834b16751a9631080370a921a6471f86a186820cfc59e469980c201742968529086d1886264828f07a60f5c34d8e3b0dae188434c86a08c431a6c36b8e3b00ba01841e9843700be38fc35282c917fa1abc36c85250652188236cc6c1055e1aa2357c6af055e1baa36bc52b1b3d1a9602e869b00c20f4c21b8e3f1c12144c2958e3d17fa188436b83290dd60ac435246d780ba1a6c03083d3086e2ff436082b10d45188602e8061086e00ec36c86d50dae10ec3108c3d0aba12642478be89c7b0aa47208e4306521b6471e86d49c871bac71e86dc9c831b0471e86b69c7f00f46054e3d8a2618d62b086350cc538ee02f805d007600e4134852f1c120b1a71cc2af191a0b4471bc5f30cc938d62e782469c6700f401d84a88d3b0ffc2ab469b851e38d234cc6950d3a1a6c71986989c6b14a42648c5c8c7f148c31f8ca09c670e04650843b0c1a1882718c03b00720adc134419d82b20672717c5710ac938b617b835a8c3b14d42b345ff86a6136430e85fe9c570c142844645810a04143224e299ab2151a08bc1171b35195e23384ef09da34fc266835103b6195c1494e2781da0a52309c3e30c26043a712c5310ac9388e28b85409c430e2470fc53b0a1138762bf849e9bdb13b42778dec9c37100c22a4db784ee36da6f0c535056e378270cc39107e2365c1e44e17825e370a70ac48108fe00cc6c94e13881a0f82708c2af05a5303e02580491a31301e6038b2b067a303a707c40f17f938365868bdb067a2f72705c52b1c1315e42a44e078d0601140248225030a081a702c18504b5380e025804909fa1342700c5310bb91b2e2f182948d071b2c3414dff82aa0bb231dc63b0c120e82365c4d70d9537f602580491a2537ee0c684809bf319242e78cee8d071a0402580490d0537de66e82468d07134c68986829be70a7c02280471be537d632485cf19cd37ce2018153024d1b2e025804909aa1b2a6f8c3830745379e025804707fa379a6f7c5d30c1232926f6c3a31bd7091c6f4c5d50c15379e1c583f69bcb0f8c6f1c4090ac937862ba8568969b0a845a64b71853a01140248b708d97344c3654c71809601242674b71844a08225a6c18504152d165a28b4c96ab146c6f04b45968a2dc40848b54974731c43304b4d969a2e8a6efcddf04c5378613185451bbf163c3294d778a2235da6eec40d07c5376e30786609b4f0a746d34b698aaa0bb25a6cb6902162d325a2c105020e2d126ecc02d00a905b60b6816f0a11375e30a86230879375602a82a500a5374e22484369ba301bc03b8ac89b9f02c412d41f983f201526e6c51d0abd372e09880689b93083c0fa86c982ca079216dc12f04260b6c160401f96ce007c5c0465b8cb6191a358cdc90d620c443644dc986260c3435c4dc79ab230e2679ccf307c517a62f485ca9b8b084c1604dc38092085c0344dc18bda0b4a6dfc033003536f60ad81e903b936ee1df8db986e60cd26cbc36f1b2d36de11b82a304a936d609a8db3842e0b026d8cc6b0bdd164615885909b5f103c6d6cce91b5710f46d4c6270cc5369e11282ec9b4b02b412a4da3830a094a141c0b5050609526d0c4010aad367e2bb85489b3b0e441f94d9b810e03ea6ccc309074136562858d949b2f0bf41984323898e120218cc31900160c8a6cac5770aad364e17b831a9b23130c6a84d8f881a10f26c6c4f10741362e1c08603074136261c583ac9b0f0a0c12d4d8581a2360e29d83c89b0314ec1364d7f8afa08ac2724d7d84560b8a6bdc40f087935e611782af04c50be6281848108fe00cc17c831a9aef0a6c2ab4d75846e095a6b9c29b04a935c62f18c6b19dd35be29d80d104d935b620483f29ad715ec2ab4d6988c2132a1f2c40d07c9359e1c18c919922185a162c57d058935962be85569ac7188c31286030c960e8c27685449ac31194231801a9abf13bc2a24d5d87160fc26adc21f00d1356667c82d29aaf192c61c4d5585520b4a6a9c5bd0b55354623084809a9f) (ReplayFast.packedGroup 6 0x2b6e28c8cc095b338cc61c4ad5828a371a569c22909312b4628a8d48959709ec1344ac5855a18c253bc00f0d111bc60c484848dd7062424046e181321b82371c00f0cd91b865be83a68dbf003c35946dd828a043236ac4c509011b1e09681568c6718cc2af46c3898a1212358cc990745164629085908ac714642b146a58a1e3882342c1311ba519ce1518da48cdf15f46d3428385360a0a320c2af191916ee2ba85ba8c4302b46db45fd8ae2389208fc029023d08562b78c7a82d708540b545bb856e18722ccc5331a451616283826e8b0704fc220456387020ee226dc5230a32147c539445190ba26ec04c874c87df05640cd43a98dde1bcc18986f086030e2c1f942ef85ea310a170c2c706020b0216bc403054a35aa0b1c163035108062578c66801f00e401b800f0402136c17082d705de039c56f42ef807201841a0837d01ce2e4a16bc071006e003c01c82e109b62e9c16b8ae715d61882170c00f09b60bbc1d4833d08a600e40388b9105c201ac5a443a985de00e401b800f14ee17f42cc8ac5007200dc00782ef08a601b456f42ef89b6003c6fc82d780722b6c19e8341173d099e1c183a084cb180c3118442833b0ea4328411d9956151a007c11d0ac608040738037001e000c727831b063a0f541e7819d15fe099403b8b1a84cb000c08e800f063a118410081c915a5067626d819d06f21b1a0cec03d00760ddc36a83290dba12dc252411d8ac6080408e84db00c206742c2845106fa039c2c182ef07aa099c35882650a1a17f2132c0031baa0992133c0370cdd0996030800f06b60b5c2a986b10b76118456583ef04ce09942844583806e000c53c8af30b0637546e8458380c22b72177c64105de160a320c0370ce5114626d8563033a0804073811d006e114432082f30b0619ce57c866f80ee2c5a2c1c07f007600dc011833b0cde2bc45808af71a7216742c1815903862bba337c33b004601fc01d803700ee2c545858b1d1a7216742c1815903862c0a320c03715fa01dc58c44518402114416b827d159516ee04880370dd60484339830d0cdd11462b1858500c20df4226845107aa155c01b850d0d6229fa2ccc0031ba9161626d8563006e06745bd820101ce01dc5c144998afa13a20cec5630402136c08e803703922cdc01d803d094a0a3c01b807f0076089c0dd8285090a16145878b3516121264177802302b216240ce4585806e0cec3718685160d158e10080e709b60cf41a1856300e216141708bc900e607245dc45858ac6393c03884db067a0804073806b16ad0b8636182e08ac7136c08e820101ce01c419e8341068601fc01e8bc5179e158c0358b5a8ac7158c0e18bae8ac700ec5d9801d02b2166223ec54707063922224c13f08850ea6313844285bf34142ce4201806e080408e803915c201fc56c8b2509b60ce4590807b162611242ce859715aa1a9453e800f00060c6c18e839d075211f416f8b050042027c08183d51899112656a8201006e136c56c8b25067e047401c8ae100fe00ec586803d1a722c7c36c8b2708920de414586df0cb61b842b18b2b09322cfc36e42e180c2000c1be8dd50af616142ab420189b601841a0834300e2080460a8ad717850806038807300d6136c1a0833d04022fc45f68b5f05c22eda100c4df00e201ac26d8341007a000c5fe8aaf16c62f1c72684dd0aae08043204599801e000c18e805515a211b40f385990b7605ea56ccad915ab00dc08e8091007203aa36cc3b50185136e01e8ad509b61b6456c807518112b660308ad788a60df2568c00f0006014c18d810315a10b86361800305c2382256ac0e70db12b4e0dd848095370d2455a46d989b600f436c8bbf15a62eec56a8ad904022b5c01e8a9b00c20d2c5e58add8bfa0df256cc00300a92b5e0e48bcc95ab00f40358b5895a701cc26d4ad1873a027a566c2ad0cb52b2e02f805d05811b6603884da8bfb113457144db807a00dc0018a811646039c57d84db00f22ce4226806d159a37545714585801e000c200831a89b701841be8037007a2ce459180e700f22bea08ec03d006e17f45bc86d9023a2b6401b8ad709b600dc19d8adc89b700dc07380e315a62b4208ec6d916f217f401e803b006e000c53e8ad516462c3471d84df180e2c4c0378acb023e136c08e858503fe2c4236ccb790bfa00f401b86d916462c8419c8b248db317f45bc86d8970700f401b8af915fe0ce457d4b7b962e0ce458d4ad981c62b62571c4510aad1b6607186d895b700e401b8ae306722b9a36cc0370db22b6a56ec0e315b92b5e0718ad696f32de45bd8b8308a601c401e8b7501c62efa5c1c06106fa2dee5bd834716f200f460480e3170d2dee01e85fd16f230040718b8296f30d0419e85fd007a2de45fe8c2909be01cc5f64b798bfa0cf41a180e3170a07240398b7a8d43104c30f85a48bfb0184007800316f20c6c1d58aeb0d420d041a185fd17151a8601b800f00060c6c1d580610d422b6c2fec3d506f90d4e2fe835296f300f47278b7917122e1a5bcc0e316f116362c685469c9f37e45d34b79801e000c5bc831a96fb182c2ea824a96f3393c01b803d07562b545be83431702137c0398b789c9f00f401b8e3d07562b545be834116fd3936007800307520c6a725c5070a020f22724c58d0741391e0a284429c8b2aec1a38ab49c87076c61a465b8cb6))) (q (q (ReplayFast.packedGroup 6 0x14e425348c9975e1a523d6c7ad09ae2322729c405015e397a50ece53143a295a743cef51349293e29d8e868147028c68744db89b6293a78ec4151b393c6e44e84b310bd3c661948a509e2f07a41684e73827e39ca78ac4ef0ac13c4e0f48cd89dff2c9c0ed84cc9df735a477c8efb02ca3bfa788c16b0a6d3c0e0258f029e1f153c27247a5855e0ab43d24f0d855a0a5270fcec71c3d3c2e1b684368a6f129429b8c549d8b03dc7624e1f8722387a107c20f09993c266e484cc9e0f083c0f24f05806611fa781c2f700353c06204865a9dff019c0f24efd80fe030a77dc30506b50c0e181835a9df3118426645d18ba209121efc5e10c7a0f7c14a4e659cca0fda77bc373066135e62908d789deb255c15589029de70ab41694c819902339a778c3591ad13abe69a84e69bf33abc6fc8a289ddf03d41f94ddf8a2a377c64b4ed38a723b1c284426b9da609aa776c2ad11413bae4c282ad12712c8e19f834b16452bfe29d8afe9cdf03dc7374ee9890214141294ee78152006a772c2390476006a763c23d1dc90f1e01d805f1d8d0ef61e383bd0a11032e06580ea9dcb08fc00d4ee386da0df261fc515187d3b8627683a084d7244415888ba827309bc09c826a9dbf0ddc2214a1d881e290250dca1b143904e610b8139058d052629d8395047e1422094c12b025205240804cb98a7632e276ec0d104d13b6e056825a9db336141ed4633855a18cc14b4ed7855a0a4a50eca1d0822288a76ac909056222ca769c2af055a22b2768c5db0cc13b3e09782c69d9b0ffc1f84b2799ce0ab45934ecb9bea33d2764c40d19113b1e01c805d058e09a2762c39907e5293e28b8a4e9d87100c70e45378a6e128a760c00f0cf93afe0d0826e9d7b0bd41994ebb9cc61502162c281058935de2bf8d769d733a8c1294eb7855e0b4275ac313062226ca759c41f0ad53ac626a87a29d5f0e0c1c28a209d5b13544044eab89a61fa2754c4d310c91e6e26a879a9d4f134c3f94ea58c0632ba670c57d19c12e1e6748b870cc13a8e0c0818b00353a8614482c49cf714ec73d4e9f8ae217f42728d1b09c532b628d8cac9bd337a41d24e859d0a1732679c51f070a104467985608a4f08bc293860e9d3b03b40924dab9b5615822e0c40d0b813a6e3208c8118bd3a6618882669d2f36c41234e9586e210ca749c28f0af13a4614385789d1f102c21e4c3f987e1512746c06506f93a2e2ba8599086615aa744c5310acd32be3118cae9d0f0e4c2844e8598ee0f8a644c30d06ee32241334caf881e32ba741c28f0a913a0628e89c49cff0c3462d4e7d86ea102421d4e7b84fa32e273cc3e31cef10242b44cbf8a3632fa73ac4090bf939ce07681209ce30c3465fccbf04cd318663085449cdf01540944e6d8012006418d4ddd87063772735c4c5031e1212734c22f0a360982733ca57070628ba732c371086d398e28a851b0a2e2402730c0af0759397e02380450251397628a8df69cb714e40d2845f0976128a574c41115d139660b98cd2898313042a44e0b8982382a660c56f1981395e11081ce971310345c44e55855e33a2729c411081a291a728c37708752bee0a28afa9c9f10445224e4d99ee1512232c46503061202587c45f161d392628a8517142d38ee2778b129c670f3c5254e2b828a3842710c3fd071600cc01783ac995732ac2a14e1398c233d2704c4d310c137e61c08a40995f32bc21d4deb86220e826e9c033063d32b6117863d19592c460a28b109ba313e427d84a09b6f37ac1d34dad845e14942c34da589aa1f1a580c6270c22182428f8b008beb147c20786410cbe198433186030bea189c580c381081e2c026a4c45702e6120258ac381162a31f269cc177175f2ebc61c4cdf845e337a682c5771a09348e11584989a0b14bc2648d0384fe1522660c5290ac91ff663387fc995f0dd42714c9986ea13a263dc02b00a131d62568d7e98cf05dc62fc22f048931361818e2a985315dc26184e2980f15240d984e497fb086c1ba84ea97db00ac0294bc9845e2f225e7c21b04092f362578e229797026458bcded162d2c461578b1084cb0c341bb8265074d2c0e04c8ded16052f260b98244978f0764693820c860b0c1417b84c508fd2b7622f8adc978b0da42744bbb81322ee664c83a4960f12f45834bb7844e13aa5d9c31318b52ebe1178cea974f33bc123822f11552e7e29b84aa95cf0a745734b9381e21d32581cb030a892e4603282c8971710f462f85409713103c51f4b878a2a351a5c2c2ab1b8d2e0e00786c096fb003c35f46a9801e1aa25bdc14516f30abc6e34b63826a0b1a5afc22f04912d6e681854496b3089c1064b49829201a259fc0ed02511576331855c967315cc7124b379ab613a259ac5750ac92cae04c8b1a964f31fc66c4b1d855a33d46398cd8963733bc6578cf4963304141694b178a8a1ac632485cf0c061ac258acde907452c4e67585469623174463e4b0f897611fa585c14502252c2626386f0960f14ac2504a1b881a103c50d4b05844e13a2581c4a90c912c061d083b7067210ea57fc3950a112bf61c18e1318f20e8257dc2d519f2150a570c38115c12be663a854295b70e0456d4af78886317c2a34af39a9e31fc6734af1855a254a577c40f055a05146d64aeb81323292573c22504192b8e2f68c8495c3026456d4adf99f2321256ec4bb0901) (ReplayFast.packedGroup 6 0x3a941d0452f8aee14ba7eec57709c53f6e1ec83d308613f6670a83189faf36a46274fd5834a075a7e9c09902253f4661c8c7318692d36022804916993ce62018f389a3b01140248d1c9f9f00140088fce969f2d3c3204fcf844e065a7e6c5031f593f2e0258049008e0fe428184d09f93089c2724f3384623cca5a8c5cf18bd2d1e5a88b469f8f0a746a644a18a62119c2504d9f851e367a7e2c39107f13f0e0d28227097e09f40e84fc1830a3b6a7dfc05304153ef6150818504093eee21286429f730ab47bb8ef29f6b2a147da8ac09f6f2dc43414fb586822af2567c62d159e13cc23d416182b205841224cd18a36334462f49b9990a33e45e6474b937202643a54fb388b236b27d8c1551d413ebe28d8d58885b10b47174fad8092012c2684fab89a626ca614c4d3142915be26988d0842b130c2b78c29042a13927d4cbe51736097c5ff4fa7855630d41688bcf83b62f3a7a1c2171a4134de28782a51a6d0ade2ba829d056e3532326c0090c99340e078863095ff2bfc00d44b78ae212dc7a184e28a5f14bc6814fa58a6610bc2b44fa38a62128a7d0c40307fe27f27a8c50f1ea108566608d1b0429318e28c840b18c53e7e01280549a5300ac02a4c6f98b60e046374ced856208d41494bd988ce13325a5cbd91f3e2d2a13ac2751a512f660858b4a974b2fe42498bd896db0dac19a4b57986a0aac6764b5384f206940e84b4f9c6e3842084cb4f021204145ab4b4f969e042c5d24b47968e2dd40838b6c96972d4c0828b4a9f3f04245d046878dce1a1c0bb86929f3b004c18e4085810a030a7cdc461041e342a7ccc29f024d05b60b681e49afb09e46be42fb85f60c727cbc16d18c93e5607d8ecd800e3b327a0c23505293b3600b831c9bf72f7412f8bf88e931d4c3a5840d0e910dbe22f84b909010cde1b782fd066d337e14e822504092c0614e86818512338233fc3fb08320fca32ac0f10fd1157605a825a891312243f8855d0fce14646fd8799095a1f5425a84b30fda1fbc22f8add02e6337c76687aa864300cc19081968c7f053c14f8ea08abb37ec3cc84890fe21f5425a87ed0d0219fc25684b30fde3d043f9851515ba05cc5878cdf0f560f3c32a4489851e12241eb87e4891312241ec87ea891312b42bb85490a5a1f9c1c08dfb0f3214bc3d5822f0a561fbc28985790fe6103c3ea863f160212242ae4dfb9bf61fc42bb84ad1bf61fc469587ed050e152429587ef09621f52695c287031a3e54129854f1a5612027cac5050901311e1428c469f273b9400d80a504a937ee6fd8f930fdd37ee2568dfb0fda12d43ea4f9389661f52623c18d08ca311c240825705f600c4052801a9bb7376c2b04bfd8c460b545fe84429f2314cc2b284251f1f0dc41ad4f8d88ce128a7c5c1db19b13e265e284ca9f0f053415a82e284e70a6c1394f858afa08ac26284e49f070d641f84f81898a35427bfc4ad1aa109ce1398d289efb0a74114857d05d12e8e0198f028b7f14845d18c8c825b04b407d432b825e16fa16ec2f3065505be0f2816f09950b6616e82d90aad3dee2238ee29ef30da4029800b06b53dde7b485ec86030ff41804e779cee10f27bac29f0a1e34da0e9c51b03a6337a7b5cdef19dd3d861548e769eb7102421e4cf799ee30ea5ccc5710ad12e0e28c8e3e80c33d847ad8061170609f47b54b839eb63d8403086b71876191c61e8b831caa0a2435440618d6e30ec3238c3d001e018402e84371eea2e643604f758d6e003c3608c3b0c8e30f4007803b007233a415482690d292e6601d840f173233a27adcb7d0d6e3d6c1454b9997322f8a72ec2311cb93dce2f085ed1de53dc61558f6283a705cc0e94e27846a389a220c6530be61944313814708823dbe03d82d49edb13340ed8d4e9ed7003c34a4f698bc23d8a7b3c0f11a013d9604c8c7c9ec708c414a4f61801e1ad27afc381076d2e6601c825f17313d760768cda9eb7003c35a840f0d813d6611281ce9eaf02641d346b7801e1ada7aac03b0072141427e826e9ea708c42c34f5187fa155a7a7c5710c393d360b981db04093d2e2be822909c93d26029820c9e8f0a8411b858984ee09521f7c1590b120fba76dc2a31db50b1614d82c49e3b0fec78e4ec587fe3b1279ac57307f63cd26d1c2a11b453d161c280f107c53d0e2fe8e01096e346c2724f419d3e380279fc09919dd3cf615085569e7731a42744c6d98da33ba6accd590a853ce62b985569e6f0aec15c80689e6b106422a4f339d2e3bca6fdc45f1bf53cc62068c8c875713340b584aa81c713141d582a3031a3ba4240850501c60962796c04700960fda57fcec715fd3cae064826e9df70ab42e843ab898a0eac0c48d509d9b14e40d284a2862b118c18a847e9cdf03940954e6b87fe3b32572c4850902118c18d43ab9e561314787850d1e5210145728e5307550c5e18b8e6a87571014262846108fe120418a831702e6060c77d8f2d00360eac737426d8a0a13f41364f2f834205c2795c22104563ca4262846108fe120418b8dd902e6060c77d8d6906ae3cac796ca770d52003c5c18eff0d453cae6f384051e0601a41d58ec501ee04c40904f29898a3c8a793c26f04da068c1634f25853e054c69e4f2388c23c8670a8d688cab131456e845f034a397c0c786549e3f04ec1634ecd9d9a0fdc099813700d13bd61b4837c9cbf)) (q (ReplayFast.packedGroup 6 0x32f42a284090c9236742f08f5c8e5f31b4086426b853a0a841528265079e190411883d30e5e269445d8fe704d6330c2048c5899870a741e782a505423f9c45d82310aaa36740768cc31e811cbe14e82a1054a09941e786410aaa0e443978711179622ca397c51b0a8a38fc3248647203e178461e82b119b635b464646418c822424418872101320f4c58b89108c830f4432088430df220ec40d82af028a371c1e988408c830f4c320872f01321c92397cb17129a1cbc4ab46418c822292397ce3d045e14845888df70e5d38f64528b171159326e398893b1796255a320c93b12721c9c5bd89348b7f0aac11a85bf0c81316664d8c8c84cb0f3c1328c590de313143784c5984ca0e44152855518b239b471e813717463e027f6c1051de5397618483a68c6b0ab465e42eb88c2405a132c3d1079e134c1ee82a505420a742aa854f07a640d47dd826508a218d456f82eb0f1e026451a4adf8e7a02644c042eb89a60bac3b48a370f6a28b456f8c9685d708c4269809901261e4464b82ad201e192432985e10be60bac67d463589a6226c383888f10ee212c44c814506ee0c341568515088618d431184090bc2180c6ce83a101da13d4786426589a60a94150829d1fda3974383888f10ee212c42e814504c9397614e82a1054a134c81a8e5d0f1e28d4532899f13ba051481ec30d06ee110c81dcc871ead0f061e080891b3940e651b87c197961e423d9c7b30f8135b60768d6ca06f0ab47b1436786ce044a81ac83d126e1cac5e58952826f04dc1fb408b811603fa1dbc38508220eda804c2b119d140061588c8c9fc7141426548e78a3614544734a6193f6134c52640b3943a2982053c0a70166006a7e0c4c920111b963728e0085ff13ec17f46398afa40021b9c3730c7111162228ee29f4712f47f14f87850a3f0215bc279056d0cae2338fa28427084c1954e9f84f63e1a26dc53f09b535761fe8d5c885b14cc2164d2b898e34aa372c6e51d3d136e28a84da9d2b0dac56b46a18d423bf20b1c16303ad0fb61f68e94a0670534171402d805a0bdc18e458589fe1612357c6af18110bfe27e850505fd40c67798cf9192d40be2078634a05b0ab46d74da9881e39546d48c94a05719242f08f40840308d41005029885238ba813c0bf079140961528d94969f05145a7458395a63df41ba85829c6f147c1568cfb1c6e158274ec0911d39386e0a88e1aa0470aa4714502185563d040828dc696b3143c5ac4d4d853a15f46a6410d8132043280fc98701321d0a80cc42b20320fd41f8813509fe15b280ec0690852406e04690198a9a36fa046c08d07e939ae735835700d23bbe2138eee823f0614150825b041a047c79e5017898a1baa0e8c19904360742124c231049140560e7821903510d961c2835d06ca0f8463c8c5a8b3316642669013855223c26dec2350c790bae66c8f0d05d636f2808c457099916fe2df865f0cca173c2f085f319de3bcc3228f0ca01f37d464b500d855a33a2805c12309a140262bb8fc8997712bc28b8cd287f304b41fc4ca99952215632f85e10c2a32ea09bc0fb01fe04dc1f8431390a60c4c42a4ee19dc21512803c2ab056225a2093c36906b500a60938029024940160d08cb8a00709f40d182b31db9400614e8f5085ff0bfc1994fff879e27ea76dc5330bb9240e13589029cb7135c26988069013280c26b88089baf10346eb83e29c7728745354da188363bba6c3c2851db52d662bd8da094bf061c5ac4a558536361a13bc23704ee02c412b49fd846e09dc6b746d384fa3b7220fc41f0a2e295428d88e91cb61b4c52948f183b60a4a369c41f09a627f2368ca3f09aa1ffa20fc8f1083a146428d88df0a2615cc2b3856508421b4c368841f057a01a2521c2a5024923c628a8a43111a3ffc52e851714be146c47889d1096a38ec0b981771f86202a521c5150a2e297c28d88f10a32290c0d28ffc9fff145428d88f10a2e396c52f4ffd846e09dc65c4ffb8542061413a4dcb80960dc46e54e95826e3a5217dcd6905f6132a7fcc4c5188d0e9e04c8cb3074d3cf62888f3c9fef134c4a44e6199da336c0ee82eb85d603ca5a0c4051cc110de09d84369587062456e43ef80fe097c1f742e9853e0ba2074c0e916822b0a79dc57d1e752d0e13e82e2968301c45a080e716853fd622384329b7f15940cfc4fd0995031e12f819f018d18e61df86848bd318e46df44d983ba17a426c40e981d22d0a6b8cd711ec53fce1528c649fe315c40348d0d1c5d3fbe269886e9d4f13547534fed913628dc58b8a709f7b089c7de47d395e2267a3dac981055a24da3d2c7a50f6a13543e0c8ff13420aac4aa47b589aa1ece3d388b90562243a3d3c2af055a22aa1e1c3c3077614223d2c7a50f4e1ed415887d28f4b1e943d982ab0f81058e0b181d89d0f09ac7434feb987223fa7f4c8b7056224327f3c9850e8202644274fcf89a61fc26c0cec71b013bbe1ff8eee96df15c47d24abf96962dba553c03101792a967e7820a891f123c2488493157d123e553848f15493ed67da833f06962a027f1c52b1f19113e227837c9fbb05bc2674c91870632441f04e93855a0abc4544d9f9b3e3f7474984471fc53bb61578eec91bb237449d82ab130d3f9626b87e2841f083c2724fe38a5a0db474684369d03147c7404fe189aa134c3ea4fdf936a134c4ef4ea58702) (ReplayFast.packedGroup 6 0x1cba38dc4ad028a03c425a871b19ce174c2e785b10bda352c03782d48e37051407882310a9e1c6c2f68bfc8e37178431b82988e1f051411885471626192432981730b5a17842f98d4b05320b5402683c68cd70f3c33483d102d20a94335870f144603c43b3470f87a20f3c152874b02d219a411880990ef61c3c2a386490c06099c589830902e611e436187848e1f12d4259878515861e1a335c3d1079e0a943a581690cd217142a788d70e9e0aa441980990e361dec3c5853b070615a420483e30c2e31ac3258ce70a8e32dc0b984ad0cd61c3a419c66907a20f3c3a782a911ae3b6c518474f9ec61c842f085ed15991c867bb82d28e1f1c3c25a87531c021d3a387c7911c021e32378c53b0ad119ae62e87868cd30f3c14e82a1054a1c840b483d10b8a153c387853b0cd220ec37c8839106e05141c1866b06120e8430586030be6188c64a8d8f0812210c350cd550ad119ae15082a50a7e1bc415082a50cd220dc0b4883907061be41e8883b053a1c844198deb096a182430186510c4632dc67a8c95107e39d442146698d4205a415280990e520e0c3358669054214fc3918af70c1219442a38c97196e12d4398872d096e40d257bc2a505420e846f583090de31bc481a46a1854a0a74150872107a2153c49a8727028a089c27484e506ea12b457b45c599660e7414e82a1054a171439083d10a9e32fc04c86a1107532fe1ce8169054a14fc15087290df232fc1c18baf061211e46568173206a115c2414cb3854a171465983cf0e4d32ce14e82a1054a171439083d10a9e0f3c35089348e87153c3a146a1828a30e45bc86510d42189c2998de319291c86390883101320f3c48445c582d20a7415285c50a360a846598cc30e721bec1c18baf195a15140b9847308ae192439e86031b32120a661c099109203c46614cf9881a1c42661c51b0a8a19242f08f4119b60aa476d8850996705a414e82a50b8a146c12e85450c9217841e7897d0e6e03c47a08cdb05523b6c46e45c5846a146c1d781e7055630e45aa86490c8e3bf42f085d70b3a30d413085c51953057c0ee4c6d855630e46e38c598ca617cc566c07705a12a9e43a840d10e527460788fb8877f186c30c85e70cc60efa4d2c2ab1f5d1cbe4e0875310be1cbc4e8499385a633e467a43c783b60f1a49dc17318b9206e282850301a7034c04747439ab613aa397c0f101321cba38fc0f11d0a33ba388c0f119511c3e40d870f01322292350c8430e62026449d44c7932621444c3901f098d1906684826f84de1d0c15887108b9337c407886010c1216f43288d5f0529131e6598df0882b2c5c48443c78436081a1e0c2ad077f3c54786427f85563d02137c2ad05561c7a135c971061a2582132c1451de5065618883a682d309bc0ca8169054a1054204826b079e0994150829d1a0a2844505875f13da25dc43689b3062240ec64a426f832a155415283c102d2109c20a840904d6190429d826507223cb4150829d04de09f41e38f27045a34ec2e48e4904fe37dc04883591d8e010c62c80ea84ff14fc4348853096a131a137c55504d614ec152816907820efc13e81a504de1414255419584d609f41e78169032a155415283c1084e102413586410a760994150829d078e3c9c2828d3b047a08fc2e4827f06122a9c5d18f030902009c25680eb027e131c350892f0ebe0e9c4f646a18d4226944918bcb0e491a86350896a934b40c4481c761179627ba13fc50502d2105420482a50c820994150829d090605cc23f84ad04fe131e422883510de2b34436427f845a09fc50c8a0b125e1d7c4bb81451df509fe1168b12832b155415283cf0722065400b8463026e131c70a4195854a05a420a8409051615541e0842704d6190429d83911e5a0a740ca8ec704fe3c9a0cac1951b211a865e5873482d31a84135853b054a15546ce808902d209a40d28e1891af2b4481b48bb911e1c1c0a2884a8d4309f4135416984d60e4415285551b3a02246c183f10c820a742a9854f19fa04d469d816909c9191680f8c971fcd19062a78fba84d7153c7dd83cf04ca0a94150829d0c8209ac4d2864505560ab438f88dd01322c5c48188c5074e0c241888b090f6519161e88c6d04d60a7415082a504ca0f3c32086450d42330c46b88bb07a628ba661c2a5079e09ac63686450d420a7415082650c82051438b83d311761db2350ca31028a1dba322cc6d134a09ac14e82a1054a09941e7864107ba0ebc35083d30c8a02640a28b1714d5191611887950e3e2c5c5aa8c390c8a40aa350cc6d134a09ac14e82a1054a09941e786410aaa051c11883dd075e330c2df84091b3a03b47b885e318d6176c12386a11af1330e38d8099162e0f4c47b4c6d853a0a841528265079e19044d2823104d60e441ee83af0aaa0b4c2f685f10b9e178431382471ec603b478e83f3081210f463680990f1616fc38d4c6d946216fc46b49a584d60a7415082a504ca0f3c32089a5105e1bdc1e88827028a0f4c818882c98b30e443638157084e0fca4d2c26b053a0a841528265079e190415589a51b8e22ec386814507a222524d2c2a1134a0f4c44f49a584d60a7415082a504ca0f3c32082350aaa0f4c1e888930e1605145a784091b3a03b47b98f0c84d70a74150826b134a0f4c42749a58542099414e826b103a214415283cf0c8222ee29082b10aaa)))) (q (q (ReplayFast.packedGroup 6 0x325221fc2a1053a0f44204854f003a05a44458893081a227c299856905520a94385884f028a37041508841054a1c2c07885e10c2a0a5414b84f503b60f9c1a884ce882b178c3028df086c731f463f827e85233d8c81b86dd055229ac52b8e671cf1080e25f84e4812f0f3c517406f8556177c13f401d812e01bc00e84b7159107fe33c84d30ce105f638a84d30e3905e645c84d3116101be1e783d1003a025c0378b17126901be04b801d079e05e41528b1700de1c9a0bcc3cf012e007414e841480df051403782d516b617b42778e3480df05140bc854509de091c2e985b100dd05e632485ad00df01bc08941119dda248204bc01d07a205a4150829d0a9e025c088883b106220e40bc83cf106d03162b48627018905e60a28df11ac632546c7860b0812210c2f985330d4104461e88169054200740bc8885079e21d408886011be10446150816907a2007404b8179079e221443a838301e231dc6a283e3081205f432485ad02220d8c433417d90b632dc64b88910bfa22520bcc3cf012e05a4150829d02f221240a2868f0d1a00742a788732062358c4468443087a14cc3668375081212b42b482a9085a1d0c6e382bf104905e604b83d102d20a8414e801d0a9e03c40bc814502fa0f3c4238df118f2323a0bec1450812103442885330ad20aa42e4817c82f332d42d785ab0b6616c4325860518ee18ac2f88df102f205f61e7884682f303c416982d505520aac0be840902f105f61e788230de219120bcc21b07c610fc27683750a8612b427540c58812325204bc2a505420f4438286f9053a1bec04b86f7013b0aac0a38dc6812f05a415282a10e060f44382829d0df614ec04e86fd018a025c32886271b1e1b3438640c5854a0a8425a84b30e0e2b0c384409d85420a9437e82a5054202741e78700813b0a9415083d1053a09f40b487030df200746f886010c1216f43288cb70e122b0c0d288bb197212d41168cf50e1e1c3204bc2a5054233d438682a1054a199c65b8709012b12fc3724041825e3e9200ecc710bca03441e882a1012a14ec0b482a50cd217141d7829d04fa03f404b813f01ca02740be81ff01e22e34576817900fe031400e85af0b3a127430285970b260284020834904cd07fe42c84b50966221c561888882fb151c32485ad02f203c4424866b110905e6576806b021d027604a82a107a2179429d8169054a19a414e86fb0e0a1c0c31a870d096e1b3204bc2a502d2179413e80fd01a202541508a77079e171404883af01d6010c04b809d0e021bf438183830b1a12dc38385470312192430182670612170c241409d83ce2d2c08281ff04062e345d58ba900fe0314010815b02f1025e2f280d1012209f407582a502d203f415083cf012a0a7433485c5075e079c5c78ba100fe03142ce85970b6e0274154829101e22d2c424887310b2080c7148097096a05f45d64291812a0a8414e82a50df612dc714409d971e01fc5d08091177a09a414881af176a2eb40ff8021157e027207ec08b01fa04d46b7466ba0621b34446464590f60ab455387108bcb02542e282a1103e1714150809502d2209414e83d1054a1bdc40e8827028a19a407883cf10460e0c6eb882f0a66179441486cd09662b0c41545e587061632263cec7003611ac3524485800a3e7204ac3cf053a02542e28485116619a40b484c70bca0dfc2308d690cd60bdc7c78c491b09179614e8095054a12142e288b30a7619a40b4897d0e6e03c41e8897f0a9e19dc31186490c8a19d42f286191bc91c6e1a881db1a2519d60788f63055219d421d80790879191629f82a505420a7432246778bc218547b183e3055219d6204840d0ad2261a335c48308fe05cc256866a890b0a740b482a5012a026439c8383098e19a4118867702e6121425685470cea1922242c48518ba1204184873f08ae145c31d46778cd2339c2ea8653096e151a263c09502d20a9414e84c7073a026456f873907061634399466b9bea151a263c3cf053a0a8415283d1012a05a433485c5130222cc39b897d01e203444bf823104fa256c25a85470c92178430a8f6305320aa40ed8edb04da1344263835107c916d61568992812b19a41188169054a19ac04a80990b6a19dc38bc147206119de3a98783070616343c8867709662b0c3c946778a8e2c4c32481730ceb180c13383090d85163625a858d1bd516d6152809501321b8c0b485c50a6616d433b87191db6089c15f82bd1fe1170e40d8d608b6b025404c809b01260f3c33482310b8a0e0c25b8547162619240b985e10c06099c18484790b860c2c2da86750e2e117c2414717854a1c74387c54f0c3a404c5ec45b58a8e19240f385170c7a05760ae85810b6a05ea33ac2a50d861e322e1c2a505421b0c22844b7895a153c7e440958cd60f3c3348169054a1b7c04a87650cea1d1c31a876f0b8612d42598769096e1daa31ac40d0c69170e33585470ca2189c32485e10cd208c45898021054a0f3c2e280950e2e1d1c0f3870f05523d8c149808102b6027c2ca85c303b91c3e29d82a50a9e15a42048e510ea91b362a386510c4e153c7148f61087902563358169079e19a42e2854f028a40c404a88d5145626dc29d86cd0a8e38a432882a90c4e39da366c6cd095a12cc3728a26812b19a43358145206202540b482a5079e0a840f380f10e420aa4387871b1db6) (q (ReplayFast.packedGroup 6 0x318c4e142c5800626ec35d85710456348c1bd8f370bba16a427e84090896132c16282e906a21144648411f8502047a0ebc1d709a60d7a164c4bf0591195e001857109c60e946388dbf0996346c27e85dc86bf1c044dd896313ba0e0c1af89db0bfa34fc70082c908120d4415484ad07c2195c57c435f89ae1f7c1af84ad0bcb089c1d2435f870615c471186490bc2180c30a826706be0f84204856509fa14d42668e431185129600185350c3a346c2b2430385520a52164c4a1189234fa145c4ff060615920ebc4d31399048e4df8eb513b902f600183971f06006a030c4fd0079017e284805d8006048a01ec4191a5d00ee0018eb880730d5c80e403788d23e3a007c28905c5003600180b71dcd000e00183d9051610241e98cc100c1000e02e822b00060f5402e828900060f3c5be80390006017401d8037001e073c01e8173001900f602e8a55031a179201ccb7d0072003c048803b006e075c0e784ad02e6017c34a8c390c92173c5af8a770592063425240398006017401d8037001e073c0b980b5001b01843448e311191000e01e80390006017406f829b0cd9000e01e805d001a000c05e829f029e19b62be82ec807b0a2402e403996fa017401d8039006e1afc35b80eb07b604fc0a7800f0d6619b40eb84ad00be1a5428d85411716192420485cf007a35cc7b2868880bf017401d8039159638c402f82a91e021b0235fcb7d00ba00ec01b86bf001e1acc33681cf0dbe05cc58186888dbf01742bf829b1bfd1afe2bf829f199900f601e80391c950b2602e803b006e089416446bd870218ea35cc3fb1ad51aa61fe8d888d47153427444a58d72135476041bb85563c5c61a405d80ba09f40dd41d3854a08120ddc05d001e06ec14786be8377017436f800f0d2a1294262803b006e074c02e800f0d2a12940dd8f80894b003c35c84a50a361aa400786a3055632ac03b8fae894b003c01e803b095a12bc25286bc8dbf0a1453b46b58ae63a2234cc2a90b510b260c281ce80bf00f401d80390b0a360a02ec05d0d52017c1648699016a0b240488b7d006e1b7c35a86b71ac602b4371814515ea01d422146b58dbe2df41648091001e0f4456d86b48d33017c164809100ba2df453b8699162e1b7a34cc6a914ee017c02e8b7d0d321adc164800f007a00e405783cf0dc61ad40a28cf7171e0ed45df46998592024400783cb0d6a2e0c351405f80ba2df402f86a88cfb141c12a405f827e003c02f803b007209a47aa82a9001e00f401d82d31c5217bc256864b1cbe151428b86bc80bf017c34a4579881216a2164c039006e03aa02fc00f170a1a8a02ec05d09921a6202ec4c900be01742bc82c90cfa1aa236ecdfb173919f62bc803d0076003c34a86c1055e15dc33e85490a562e9435e467d807600e47d445e585060a2401b803b07aa0f5c1e780611c62003c53b8b7d0d2a1ae45d78d3902e63d6433e42838512143c1418a551c0e179428385010a0a08ec36e8ea300be05b60b684cc8dbb0a242f282830a0e141414d86dd0e120bdc1d6854d051208ac172870f98ca1332384cfe305051c162f2826a8e03134c48d46fd89a6249a37dc92b09ae1efa37cc7b709ae244a37bc4d309aa1ee2378cff712511b9649484d70f791b7611c82828d9b0afc5b746a19e6e3b6a347c2310b9e339c6a4863c8d1b1dec3b984110f1519e62a584e28cef296c2068a648ceb0b0459a82ca8ce31424181c3eb06e20c0a335c0f119e50b1e02c82c68cd314644734667949e2bfa1ccc509072f0e641cb464582a2100c5214397872e006a320c46b03c21332304cc33099917961508e048bbf26c44f58311141d172646088f506522382137c64104de1cc22e2ce4f14cd170e6fa85408b5f365c267448989fa133221fcfcd1e590e962b884e486c7140428284a284d709ac148ca1109ae204a135c4d51f9d05a626a84d30911025e1528096821b07842358f2e808308fc687401d87a60a9400e8041012f0bac3c784d30ebd01061e8801d02d20f4c135843f0082253404b8a5701e2153c1ce80991e7e0d8c2e685d311ee31dc2de85b10a760a42020c16907a6007408689cf02d20f4c00e810d087e01041358145207a280a086c10d087e010404c839d04d6051400e82a507a60a742a780f10b5e182c30185d50c4631f4456853b087a363c1d2840919360af415f82e08b5f010421f80991be1043621f8041013209ac0a2801d02d20f4c08685af18d618146f88f3f128d01061358145003a05a41e983cf145224e407880408b6f1474206856080830a940b4801d07a60a7413589390b6e09f407e843f07a2153c7dc8ba1147601040ab45b780de236a2cbc4d314050e960a28c951b1e10242b4895684d710fc00e83d102d20a9414e8597121a263439d8999079a25fc79f80990706174c304826b0749165e0b4829d054a10fc00e859713221ce448583cd12fa16dc4c7819512bd16de2cb8169053a0a9400e8991079a25f44858739087e3974584459787a6007414e8597079e26122cbc43f003a0a94150829d0b2e0f4c48880f10e8116ae188863a8b2f0f4c1ce87411fce37c430585b3028604322c9c14501e201ba25bc0f104fd10fe1e9843e890713246cf443f82d20a84152801d0e16222c42080f1087e120c30a8c8f079e21e2241c01d05420a7415283d1087e213c38588930c46) (ReplayFast.packedGroup 6 0x325c32886270c8e30f448d80ef123213543db8639122e3cc46c782a9022304fc7be40ef8802143c2be84d5093e1eda061cc970c8e1c8c2c883d511261d2205fc8f71186146c0428125192e192432385e1187a175c48686b3056208d42c88c3f16aa09842048cdb19da02fc077811103ba057c28d84d5195213642e384590b3e36f41d980c283bb178467681db19b6274c2c9900913860e445ec84890b5e0f22088cc970c92178467681db19b603c407682350c8e175c28d82b104c216442048439022207741fd83f306fe40446de41dd936e13542378ca90826187c2e541118b9e26ec2c98f6507f635dc42e400f82aa003a042c1250072044404281dd0d6e0f5464b8cbd120a192432386530bc2224c2f98f410e9203c44af826513951ade01c83d510b1077601c88c511421c4c4579031028a0f544604085824a00e408888c30a361ccc2a286490c8e17842eb8859120a08d466d8ced1bbe09840af89110d6e256c26a846f03ba322c0424905920a1c8c5bd891890b31d4c4b48ad513b11cce4618859192e19242f086b319b6244435b80ed0e66256c078895f08de3c744ae49118e9a258c0a08b7890b300e449089df138211bc1e889c88fb70ac464b86490bc221648078d3919b205cc48887da92af0dd4569491183b6337a092c63f024919160a88d3d05ae34a2092c0390222230c32281250d66244435b8961192e1644323840d1126257a488c3d50c89049601c892113be25a42028c39170a192409f85e11e8202bc076812514860a8c3f18d3910bd1916461851b0072044447b86b30c8a1adc4b085910a8a2e1c204840d0c9225744af85e107fe389c6ce46c187fe3672322c6b3118623dc32286b712b6146c2a286490c060f44360464592c6244442e851b1872235c5d78e3f0c92194c07680910bc217cc32281bb0fbd244620182a302a202b409280ed15a2336a47bc0391fbd230e46184d3117d224e1588c3d0b7a32342048f4101da0c0239dc4011c391b8e2bf8dfe8d6f30e45c286530be61a0603b8cfa8b272e4c4e64111822222bc08890071209044608882ab1dda231201cc69b0071047e10b803680731cc42c980390d02134c08f8fe10c7226aa08fc6811fc20f742c9868109a600e42b88f750e8a0adc4888913117e047c25780f110a618a415488e68713143c29983891db62cd47cb8036823f08a42b8811e8d03266401c85710b263dd43a6891b0d6e217431c829d0452273407885bb074a230c256862905521a0235bc593050600e22c9c7310d6e1cec01c86e312ae3f842698853122623dc2698571135a05142c983fd1f761c244d4840919ed164e4d681450ae2164c4d5861d01e2224a47bc5711a6e23da488c4d3059226c2371c9990ae200e469b89570dc60f3c01c46e38e9a274c0a2891108121b8a39dc73b0d6f1adc4b1473b8e76255c4c680391fc202d42b88f3d1e8e0ff42c9c4d3135626b44898593117d263639d895713a6246c0a2898d13331f7c26b89ae931b00e405a857105423d444e680f11e8e01bc461495787aa00e2488c9d319ee270a39dc0390e7624363a688f789a61d1239dc5710e7508062ee8565040200da473c2891f8d0a0e05a828291c30e147d9456d8a6215b2464c683104522b60808f98912b102c5c5489385521c8239dc4050a1e328a1ccc57507311a8621686a087333acc39d400380060e621cbc003072d199e0018666898f000c26340a78006029a446c0031cd522160018d0690f7000c805485b80063fe2421c0031b951a8600186a0906f000c66345e9800617a2419c003174520c60018d80905f000c7f8482b80063b4a10ac0030429209e0018f9a9047000c79b481f8006311a40ec0031e75206e0018f928f7b000c5a4478b80063c0a3b9c0031c3d1dbe0018ee48ed7000c763476780063a8a3aac0031c2d1d3e0018dc28e97000c6ad47478006342a3a1c0031a811cfe0018d1a8e77000c6344069800601a200dc00300351cde0018c368e633eac4ee4711837e13a2312ce8f0c4a14646a340398d3600e2380c3810a46116431d46bf81323daa0ebc2170bb900e638886bf03ae31c401c87270e021cbc7f0470198e200e44d787010e5f0df45694727800631c420c8f370b511c460eb86bf0e1f000c14f83ff0ae231c42ab84f920523cdc2ee46c18d82256201cc00300ce019401c47098ae216a42b284ff09fa14d41f98db509991c0626b87de8dc715c42d48565055214d46e388c288a327744e1845115b51b7e20c84f91a5d1b065d9895c8d7f075c2b88fbb0cff00f41ed40618a22328a01ec419007a01842d484ff0a6a13346da867e88df14641c082350d7e11bc23a863a8d7f14641c085410c92180c6de847118b51ade26989588d67246c34ac4d312251a262648e908cdb341446145998a02141411c85798e1e1772252c3511a7d0eae23383aa86bf15c458242c5855215e2145c0030ae234c46858b368403085c0b7828b1f2d075e34d81d6806f133c01b84cc83af075c4d389ab12260b244d989af070626c410088bf0a6a145c22c857109aa1f5430e85650552102416282311ff6214a174c3a5094a138a162c60f1a66178c1a8829303b6133a100c51708b208020ebc70103ae134c4e682c918ea276c4ee85bb1186146c11a89bb07060b144e98e2309ae19243ef85e10c7a2b4c22b83750b32))) (q (q (ReplayFast.packedGroup 6 0x138a141cb2f06722cc2097c28314a902ae09782ca806300c402582f701551dbe53b8b0c81571dbc055467d8cfa0eb24d9c4d713652a961ac840694ef2f741a08be094d71334267804b00b9297e25f8a4e94ab35fc14d8fb109920f6a527d01505c906b60d684a289831304527834b068a2c82527cb29068e3012440ca4b14b6104453846d79102293a357c6af0dae2fa45924a4f965230541a08c0c815702ac12a46d78dae0ce45904a4380ce3352260cc15164a0d2460142878a560a1c2604a2b924a102c4944a278072217a511c5351731283e81b8fed19dd27ae67388a693bf07c416a49db80920114552820893ab347403446c3870a36b218dc8bb170a20f2009c6c3000a004c18d485b90b6063428286d4939f347c10643b18ca2189c32785fb08760ec41a649cd89a625aa4e5c1db19d927062b88f3c937f0cf459449bd9866073a4ddc57109d126de01c89c0842308440d449af831a1b0a4d5c5711a6d0ede28f83b6935315c47dd493b8072277a2b4c5730ad122361c8888c904f37f441344bb897624ec5d749a7861a39fc1338a3e931b308c599833d183d2596283838f071a1d9c12b45fd8bfa0ae43a184e6858f0c44187892280b7016c163496198e60a62018c18b0062096a4afc0ab0ece096a4a1c2850ede250a043c15308063c940438f9892b702bc2028a429287206c00a803a923b153c102410f81da043a48bc29d044a057a488c22f1121243646c8829120b2f2c38e47138a32146c471464397121c4a217c42f0c8523de2f98fa691cb146c28b88fa91af339c62f88aa918b2c7c0388bbc91870a940278a5e91832f2c46c48af801205fc7a44363853a0d8c66f40b78a2e22ba006c0b70316060400640b78546168c12d80b70edd0036151800d0ede0952457c5190a362392450c3630409224604c8db68bbf0c342ef488196462c941a18c0890b3164c75b48558d82203241fcbaf0f2d207e04c8dee902b12d404246458a220a8c05686451b0d0ba65bc80771d6d00ce17480328fa314fc1ed4793805600bc095472d88be128a15ec2bd1e9d16260c6827488c7063c0c1801a80c308dc05a8588806700cc1ea806085f31e5c136c4d710a5018603084ad1e45052628684610291069e4b584d70f8d00ce030803301c63e1413683cf09b60bac17c81a70a8a194431384631fca26d2231c4b30f2629a450b81451dbd0be603080331f0a038c13682eb079e136c17c84630f861cb44d684d70fb91f0e37684d70e891cb664b86510c4e05145ad861f80f6110a231c061095a1f0a17cc03300c209b47c280e3079e136c17c84b30c3e1cb4435889111020ddc81782ad107d09b6030826d05f331c42568237103d09b603080331f0a038c1368f1b05f212cc4e08bcb0ea50be651c8bcb0f2509b629f83db01a209f403084ad05f209b43e184b30c3d0be62318f2084db14542a286530be60be43e8826d055232f42048d83194e3aba3e1c95908c21bac26b87c28fa311fc68a84808c3f25d426b82eb0fa1055e746815686c72fb410441a7934612cc4b440338a7e01845878add06c600cc22f853918e212b41ed83150946069c30f47cf80ca055a030c2e900c115a629a82bf084215a2121cc970ca617cc32485e1055a403c7898cfa80c301841ea82428f0f205426b8a128ac71d7426b86f289171fec26b89e888a31f3c060c4d712e50186121857b0ac6122c3c384db10aa12cc4dd89c308a2100c03083810966097442e8c3b0c8e183458b809b012603047a9891a88a3122c42a84b313761e1c29f84511ff6266242ac7870ac6122c4ed8a33149230ec32486031cfe283a245c563095e12d44de8787091627123c3c3d104870ba4121447587023d4a174c57118e212b4174424388ea1e1c23a8855048612cc4ef485590aa090c25984750e2e246a42ac243096611d463a89628f0f090c25989d28d83135c50343b389ae27d2121c4750ac6254423a856314de090c2b18c75133a298c1568b87079e2922121c4750ac631d45378a631466090c44b8ffb1022135c5074243933a0ab412188d7076618d45c38cbd01da296452484090d811dde26989f68e5b325c32985f30ca2189c3238c3d0a2a1cb44a587872062235c0828e3e8e5b1ddc207900d192a1cb23bbc94304ca1dda23ac563095e12d44f08563096a12bc4ea8c7512ca24741568b87138a0f3c4de847500ee40c2415c3fb0aad1f6e02682088e93001c02a47338e863df2391c4b314dd1c4e2e28a52805300a402a8f9885cf0e44777416d8a0a05b20a5c14b05cd1ade3548f9506011ace09b808707ed1426287838b0a11187e28787371055172e15e806881771cfc27140ab817602aa2e3c37b00d116be28a840d18c1167e2a684e48b27086c2724363834a12b41b18e7a8b2308c40b98cea8ac712b426cc539034a3e3223ac2d10bda17bc301864b08ea3b8224fc13b00d1122e61d86490c0611d462d40ab8156006a22ec23f1e55116e6738db119f5105e20b835707e10306245845d08b6158c000849d018111be15a806884ef062c13b4413881e33da195c32b080305ac5ec43b3912e2f2c3c641dd845e39620afc2890dc5049610d8eb681df0ac4798840d01e22152061c3831bd233ba05fc731010b049404288c311ee02fc01c8c970c92191c2f080c301de0ac47a0889301e2164c14187da81df) (ReplayFast.packedGroup 6 0x14d42ee8c71057a08dc084851104ee02d40528a6b077a05ac7cb816f003232e401d839a833f15c40458c6500c73b8c2d44009847631c42b8828500c6002405a89650b3219cc12a82570aaa062c04583ad033e311417d419f831631c4766813680c708ec2b885110401002611d82850a7e002429f823b030204242888571011619fc127819f09fa19f426683550d92018c7fa8c650b51067e1278127033d04e62b88f8f06b616a403282e0807731c43848357085601a2004cc710ae2042409c8009002a006411c846b14d600ec12b84cb02d6155406f80e1039e075426f83db007a3e3c22a41398272095c05880e1014a29ac0b5848a827314042828578826f06041cb81370ecd000e00181a1027205c21dec05d0036313426543ab8a62119c59c86b50802107421084ab0582315410b8d18875315c41d284e31e0e0ce600c812685fb14c469f8c550755080629989a904010a1e26987b8849f15c4100423b850a004a0f2c2fd1d263fa20ecc4d3035313543f5418d89aa134c3f7415782ae05f426a84d304ce1fa20abc17d04ce04b672d89fe820f134c26a87c481f7150c324860303b205f206acef30bda17847218ef881973684034403580ce06a2018cc551a7d004e06a8031031a004c42d4031806200d41ec810701f6153c09680cb0a7a055c0b6c1bd09c9055e2a784e50542144411080e104ae141c0b640fb81aa0c6408381c500620a84151803507b204243d280bf01c2095c2828239047613340f2806301f6332c16180e5168a055c5fb424d96da138a083c03102120b0c15080d5006a0f643d280bf025a0c641e1810708a623120abc2c307521c4409ec4d70eb9032e1e88035806a327428080cb04ae00c42a784fd0992083c62b84cc8197042401882a10a9e00d41438d2b01aa0f4c3d284c905860944070813d003239b452a8bff0bbe03fa01ac24f0062153c01a86dd04ae00d406e80d507b600c4150812d07860424161824f0daa02fc3d283190a9e141c28083c91ef60ce40e584e8806b00c415182a102120b0c06a824f0daa0c6405f8ac70f4a015c638851107b60f0c2ef8107131a055c26f80eb019600d40c5824d00ba0ef201ac035039e30cc535424f8062035412880b1090a03841274485898a2b921e1cd970cfa2b2a127c10900620a8406a87a5017e0c6405880a504a2093c161851107b631c402e83c30bbe041c4c684df143904b601882a1158d035605a86d5006215541e782a10546042435184850c9a3b341ea83d7158e14f42f48505157e132c096802701aa03aa096c7cf0d0a04b41808e2c81ab294406a46a3816a31c435146dd837a2bb236ac18d0daa141412b46d1831a3e022f4c5110bd2095a2efc5df165a0d0c60d45df86920cec597425380a2094c25985de8c1318240e746a392ca0eb22aec55d05620abc483455d91460ab445840ad95b60eb2018c0310c8a02b2245cf07039d0c1e0338b90815b00c418380311f0e002c00b80190cfa29ac1ac83551e0e01541be86a3015a04a219cc339159a306c1a28c208673308c19c8c24860f00345a6868285fb253c4cd82ab11f109be7cf8e6e84b727844f184af1275094e25984b5146507666f88ca50da105f624584d309aa1f9207fcfe1133101461378307146900c60188185044e3ef45e3820d097e349c4de403180620f64028818d098a3ba2028c0310a2235ac1ea810905860c6405f881b0f66094c2888d6b07f6076402886831286005c23480ff09960bf4226855d02f9094e3d980bf07aa0c64161825b04a61b7428284cb05fa1576226855c9037042405f803107aa0c6416187a50e23135412f8bf68cfb11a4265421191ba3b5415682af114907660c58dce827b076410881d4806304f401886dd0302062c40d8e03193900c609e8511006219f236ec25b04a60294058850504723eb400d467d88d215dc2658aa50aad04f608482c3027a00c40c687a5017e062c0c0867d08d21a0c40d467d98f6063418c8ac70316132c7d68d971286005c1ac835501fe0df408380e102fb041c07280dd038a06bc5a28ad50dba05f22aec0e1020d0c1e1868311142109be187831113d904f612d82530a0e141411c86d5017e038405880a502120b0c2658ac71f5a365c3c589430f4a0c1a018c55d031a00c41eb826a81171c442714031816a095411d85050a0e15740c6818102120b0c29f8adf01160f3c05f843109963eb40188c5512be31ec33e83550a9a09bc3d2813d110a2bb40758157020d2bb60e284e4827b04f4072830684df036c06e80d51d1a09ba56fcde714ee257a56ec52b19392b6e2818fad0e6d2b565668c1506730ce460f4acd867e0cec60e4acb8662365c0338fdc958f12fc5ec84671e2234fa183c469060e041c1aa837c957f1e2c17d4a77802e0ff409bc359026d09be16180e904de041a528c06303ca133250ec4cd02d6073a50accff14b90bb673283f282670d5c099429b89ae2852141c837099502ce50e8e3b0166102c5284281829e0bb2139ca2d061a281a12fc30f06221f92084c29b0502042411586e2825f2e5c5fd825f17c10426115857d025e04241398cc51ff9042614d857d05020b940978fb70d42290c1be84e8820f041c141833d068e3082083cc1d165a0d0460d40e9968e2b1c19e810901d229dc0838b6a954f33947e24a7796e60cf45ba4a559886)) (q (ReplayFast.packedGroup 6 0x180c12f8cdf15ce2c0433781db009a0aa409f8cd90e4a3f4c491425f89aa134c07f817d0dde097c7ab43ef98ea0e2463a8289045615f40018f8102e20d9614e8ae706ca3d2a0b8c4d509a6075c07f86ef02e224440be438984aa000c1448f810156223c44d886910ba33d41bb84d70ca21e8431384490cdd0d964578d2714bd02ae11580ab06f63a7c115857d0512095400184d306c62b9c433886f0dfe392441a8cdf160219bc154874f027e014c6d58cf91f122f14003840910ca140c1fc40ab8512000c1b18cdf160219bc0ef80aa84b70c4459e4027804e1aa212ac25b06ca08ac12a82b31d3e348c34185c686f708ac25f8b5286cb09e42bf8cdf1f8e19bc3aa837b15a50d8e26a835b89a61e621a7c225053a2b9c4578d27149d096e2bf822b04b60d3c25f822b0afe13921a7c917001e08ac165c2cb088e348a165c5a909320dec464425b895a1392111c53f04b612d43914219871629da100c9a9071106862fe8e0082bf00841f740bd84520d8a023c0470179050e04c8414826b147c817400f826a003c1548f810286035c32d815f034204b4206880c8287398c2a086510c4e19242e78135001e0aa4115857d00063e0406b84e90cb60dd474684090402050c1ad8117822e3d420a1c1d909a6110c0a186ee84033e0426a86c106ca0f3c817812683430764269840d0fd1057e26a8401025904d600781350552398c7c085410c9217841e880d70402196c0d0812c826b08ac007857d1cc6000c7c083fb0512057c04284e906ea086409d813507aa0fcc281834f007e182210cc22b0afa13a41ba8f81010a000c11182cb0432395c01f834f8a82192432785cf0bf60d3c06b817d06220f22100c4d309aa08043dc86550ddd003e115857d001d100620686c0801f003c274837d00ce0fd65e28fdc87930d941ad420189a613541004223845615f42748447022f0c0408b86b6819b15d432b83a50452088c27188370576159c2d484f9085603321dec71d11b21afc47143b38e56094449b40cb9be6100c20b80ca87532f2c49b439b8a1e1cea1cccc990b5d0e5e14287ec86cb33d432485cf02fa135c3ae88691eca23321adc7fb0f421bcc7b287b086b31e841aac4d710d10bee5d3889a85c31e44128889a82e305f4142831102e209444344047808e012c1fa42a3825a1354755428589a605f426b87a117961bca13bc0a70d5109d613c8d4c84df08ac12a4129880a001c05c8128810f1d24043402982a6100c14f802881d703ac06883da84d33c2c274425981c209ba043c1530806021c456425784f61b8a12ac1551685094604c8ded0d62150211dc399084216a211cc2a919b1087e465897104fe24a2100c7ab0fe6336c3dc41e38afe20aa0ebc4d309aa1eaa0e2c7b109ae23320d1c3fb07e5068620881271001067e15f85ca827311a409c84ce83170db42b5418586ca10ea08fc5710a663b6c01d811f0ac9060610f82171141055e0ab8763070a1d920b5c1db1fa1055e1c183810ee104de28285010076077c266406f828a01ba093c4d5076503ee532878f028a267a074cc95028a102434c82d28013133c26584fd001102b62b98bd91c4a1ad40ef80ac802714c42338e250ce234fa006cf1913c500260eb803a800700241518285000600340098ffb0b1203ea006c12700120a8c14285110ae231c434e800d00323e1c2cc80e90b45049e322800880b306bc1344009850a00240098d05050a00240098ffb0da20162091c051024503ee682826a81631f4c538400981f602c4142810900123fec0c282a11b4614047df81df007715c401d85dc816b243c4a481450e5500263448008814b292c6528a34801303ec05a8003014a02c413589af1cda002207dc68900061b44142870481d3093c0cf848881b3049c27140cd8cae093c1d48488815b1084160405984d6000e0018ffb0476144408482a100b23ce44e08571044e3ef427481df1d1a111416085a8811f28ac493405980060a840c28059044e273a044d0192035016608480031ff608ec150818504b2140428280498ae217742668f430ac900ee690856480071b4400140098f1635a2001c285000612fc607809509b2004a001c00900760164001818b03020a1402480b5193e1554056805b863a3b343c5867c80b308dc08489fd1ffa034402d81a3014a0e545b1808e8093002402c8049014a000c0c58181050a29ac63280d904d1016600181b1035601240528251012200240c58181007600cc0b580590a9a033421f816e80b31884288855709d611342ab84eb080e05bc02c8f0b1f9501260048285193e153c001818b01f6012453584cd09fa1172024c0090006062c1428c9f0a9e0f0c07d85550c4200ec63d8181006601246e48c6509ca09a40e280c9011204dc06d80d719ea1924301831902fa03fc074815702e30c34188875c81f706ac66240d79d4e1e1a001c009050a35d401d80a50006016e13b8237021214444fe8ffd00b6068402e8666800700ec14285110212002411b8d750b4609d42aa8277016a029426d80030066024407d40cd89b603ea001c43f00ba000c27f86b306b20d5c00d81a102e2078c100826901ae033444281ce84032d8c78f83f282df006c1ac887a8077002411b82850a2214d42b88c710bba159401d81810316022c1de873f074a06c422e403b850a002413a85551aea) (ReplayFast.packedGroup 6 0x2de420482a90b52226a0d0c71d034230e20e7c08f1f02158c2bd822704061d34259878c8343192432985e10be63e9c3954137879e0476001800f1f02023c39e884b17962602047c003039e003c26981a1023a023c0ec8137040207dc1fe82070a6a09541348535057a0b242ee81390552076c66c85e30bc2192c2f68bcd190a2822134c9290592177449682a913710956483896f05921774078897505523d8c6398bcc840f25e45068a05028a09520fbc11d0a1e023c007820704d214d415e8c711676177409c82bf03ee20ba134c08f023a08966f38535057a177481482bf00d1081e007808f09a604742878207044a283212ac6251ffd0896269808f006608947e18e48844b05142a18afb0ca2189c30f4207806625c44bc89070a6a08c42b88b3b0bba159400e82a9081225b428c8c3b19ee32c432481051ed10806019800f0e6a1d6c3b085350ae217742b282a9081207fc1e7875683ff14642c54137854e3a9c29a813683b3003c26981a1011e00cc42286ff040221ba0e7c1a1023a134c0478033001e33d40e786530be607640198cf50c92173c32985f30c8e178428a81ff141e339c4b8847308f23d4c1e7896d12b2103c1d8807919ed07fe4838929028a0f3c209892483b307fc42241a187aa047600181d90342134c0478033001e047410389030a6a1774154825112d6279c0a28e28840f00cc4228fef0403219c29a81452046177208ec0330e6a1d6c3b085350ae217742a3856505521944204811d0c4e01ec21d41ff90ce099441a41a189a6023c7c081d909aa07fc10381a1040106762bd85350ad231c40ce41a1806615ec12889ef0d8a068210fc03913690806345820110dd081e3cc80d70f7205f435f841d0fcd07fe0ff87610dde080629a85690ae606720f9c099049611e45dc41d9811e00cc269800f039e076467a86490c06173c1008835124607cc5dd4201828216d20f9c2c7122507664b588451656241a0e7ccf50ca617cc39a8725035333ec03b8ef2826f15c409b41a18a6a15a40cec2bd0516159209bc50f1ea2093a009c5710006208409b88a3002608c465d88ce82e30f74624415783b63b5a09cc1390999045e20482a90ad9023e04784b51f020212047c00f011e134c001816909aa05c428d85430c92193c2e785fb18be045c0ce8157001e000c0b481710a361b3c0d0851b0a86194c2f986510c4e19242f080e9043e24a408289a4834331b4392419d801e1aac3e28979044e15c404a84e912ea0dd44ac8479185625b408fc9a9023d045e0078003011e134c0b481710a36150c32985f30c8e06741578116833b003c39a8971179625ac483855d112633e44b74171801e135446588b10e2a1a5c3d58145044e228c2da88d30ae2025427488cf06ea06745e64169908a208443386ff0a3605142a18faf0ca2194c15786270be603a44374157801e04b2047cf81102a023a05bc3191809023e0078003011e134c096803d083a0b2405b8003001e150c32486470b9e17840b4817119ce33bc2398f5303420f540ab8f3f2042231a0d0c96f070a25b20b8c8a3125a249c470892482d3211441086ff106a12dc432412d90de234c4bc87611262146c11782ab1f5e18a40828cb0811f003c2bd800319ea19242f084d30aba196c204808f044e13a4096816919b23d8c0ed80ed040e081426784cd1ef2155428183f282d3157467a86530be6228c08b8906825b157467a86530be6211441081179d6e01dc4c9408f99ea194c2f986490bc2173c001836309aa1f143778a0f0f71003e12f800f0b763e040078117011e095463a822b11ca000c2b186fb0a821264324865106ea173c2f08359038a189c63e823110aa10ec2218409020a0c0c2d441178aea0a241a740cd895a0332047c08f001e045c0478225001e0adc66f8ae71866349c14481ce822f2dc404a408f82d2003c0478116811310a41ab8088822f06a400780031f0208ac0ec85bb0072134c26a817103ae1fbc24c82010a8e2ebc22c83750fce11e41d88cac811f08ac25f8fb71e1e0684750400f98ea3e0404781f3001e1e447c080031136035c14e822504be081431c895514de076c52e82311c4603c44b0400f83e6023c12a8f8106ca281c0078f810c7227fc20689571c25003e12f83651f02023c12a8a07045615f404781f304aa3e0400783991d3e04b41e78269022d0d961b281f30c7209547c0808f16020aa41e786430cb50d9612a8f81011e07cc67a84d70ca2203431387df1ca2103c139c3cf100106a62698255035107660018362811f31d404740ab8006097c435408f811e02ac2698255141a0a740f986391d423d2c502813f097e0f3c724889513f502ae0478f8101ad023e2be8cf50c92178405581f304aa135426981d919be18e40ed88e705520f3c32d8cd9011d0766269822b0afa07cc12a81d90faa097c3f7800f1d3e0f0c1e782690fce103c1948e1300f62fd212fc4bf1afd07ce12a8f810a7e0a24115825f18ea0e242be836506f63a7c1f7853f01fe035c0be86fb19ea0f0c32485ad0b9e180c2b180991eae0e8c1248273061a0dfc3f68ed903e6102408980791c250d967c082890456097c63a857d00060d9406b8cf50c92173c1e443ef96e2337c580866f042e01a47c48ad30a063a543a18ed884bf0fbc1bd8c7507120a247c084d31c92150432485ad0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x77611f81dc85db26cc3f042e58ae2143429a85dd1df215946b482bf1f2e0dc41f58432829313142328f81029235a44198cc8816b02646b380b485c30bfc75e847e8593199467442c5855a103405a80f1077d0aee118851f01e20e147b386170c36183c2f384571ed908f601c89688297052c14f82e5056608f2124c0f11115044e15d824902e60834102804d03b6044c6a98cd8857717342e985bd0b62336408981db0fb508f61fa8068821b08f408640278172009a0a5c29f056a052a15cc31110c10a2e25f8fd483ef14e40d281f6850b0e04291863a85031474194840f18dd050e07881431ec509561fe8254821b05fc086400d801a29ca134c535049d09561c582ec844b0414680402f805e065a104c4111e89080611e900483ff31ec00741f7897e3e320f0c1e1008d07761ca80d28253013c094416b86220c3c4b5404989fe140c02441698b9e1784043404787fe3b1402341379086159203dc07b00e62c92080c29f05120a02043ccef1d3a3d8a014c029010e0402096c2bb057215f4411882f09fa3e2208ec63f002502d60788ddc8157103c3b840138006003c0b984d3016a02ac00984b5175e22fa009c00f02e63344007817309aa1c5445887ab1796231c287811d119e2f640ed801311462c7409640b58156134c09b80ab016a04e628d81dd001d02d605584d3001e097c0b988cf0a2e02d46694137801e12bc0b98baf04be233a08eccbb016b08c445140ab89a6047405a84d3015605a205ac4d3016a047625a8852816b134c007811d097e02d208ec8210a36150c324862d001e05cc435845908f6214c18883d510c102ae269811d095e02aa08ec4d3023a13543cc81370afa34fc1148bc50e5d04de269811d001e05cc410851b0a86192426a8799053a18b42f0868b10d6116423d8229026e21bc24c8bed041220d40ed81df046a0a4c15487330b5104de114857d10ce214c188839910c218e4432411d89a6003c0b980ab095e2f3422c836307362184324862d08f60c4442940b58af6080c69f8467035614da047c4bf1e95003e001800f1f02023c05a89730eba04745038145026e00cc09c8a1302d627d467b8e29081205e61548a2282d702d47c0808f10d21d745e583cf13d104e609b8033001e3e0404780b512e61d7408e8a07028a16d44954137816a3e04047800f12e61d7408e8a07119a2dec5098145023e27d467b82c51b8d047600180b51f02023c434811d016a3e04047875d10d2284c20e89f515c204da08ec00f1f02023c05a89730eba0474466803319ea081c495411d823a026409bc3d513d104767208c7d095a173c2f6857b10b102d60018f81011e04dc08e816b001e00cc0bc80b503ee07fc12a851915c2150c32486510ca6178431385f3040209a41428535001e0af411285dd02720aa47c542858a32150c328862714ce051476f893a84d30b244aa4201840203a45164255811e3e044a08a4d148a14d45e581450bba287c15482250e4203c451f41ff80661e143ba87910a6a15c42ee8565055210240ff41f7811e3e043838285051502d667a8647187a07dc12a8207016a2524209894084ab20f415682fa83ef1e143ba900d0e5505e639e898b1096265448785190a82192432886030c2a189c5758f671302263c1fe81f713421c24204817883ef103c0bcce5112c505ae08e816b026e135c1ea8033011e3e040bc819d040105ae1ea8515023a00cc2a186530be604dc0b5808f1f0207dc0e7c6810b6905ae047800f1f021cf44c5884b121e1afc1ea8980823b000c08e412582d62f6208ec11d026e049412a800f1f02023c38982e1039e09a42a2428b987621fa134c6490ca2194c2e785e10c4e17cc1348285051631f416482ab163209fa142c6530be619443138284839f1c4c0e7854485f721fc5c3888e839f1e9c2ac86470ca6073c61e85f30ac23844321889301690b863c2871d013a1caa164c0e912910a2e3d98c8514cd0a1644d80e9111d09a647980e911fd09561ea8124840f192432985cf0bc217cc50741d98ca617cc2c982d0839f194c2f986490bc2173c4148a0f115504960078f81011e047409b8713024a07642a286490c8e19443298c3d0c4e17cc0e78bcb1182287c5168e5501d228da0e7c7130e3a1dd43b4822f070218f422b872b034305ac26641259f02023c09b84d7023a05e40d08207095a1c4c0e78125095a151432485cf0bc217944aa902105f504960e787130a8a15ec32984e50be60492103cf81011e1c4c2a186530be6073c0fb82ab02820b4a100c2e1146d07de1d9883c839f20a41de88aa834304dc7c0808f0e261dd43b481cf0a8619243018e7f0e9905e60478f810ac605f43d08ae1100104760078f81026e023c39e898b02f2047448783d5132a30ec32486470ca2185461e86271ece40244c789a107fa1c242048e51010904de00183cf1f02003c047813703420f44142801d13b60804103825503ee28dc15e842d0d9a01a212ac03319ea192432985cf0bc217cc50783a8840f00cc44788bb1c52151c15486531db617cc44d82651079080600e80331f02003c04787070a8e192432985e10be61cac11882010f223b6c15e89a9055223c409c4201963a2f3c67d41f7806609420d0c137011e003c7c083d1050a00740d081d911822f2c5168145170a24da0ecc88f105222ec28d8e4d1b8e) (q (ReplayFast.packedGroup 6 0xd9609b893b0e9a0d944b183b10cca24ec1ec83d313a64034018436585f604da1b0c3d300610bee2648d7e826f24ec4ee80bf00663b2c0b9800f1276277428a80bf0066150c32485e11d9605cc35d82fb12c604dc1a9c57d19be076c66c82a905b90bee49d89dd0a2a02fc01985430ca617cc32485e11d9605cc1568b1d19f60efc178c1db0436074c3ef42e18006217216ec2791f8d032e0658d5085b3170c046427581e20232120d031011906b60d6886709a60bac44742398a5615dc7d184bd180d06b63cf84d710cd04de2be813682970ac4679413784f208ac0a5408d811a06b44a68025123208e44a584b3000620ec28b85410c92180c1208b1309ea0e840d6802512320c34494408d8de2130c04681371295023612080031a0a20ec4548c5f0b9a3414454800310761bc426181ad07a60232120c1731f021bc20d6c3d7129a1bc448c8003107606b4454851b0482252c25985410c92173c5e48f808483000c25d883a835b06b411cc6f115861b920d6c3d7129a00cc3788919129613141e7893f05c20ca413e8c0c82c71424766864d0481054e1478bfe826f15dc17d81ad18b9023649f8025070236b422c8f231291019e542803d957a0cf455c4029807a00a439340658512058a014c239083237842b983fb00ce019409b8f3506d2062c014808c826f15cc032806708320fec0a9808d026e15ac27c82d884730fec2b9829d0dbe155a098c22f0509046e782848082330c3437040f9898a03e46b440d9898a036206dc0f107f1032e1b28ef8805319d401484ff019503160a38f6f088501d60a28e290a8e0aa4062865080d702643c240458032002c0cb4025804a28b403582eb0ff100ae517804512fe24d403a8a31000621d40158ef903b63e040b98ce70b9a3d3c2de823880eb00cc49a806d8b6a0ab462c8cf4808b24d4517803300d61fe415b8a3119ea192402285e10b9e01ac3fc823119ce05cc66f81db05260aa413a406b89ae279a022c00310e900ae516802589a6279a011c403001d000601280011762008c74a8be0804b00045d880db00d62e545ee844717be105c5bb802b004a01b416e4025882e2ddc0128b9500fe111c5ef8bdd05e61dbc7bd8be30db20d4c2ce402b961a2e545ee83b517c63dec20d4025882e2ddc5ca807f088e2f7c5ee800117622a840118be1004a2f6c1b08b5d008a01ac706845b17c604c41b6844b0e8601d41d78c511e1600ac72b40759a2e01b62fb849d1df901ae0008454804b00045d8802516ba01ac222405388963b8a012c02317c200045d88aa11a86046c08c80e509c1008e00080751761000621f844906d6111c5ef806d17b60bc420b8b7700462a8402983c5089a2e5424e807f000201dc0388bd7004a2c321b5c36b17b9014e621800b0cb210cc029436b80da2f6c22f841716ee01c403b8b0d17ae03740e58b9517ca01fc19d845a83f30dac69f8334804b00940de8bd102b607e2036c07700da2d745eb82271bb1117e22f8be283f307e45ea445f9ef610fa224c06d16b9111e2248bb1088e10fa224c44900ea2f8222dc6d9076a16942fc8d1688ab03945d8444d882e2ddc1d783c51dfa2e52223c369088e2b5c5d8444986d22b5a223c369154201c4586837d088e2d74012805505ae349a223c45300da2ec203ac075088b0394586443f80f22f82219c2d700a9106e03a8be0882f038458680df00e22ec220ac00310ed104e019865a83c30a941068205009e0782200c1731efd0fe679f85cd18ee16f46a2871b1a9d0fd610d81db03a50a6e14d82eb185229b21f7c1731f010a6e14d881687d709e46d343c986da127a15ac3dd086109be00d876b1d7d005613782a904f2000c1ec891702aa0ad41158dfd002200140cb8df3002a10fc00786a70d0e19ec36d8d030d250ad648b826f05663f7413782b50456055413c80150afe0acc41b845506e30dc403441d182e607421dfcf1319550ece0f98dc085f714ac17d43238a4209847688c8c835b117c25c852b035907ce30185cf03e500c61d9832312ba00c47c289c2864700c44e18ef9064627242b88031138613141b28f808647245401889c308c23be40ed8b2702e6120419184ad163a271a018c031138a11b401c89c91d0224541df83c3138e15dc1e4817708b6086c66743c98fb200c44e2846d007227247408915077e0f0c7e089c687870ab425785b500ee32aa1dfc915046200c4236803913923a044e2895d077e271c05f84af0a863b2c26a864902e61f6413c85e1053a33848098cde877f13543ec83bd89923d2a1d9c00310ad00c60188ac3158d00c601881f7017d00c62338031160d0ec62f985d50bce283a1d4c85f19ce248217bc54319ea145c4f0404b80960bdc27343a3881e38da17bc4610902118478440f9809615ec271404b80960da42308cc91aa20e8c71682f71dea15ec7ec820f060220dc07c846287473544025846107460ec43758d2507510ec62bd820f0e8d0ea636484cc87470da46648e2d08363a321ccc5710b520dc42628cc909c61394716842b104d0e2669f84bf158e089c27383690a1e0b5c1be43038606190c52640d98ae2036432b437b89a6087a1b2cdc909c9055e279815720210d3e1448da6805700ac6ea8bed0ae21a72181c6431429082e0ef820a802b15345b44007802a001c0cb42fb89721522055c40d0155) (ReplayFast.packedGroup 6 0xd442b980290a8a19243018615031a078469684090b52386c19c8ff2831b1514323817709a6075c239818d0fce1b0c3f44131831603e4294818b005214cc29884fd09960cdc29a84cd18660df46fc829b04fe00e4091831906522f9c62d8c27092a18046d6856f02610df629485331496134c4fc413191fa04c452542db8b9a317a144c0f9031509fe0c580f904fe14a429882890536062c0148a290a6a236c2998a21000621e451a84590d8617343fe427f800614a4299818b00520a246fc851310f214d446d822f145228d4298829b08b2183c2f1857309f224e4165876d01e209fc48b80788597100c6204289831615cc00185350a2613e42a286490b9e0b2c46c88770512317a165c18b0ae614d4009840309f231040be428982e605f40118c41001d082e414884b1fa220f20f0c9ff134e0e320c5c5290a660f6a0aac0030a523ac4294800310f214a4298829b000613f480b889908b214cc44183810a6a20b42898841046a16ac01c4101843605cc0f040cd82aa15d469180cd03160df2066cc710b760b6c096408981120bac06c80898c7e08ac1d284bf095a03342dd8003011208ac144811d11ca15d47db820b05520404165808d128a22ac39589511c462b6412886490ca224dc30a8627044a0f3c4a042cb800602241158289023a23942ba8fb704160aa408085c3047705cc00741019052221c383883d046a03c466b40cd8456245c1654089820202242128409019600a4001800f019a05cc21482b7023a1c4c11d85410ca2189c4ab843a8853032c080800f000605cc0668029011210ac2148425081216ec08e87130d0608ec2a086510c4e10ec1ba881c85e30bc435441018aea0402044c70f166a13f40078029099a02246e4844986fa26ea055cfd70b6d00d601a868d01561de2217c4c30097012c6b443f98a4611d205dc57109ca159c05d8564877f0da475d4399877e06b203ac535006601d2182c9ab01b1069e3bb8a4905d6069a172c2af04ef17cc0dcc2d100ee0b4a0d3c80309ae27da075c0cb01c501e617280cb034e01e44e68189130101e61828025130e01e4207897b081a25f42048399130a1ab400781e107fe0b9c099874a80f30e644c282771306261c28e8305004a03ac4bd8cf700f23182075c3990006211c113898504ee260c4c3851d060a009464b8cbd18c2192432882a906ea173c31384e7087a2424108813f19de09f476e8091037203aa1cccfc100063414459839902e6211c3e381771b2226021ccc9cd13020c14012898707a625ec2618577108e2d44657430581f20b964e6898084ef09dc07c89811b4a09dc2bd8227040509de11c898504ee260456181a684ef07dc01342179bce09da10ac5711dc615920b6c16d090103667c282151ad20c142b880f91f220b9406c8ef91ad20e646da82171a420c0210acf851df215c410a8edb07f210bc6d942159bfa085407c83da87531e5c1d48ecb0f6d111e60289bf181910de183843681df29c43c78a6501de254a189c381081e376a187c31305730c3c15c404f809e3362222c3110502237a21fc81f1ec910ce269896e871f000c754438d819600e2174cc5f13d50b8e2a186490b9e339c3948bcb12650b6626a888684b70b6412d880a85b3135c502425b85d6096c52e42c987aa009a12dc4d3140908ee16c81ac8417082c8198e8b031613a2105c15504760b8a0b5ca7100522992065c571098a032a094c5b7053502e6071870c813b324c67d408589aa04da02ec0030359013e2f382c8804f134c26a811d004e1eac3f587c5013a1ee2013c46d0a7e02fc0098085054a394c287840518820174005804f017204a40138e210416083409587bd01ce0d5c6ae816b1dee3b8c26e86d680bb004c042846d054a394c08f8b410c9a3b343c5805d099505ae04283890025047e1c7838b071a1904094801a810b04740b58085004a134c46589ad1872096c32989f30be6047c1748a0c810b11b404284b50a8e05ac32985f30ca2189c062416b823a13544e68013023a134c3e286ab11622564152851b096a16340b5825b0a8a13c41c1896d0c9225bc219862d0bc20ffc173813312f211ec3a5890702e6272c10240478c820a941ff81e10f26011a219c11d023d096e25a825a864f0c9c2ff42b3856611ba216c75f12ee0514505441b84522282124c249108110662698a5a882f007400189da838315f469b4059838201621fcc42d0d9a37f4262888507490b3e5f78bf9059e2efa01ac3af0d1a103c1fc401986660cd400c80348803134c4f743f988161e0a1fbc38b0d5200b41fb43c58aee13245db43bf99ce02321b5cf63020a33ba112c2251d1d0da6019854686cf146c635864b18be10042a143658a32150432886271af6103c03c843a847f182c30185b30c460d9a094c2a50251028e11f80a2840309f4100436181320e0c078871f1ec235c217bc51f07020ab48068ddb0cbe11c46c542f19c420c720a4c2e1026e03e42628d0501c635447c281f702e606240a4803105e200cc17b86490b9e339c37c42f193ae278c48f875115de259a170c137098a35440c487a909ae22fa09bc137123504061158100826f0b8409b866d06ca04dc28582f112c60a7c264822b0b3e3592178c13706c224ec12e83650cbe19942e785e10be6235c61a8cfb02e606ec178436192760f644e9900906c1))) (q (q (ReplayFast.packedGroup 6 0x298c038c4670a6e34fa033c25d00260154001805704361c1c44b82030af62dec02e40579d6e355c2f7405580aa3adc2f7864b007a33d202ac2af0a3600c425980771ab100fe1578e690b1e338a01ec4b30061002e005854b09ca00f4072803d039a00fc03b8a96807f002c554403d807a00fc0738055001601cc54a405580e200f201fc03d001601cc554403d94fa002c53d80e700ee29e2005c03d001606d40d98a7c801700fc043854b00aa072c126803f001600c4286850b00ae123c113829b096a204202bc055038e072c5584055807a13ec265805502922a1202ac03d010e315454080310a1a143c18c812a807f00f405f8dd109f6021c067403d8a1a143c18c803d03922aac018803d09be07241a38aae807b021c01e8c550a9634fc126403d807a0724556803d039200c41a08aaf09be00f6018850d0a1e0c6401f81370079002e01880870a1a13ec27c850f0a22079c0058045037a374c0df81ab09460ccc033400b83ce021c063805701fe048c621800b02aa015453a4155810e048c621800b05de00c426f815506920154547415580aa2a22091c0ff0062137c0918dd900cf019c09bc12b15362a02095c33b068629fa091ca8f15160d0c53a40ff838e3e7c54340578246015c0e38aae80af048c06380ff03ce00c402b8a8315760d0c56081c9155d048e06380ff03ce00c47cf80571f6a079c06380ff1f3e06dc0a44057810e015402b800b065e021c2a5850b0a1e386c1ed40ff8a1a143c54680ff06322a2207fc031068a0d1c54781cb14e9031e0f380310a1a143c06380ff02460c640958155026e29fa0aac349068a2a0a095c50d0a1e079c07f8319095a00c427d84f90a1606d40e38aab0946094a091c4ad0062143427d84f90a16143c091820b156a0d2454081b5094e094a07fc0c701fe048c26f8abc8247021c62a81f881ff00c42a8850d0aa6142c28780ff15820c6455c834702462a1412c800e81ff031c0e481cb041629f4018808709f63914067cc550995031e018850d0a1e031c1a1833d0682033c26f820b1571031e06380bf150a071c55840c780621434287833b067e031c067c319156d031e018833b095a0c9402680870aa2143427d84f90aa6142c2878511041629fc54f81b507b6038422984a715462a440958a990926042c37a40bf8392072c53e4087810e13e425f80bf03663e3205fc087097e143427c850f15623e3401881b514fa0d2407f4087810e02fc27d854b04420a0c27140bf839602fa043c0bf039602fc043822b038e05540008ab1041e033c1d78a930a1e2ac401d850d0a9600c411184b3192e267406381d8841f12d40184155810e02fc0e3850b053600045588491156505260df81c90a1a143c0ea8a7d09be2abc018834701ff0c6455540bf817e0524043822702aa03fc54280e700e22a72105c50d0a1e0c6207fc0310a1a143c105831901fd082e286850b0a1e094a07fc03109f629fc1a180ff15690556018850d0a1e14440ea8ab114fa01141a483431a6a374c6004149817e19e209bc34b156d03fe6cb84ca817f137c01881c909f6132c6cb8a7d155e0d045564087836a06cc0db803114fa2ac41a4834b06862aac5578435155902162068086806300c47e08084810f0e0c6ed4085806210bc07f40658b6a04fc043403998aa132c23382fe8063019405f8065026e0524269874500ca0554042803106d204dc26986530006214c4ac83b1122500c6032803902aa05243a9813706d219240018a2703e626dc1e78085047a1944313803307aa00c428c89d9028a187c57d408580ca04dc1bd8065026e005426989ad02aa0214105803102232e1c20782a9022233da105c1550a2a021400a83690c8e30f40b6c22916e215f413d8d4d0552158415984091f12348c28186591b0902160aa8065007204dc042801502920da4324803300061e5c3f187dd0dda07cc3eb83cf06ca00c20a4c065026e134c10f869502aa14540fb863f13620f0c4ac4087855a021a032c46d0006019412e816d01960524136416d8196055403283690c92173c019800305d63e040b983a880cb0194001846d05c20fbc0aa82eb107d01960aa80030196038c06584610416131426b89590afa083c0b6822b04be0192105c0f908da0b840f382f903ce0d9c2f784d70f8626d471589ac83c308a412b415585da0bac398408b80761a6c51a403b81120554098803b03760554098800306d2192432885cf0c4e003c0b983990ae2022c73e8564831f063c7c04117828a38a408b8690837702240aa81bb026200ee2ee803b0ae2159409d8dc51a4a26ea0ddc1bb026215c42b284090bba0afc15e83690ca2189c32485cf02aa000c1af837506da10ec4ea8173073106ee09885dd057e15c42b282bd18e20dc47ee41a1844e20ba0c5c00306b105562b9802902621774698856508421d3c01b413189f213f429a818b0ae604c40aa81bb0596004c001808905d6212c41481a1107906ee0c580f909fa13340ed813102aa0224001853506c6082a0aac18b000614a4098815501f222620aac13102a906367e881bb0c6d04c61448131031615cc29a851309f206341658013001e05cc66e88d6831b0a240988535031a07840e2cbaf0389078629a8131031a2ebc0eb418d89fa132c2668289026209fc0c585350a6214cc28984f902e6008c59d8173001e) (ReplayFast.packedGroup 6 0x4fc750403d80160a742be882b006a04741cd886904e221da01ac03d085e021c067803500cd02f676f8030806b0e3c166803d00ce1a6c12d80bd04ba0abc01a84d505860a3c64e83d907a6314c4028e0f0ffd00d6033803d0d36096c05e80ff08b2134c06382af0a4208bc01a80bf080a279418983d313e103fe03384d3007a08e450040c7806a3e8405fc03d204a00d205ec03d1a0a019c01e869b04b60a3c05f88e915ba0f5c1e9803111da111446a406780ce0f5c01e4067807a10bc05e8067007a289405f8a5307a600c42fa8a3e817f0f6401e40bd84b61a6c01e406780ce03fc01e40679a0a00f601a8067007a096c0dd830513560a8a01ec067006a156406380e3017e33d401e8067018e021c05e80350ab2038c4758945046a263c1578bd903b62b4414940e782e60fd2063c00b017a019c2368035004e0b5c15140bd80ce0da432985f30066021c05e80c70f96073c3dd40c780ce0da401a855901c6135405fc087131e044c4a240bd817a0bac37e8944817b0bac03383690ca617cc01981cf019e021e31f803480cf280c0638418806b019c043803501ce019c2cb408787b200d2038c3110061019e08b803b017a0414038836904b6048c1038067010e0da405f86488247019c3be84d30eb101c60198105022e01c439c825100f102f601a80f90179041601a8003071e041208bc3d50069044e32985f30351041607c888681ff10bc47540e781f2296a05fc1f31265019e07c80358062019c00180350d3602fc412825b01ce06b438180ff10e636a41e6887c81ff019c00180350d3602fc412825b035a039c2fa83d310f900d60738067085e00d43be8a531a0a23ac34d825b16222d3c04c8303079e289201ac0671a0a00d42e785ed00ce1a6c12d80e701fe0abc0dc40ff84b6039c474871904ca229a01ac0670d36096c01a871905d211dc4538f3f01fd00d6033869b04b6317c23b80351eca03fe1eb84c907a60a3c7ed8a1b183100d603384c907a60a3c7ed80351831039e03383d700e201e403880bf116a01c439c8003109202640338b1507a6262205fcd0500cf01c40338991017e033e219898e817f01c400188490196096c7c08173201e242a033c0bf14ae107c3bd8003035a00c4067825b0196294c05e84b506d23d3c04686490552173c2f08066819f02fc52b841f0a8a000c05f81ad0ef6081c04640bf817e251c05f80cf01ce02f41b486530be619443138729028a2f2c49983cf127a03a46bd825a81cf033c05f80cb08c2096c3948145179624cc7c08173192e2ebc3248651114e173c31382451af608b4352893c819f02fc0018838817f000c05f87031116051406780bd06d200cc32886530b6a189c2f980e904b5033e00180cb04b616d406a8033104902fe11880bf02e6339c2e985cf0c4e17b40678781028a09942e8825b05520aac4778f5b1445033e67385d50ca60da405e80cb201e096a05fc00f017e165c52d40bf8f0202fc065825a817f05148168f33148202641e78a28817b01c402b801311d501c606780bd002a01c205ec003035a01c405f80bd0112096c019808d04763b2a067c0e7019e02fc05e808904b603fc20782eb147e134c4f840ff81ce01c405f80bd06d21944313808904b6104c154858281cf3e1406780bf017a022412d80710006039c07f85c10ffe104c67b82a9027e35f207fc0cf00e202fc05e83690ca2189c32485e10112096c01984d5128a1df451f823116363b2c6bd810503d60a62073c2d90f39033e0678071017e02f4044825b0a2a00cc1e7823b05c5033e21c8f85000601c405f80bd110e13543ce83690c8e30f4044825b0a2a05b205fcd0500e102f603880bf053a078405f8071056e02fc038800311161e044a38a5704b608a414e827b1a9a19bc154813f019e28a41e78a41009e076c05e40cf8132044a05fcead1f0a296a043cbcb144901c605f808700e2004c47580cf04be00f601e8a58819f022412d8cd119ea039c0b9864919be17840ed80ce81cf201c044825b19a233d432481eb0bc2033e676894480e302fc0388a5b00e2165a05fc0bf00e2031e1758808817f021c007817305d62ebc3d64087800601c444580131f0a221a038c3d90062000c1eb828d07a601c4043887d10e610bc705888711121a6c188828104b5021e2178087017e0f4c51f88eb087e1df205fc3d7085e2892043c3d7010e13541de87f6810f01c434d825b07a60a340188311010e22440ca822f114d021e3b882811c161dfa038c3d707a6000c0d6877b11d2009421f8a3c80af0974009800f02e6015c0018baf1095015e01f800f18e2015c25680bb074a13f47844057807e00ec12e800f07aa05cc001801319a20c6a01fc003007e192461c403f807e0974009889b0f22015c243851b0b9e17843d989550446019e1b58d5880af0974009803f00e21e4402b8067095a003c043800b04ba2f640ed81f503f61ecc4aa859f186a35ac2f08ae314cd021e01f807101ad01ce001889a80e3015c256803f00ce00ec1e78d3f18aa1282033cc71095a09740098a6f01760e9427e821b099a076c5ab895080af04e412e803f0006004c44d8707112e015c08b81ac80af02b41d5403f8a360abc01f80558a8631646ac403f80aa12b402b821b00ce00fc0cc82af04ba004c272857b00e62e1c038878d14922f2c1e78a3280e7)) (q (ReplayFast.packedGroup 6 0x29c401a8a650256254c04e899f146a02d431f878e80a302043c783cf146a01441d3409d8256013407982cd14e2254c0588231013a292c440851f1c6e158410d865f0cca173c2f083b119ce3b5c3c7817303b607a40e98812813b254c02680f3006a0b3453883d1013a1e3c07d89d0813b013407983d114ca254c11882cd016200d4538809d0146204c0fb829b0b6e197c2e785e119ce07ac76b404d814a01344d5826a809b02fc080899f000622644a9823104d6013415482ab0bba14d447e404d820203ec0018899133e0b4c0268e96814b02943c78081006a04c451a80bf14ca28447178409191200c2052c571026228d408080bf14ca28440018899133e040c0a2809904d638bc204823f014a109400e8407015d02fe05f878f07aa15cc014810f006902fe1ea8559017d043e4a98003113228d40988360820309ac11486e7019a04b47be40f3859a29c40408953016203cc525810114ca03ec81641018a3e02043c7800311320ec433285610812043c0d180ed0201043e040878f11320ec4118837f071613dc51a8f3f0b9a16f40ab40f381e60a42080c13907aa28d2079ca71059a254c058812b059a02040268d711e6603b478e80fa81030204538857101fe0a94135408192a6000c44c82310202267c156810307ba043c2e785e1048e091476b8295010200840ad80f30b4e16e40bd81e704d5043e080899f055a17b40dc410187fe045a026c78f013228d402683d514c901363c78145009a174c313806f88860de4018404d8f1e040404c8a35012238cc0a2895319ce40b40b98a71009a18ac21e8409060203b4037872102f223f2026c9530be616cc16982d505520aac10d88fd009a08342a7861c809b0ff4026810f07ed04063c78099146a051401a895301e2339c0b983cf14963d9c20583850c36184c2f985e7009a0b541e38d4e817f29c421c816b026200f408240a392a602745788a650dce0f3c51a8a11020204fc31088990206025c29d812905a2086c0a483ff07220b9c07f813302aa05cc05f8793158a2c9c07681db014605ba0aac91d03be27520a4c0351d9200c2094c5ed0bd617840b48c3d19b20ffc0ed803517b204a2080ca11079e28d44a9809d15e2299477985ed0be218543138101006a19dc1c183e106ba313a080c5e10206025c37383ff05ce04cc3a58621113208c42e88f4d19b1027647e895300062bc45328103113202742068f311c723a6c32f866502e607bc2f08813012e23da04ec899075e2bc401a85bf07fe0e4420483f301da0274318810104d5045e14f8116827302646b84137812e03fa04ec09d206d04ae0018898824725b426984d70246262a092c30501c5048e17587c88017002c16541218016310208cc00b04d1045e0058d648213002c35c405f8016017a082c00b049d03fe005869c819f002c33340c7801635aa060c00b0ee502fe0058166815f002c2ab409580162cea025cd9b04a901260168047898a012a016c047001200c40168049010f002c00982d7004d01260eb84b50a36150c329803b05ca3a9a023c2c9001100f600582d6805b002c01e8009004e004c16b8106801300f405f8009005a0f3c4c5402d807a002445c851b006203044ca80030a8a191c306864f0bf6192430a8057017e02bc01680350d52243c18488931342011c4ce84b3185a25ca023c4670a62058a016c40b070a30c465083511a7e2672004c0bf07aa021c4558031017e011c04380cf005a151c00480c6805b12b4259832b11f5002605f8405007a000c02380871052033c3d88049001208c434f854715922c4c32980910be60eb404a802d11ca07bc1688b5b055204fc76d85a907da0482067c3cf0e2615144d580c78ca617cc328862711e603a438e40878a36021c155854518b22e12043c087007a015c02380bf13561efa043c0c10a3600f402b8047017e00c40f383cf015e1514324864f0bc217ec17e800900922d04184802d010e25040468951096630b4495408785562e147398f40808f000c02380c71136021c5d78ad90c92194c01085e10be606344aa40c7818e011a060c3d5017d011e001804711fe1ec441482431155011e01e8003008e015c38e882911fe22ac1038c96808f002c01e80bf079e021c3238c3d008e23fc47180c105ae23ca060c7b319d1011e02380c1018f021c1728652818325540928222808f02fc1e78669054a101400185430c92191c3298c3d0be603046ac813f05a2086c0638047113605a44aa4047991a102420880470069031e43f81691281030601e87b2817f00f40188003017e015c48640bf8076040c05f80791172212c4d0822f010e2b6432486470126026c2e785e10c06175c3d9890f1cd232f46ef81610182099c208830b0cb903060608e60817f00ec3d9808704ee194a043cc971fd5019e1128274807b18fc0078173023a019c0e2803c80cf00f401880670c7e003c0b98089023a021c0078173023a325c32485cf017e2c0c62f88f3119a23641bb86390b5e00d205fc00f02e62ebc38e4087975e23fa033c00b1d86002c2bf829d007a047404480310736155c0f18023006a05cc0338515010e1da4738875c810f002c2bf829d0aae008c0b9839b007a04745818baf11b1019e3c88a370232284a01ec109023a0d64084811d00620a7412f8897196e192432886030c4e00f40d688691dbe) (ReplayFast.packedGroup 6 0x224009894102222552002c06705d60014004802d004e00c402a8173007e0da4323803300ce00ec0098d1d00ae0c3400a85151425015e033853f08fa015c1ed401580260c3400a892a80af018401a4015802a026c049806703ce004c185839f02ba3d4a02ac3690c92180c2e780150026091467384f507420c344954027801200f40334009800a00240168015179600cc009803b0006019c05180270e5500260028013001201541b480570e7a044c39540578066094400a405580ae005400989048013005401d80130f81001603382eb0076004c51b8009000a26043da80330a2a0152002c067053a245c3e880051d41019e02483690c92173c0368067002a14fc2308dfd031e01bc0b98183048a08b406783da80df3e04033406d81f2019e0be802d00ce00ec03a806f0c7e01b203ac0130f0d01be1b4811300d101b6009845080d3004c37d4067802a000c0098397007e026409e403f962e00560238013031601a464b8013008e000c01f884b0ca2189c016857d0006004c1f58015027e21a405e81ac807f000c009804700ce00ec166803f105221a401883690c92180c01980030026011c20a806900da39fc1e8887e80db004c001884b19ea194c2f986510c4e03140d640698076004c794807280cf019c201857b0242004c03380f900061e8407c800300260d52033c63f000600ec009806701c620f2033c0030076040c0098067017201ca033c0030076004c03380e31095019e00187170359019677880c080c30a9407f83ff02660b9c02cc74b02a9014e2818ed8805714d405d402799ea19242f0801300061c1c765817306a5008e1b486470c1a193c317803304ba0ca424d83b90336168468840178a063eb408f401389a600ac0138023002e004c15283cf0382083c4bc896d16b20d944b840138026003c0b983690c92194431386150046005c1e7802b004e014c31c80350006016441a87251262249425484110736019c6414059806a004c1b486490c2a008c1e7806910de218c10486fe80a7003c0b9803312f2241c765884505420182015c0270046005c0018089108a26ac0348906804f009c015802300b2005a013c02b00a6008c00b8027011a26ac2b880750e4900ae029802b1261014e015820f00460f3c1ce8053046201a4081806513f60e2428c83bf142e32c43238459197600842c38175070e020c2c08595013d01a6009800f0b220da2032c0171356008a029c02b00a6000c011801710de01660ce89ab0025014e0158023002e009c1b486510ca6189c2f9800310de06b407489ab0dfd00ae107806d00460f54046820f00460f3c4928cf5081e1102011c017010e000c01580230076134c029806910dd014e1b4864900a6008c0b980330c5a016426980650bc201a441a8157061e11ea034c03306d219240b98071159d019600b884503e600f439a405986d21924011817300a6173c2698059108a339c483405980460da432481730ca617cc32886270b9e03141cc402b804605cc26983690c92173c4308ce71245008e02983690c92180c01d853f0062016401a8e9900f2008c01584d313de18d4491402380a60da432486030062016401a8e9900f200ec0018017001e0a942f085cf0066008c269886113de019449140598a7e005c00782a502123474113820507b6077c446405380620da432486030b9e18b4019800300b205cc034847b1b1a014a034c2b919ce0b1a029cacf1c11005e00184d506b6005c08e83690c92173c02986f680b318fc007405399ce18fc11d401b87e200d200bc01718e2014a00bc4d5050e041c00b801b06d1014e00b85710a6a046430e9029033d006e236811301ad005e236802c8023191c3068c3d0c9218545748411070a0edc6508327185d00161e8809d005a001413e81a51dba084c072828a800b01bc0028c4b0022027476787cf005a00cc00780d104fa01640d581b116522fb456b8b6080230274002806f18963b3c369802c800b00b4100800500de00440c3800e802300b413d8011079e034429d806f0036005c1ca845d10620acc018831f01ca037c0ee80fd0846003c6c281b11a6a130200dc02d0022001400d8393029a400c034832d1b0a1d0c5694011882e0016001806f00a600440028197001d028e81c889a80a70f3c04e802d01a214ec019806f001e0c8413e8007008a09bc021803100a6028c1dd85850362111a051c02d00de36141988d351a461f3a029c03106e6014c357409d879e00ea037c02d00de18840a881ad011a0f3c01280a306d2192430185e10b9e00cc0a7803b013a134c05882671f4225c40328a0c8163173c23c8398813b0544037813f079e053c01d809c80df0da43288627027e01ba052ce990061028e0a78151079e00ec09f8555003a045405284d50146203c12087cc814700cc05140a5807600cc04e80a38d2210246ce8035081a035a04ec9950482299a040c42f14c501461868030809b013404e899f122e09aa026c26b010200d4532804d14e20144525840f12a602744cf80a311fa052c80480ef01da198c0a7895b0c4e28d40c28a10814702744cf804d00a2020401a8a6514e2292c0958953014628d40e082bb0f1d028e04e899f04f6254c095804d14e202d43c7814f0cdd02060288a4b0256254c04e899f01021e3c13586390d7e28d2028c03112a604ac02883cf009a)))) (q (q (ReplayFast.packedGroup 6 0xab42bd800b02860102009c013001e0134042c4d3000a064c7c0404d8092016c16286210081004e1188013000a134c02482ad010a020c69f835100e22bf2009c0b5009a0ab40758012809b0e0c2628ac3009a020a046c1890009021e0468087011e2c92046c08d1651027e02e8099008102762698040801300a404b8403080a00cc081854d003e01740248045004e0ab40018009046203ac0028075044e080c04180858a3a1164042409789a603ac00240958006003a049c0710e0102360468c1480630d34018408f867e00c2046c3410061022e1a58030810f0d0c0184081868a00c2034c33b006101961a4803080c70ca4018403587e600d2030c3570069015607a80348077108c01a4037884e00d2019c3ff006900be1fd8034805b0e4401a402b8102020a00ac08b146d003e007803b0052005402a84d3000a03e423084c5035a046c004814508c201a4019802b205a03540308065005d0026031802901c60022015c035010e00ac007c039001e13547c28004805700cc01d802b0c3617cc0a08ef2805700cc01d82ad0cd6018401581db099e0d446a283e5005a0f2c0d6402b80660ab414b85e70cca00dc0158561081a06b407c8063812e0012015c4ed0ab600aa01bc2ad0c6637342768083094a0f9a015c3e30c3618642f38663078100a601584c90052036403a40298056018c26289ab000a00a4269805c8053018c2b88103011a00d401584c5000a000c014853509a6007c02a85dd1c5e00dc15481db19b2178c30280a481130fe4025407d89a60122031c06300fa0af429a80030b7638bc7ee82a7012a0fa4082407d80c60af403e8e2f0bba04ec63881a080fb14d4031402b80c631c40154029899200a2031c69b0053032c03a8039044e26ec0148e8d1a4a0b04031405789a6012a014c3d901f2001402b8039033a02b404184590ae2002c001841d00fa00a401a805500960124020805b070a007c117852701e20aac3654057883a01f4014803507b203e4002800300aa012c08c8057070a016c0bb810507b214c40418fb305b501f61ec809280cf0ddc0184053809202241d980408073245c114857d09d2014c01c857d11ce0a7431f800d16e202bc77a841b080e0f6c3508aa680a715f414e863f11ce2dc45698181079100e62be88e716e208a41598d0d0afa00345b888e7056608a424c8f890cb2014a006c031045215f431c8035013a0f3c1cd82b700fa10c413c82dd07d6023c154813f010600e424c8c0b06ea003419480ab00cd0276580829d0afa0d3c56980af089e0334521409b89a6009a04bc4d300a901be07b8034809f01bc0138055008a012400f804b00b6103c74d83a301ce013a049c0f909a60012026c51d0b6e1a3c32f4005800a0132046c005026d0226002842c810f00141244083800a0a6a006c005001901f600280b280eb00141354073800a025a037c0051d0d01b60028eea80d300143494067800a291a030c0051105017600289ec80b700144684057800a1fc202ac00510d9012e00289f8809300144bb4045800a282a020c0050ebd00fe0028788807700144274033800a2102017c005105900b60028878804f001450c4023800a28ea00fc005125d0056002889e802700143a04011800a1e52007c0050f450026002870a800f12c401840058022003c00a801f005a007c0b98027097e070c0d8803106d219242e780130022000c01d83690c92194c2f9802f0002173c0098005007e09140b084f309ea08b42778009000e298c1e780231489002600480131022008c73d8800800f0da432485cf02c200cc0038005002601044ce83cf0046048a020c21d15f500fe0098009031500be2e785ad000e004c00480110006092c383884b0f4222ec02e89df1615009e1b486490b9e16b400f8033000e004c0b980090022000c0138091005e092c13e81650e0e212c3d0805d17d607b45854027803e000c0048045000a0bc41b480090232009a00fc0090d060014024817306d219242e7804b048a1314019827d0022002463d8b67007e007c119824b062a09740c18317000e0e7439b8463019201045cd80550d8e2f0a02ac10b05be3442025c005007e00440048c7b0092131418a803304ba0e746fe846300fa012c13e80c9003e2e6c05085950b363442025c03304fa2e0201fc005098a0c540c18dfd014d002600a8049001214d41138215137500260028011001e06240c3817f0012086418e821680130054002804906d2004c008800f031200d432886270c92173c01883cf02e6000c18183991ca20024509403b8e0e339c3954017871600d2008c005009200442028017005215cc0908118802f001400889ab0092004429a85dd020a31c481482bf110a1122008c00500920da400880271186005c086805b1681009e009800700d2035c089845080230494002400980920da40188013002227d2003c63f007600d47c28003009208ac013801500120224002800f008a001c7108e9f05e2131c025403b801207fc01f800900263e1401d86f2807f005402483690c9218540048005002600ec7c287bf101a3d9c139403b9f0a012413c822b07ba0054044800500260f3c181843117e607c45b2402780121a0a00ac3d500090026024863f0476245c17583690c92173c00283cf0112000c00983990012339c43f811100e500261758005079e) (q (ReplayFast.packedGroup 5 0xf4c1eb852f182a0034032801918060dbc18c404195ba001201fcd95000900f602880671eae321c723403b800a15dc2178a67007612b40038a690a563a0a01dc017000a341426481e50586054a00ac401002900e61e98004806f3f04002402f845e149403884590d7900b66828004804f01ac01240238a3a147c0d3401f87b2001200ec00515ba0934606401785f60012009c3d700090036043800d18190046002852b09721cb2007c1a711ea103c480400d81163022005c4c9000900261e28005808e002c01480050012134c01382ad003d002603a8003001e004c00680290016001400483cf09a6012c013801f008a0044679902d01da04fc4ad400d80ea0034004801716823b3432688c3157d004e2bd800d001234dc03a400d80060014007800d002300a4002809b00160014008809c80170014005807c802300241e783b10cca134c025900d07aa0112006c4d3003d002e7c28009001a01d2004c0091e5201d2004c0130022040c014800b00123e0400284d3004e000c007809f02823cca004c00b00220024014817303120014269805d004e02541568103007208c41228053164e173401781db018e2f64808801d0112020a005c0390015004601c8c710022002e00580488023008c004802900223e0400284d300ba009c02d8041006600f40908045006e012c20782f7046200fa008c02300e600a40b9802d008200442698085000a003c2308efe805b00240148033007a00b401d802700b6011402582ad201a36bc32f813f02d200fe310800e805b00b401dc4d3011900b601e81730052009c02d8045055a00b40078231028e1742016c53b005a08dc0c8805f015201bc06940238006008a01bc02d007e00ec01b8058807f00cc00d803500c2015402c40238556097403980290072002400782eb000a276c2698027008200cc01e804f02420ebc01685bf0812006c01a806101da0154318874b02e60552004c0390012004e00f800b89a60bac00240098052002c013802309a60214002800f098a036c6648d5100e60044184817300123be406181db03fa024459f8af28017004c1c1800b005209741618521056208d401f90010abe104402681db19da178c2ed860f04c2115c0cc84950996020c0b88ac3173e015c002404d856214848008411081208d426684cf20223be428184fd02e20f7c00285d909a6098c813804a807f148415882350cbe19842f08dbd0bb633b422b826103b62f64268808302e211642468497000a1314611401380ba01b42698085000a003c26280f915863544012808302e632042db400b8026000c007800b09a6001406d80f9012e00fa005c049008a) (ReplayFast.packedGroup 4 0x31bc5b680810001007600683af003901160018fef1135010e014804100062404537889d002600e451c81a7070201c41d0860b0baa319c01b88188043008402d805f00d100860208003008a00a4010804d008608bc22c801300b201c4142404580520112037c22f055e3a6c71c81d1064501b64798b15148901ae62a8db9003500ee2058411007501960328071002d0016241800480d332740024067a04a001200bc0170f65019600b821080bf14b4002405d802e265a02dc0170245016600b807880af005c1614053802e2652028c0171099013e00b884a809b005c428404b802e2672024c017116d011600b88bc8087005c4d04021802e268a00cc005085e236426988c680230a3c002400f826a21c2006c5770009000600c8005001e00041e983d7037a06fc5928c15001a01946018ebd05ea00446e9401997e201ec03b80e51781003e00081af035601ec5f84001803203945e0800100ee06d45f84001800a005c00c80dd172e03845bf807f17a6008468284c900520f641e9800102b2010c608800f18120bcc0af865d17f60ed421b8c12801f001400b8001003203742648c151a0a2b7401483d907a636ec19a8c1718260c1c248812f001d006600284c900320752021c00507a6315460483d7182a021c03480431b26300a00cc005164a))) (q (q (ReplayFast.packedGroup 3 0x7c001800f035a225c43f8063081e39546788f5e801f0004157806909fe002c0028039003e004c2ac804100de003c522802b00da17140318027006601ac02b8bf8801f103420789f5024e00f440087750066019a002c039003e004c000802500b2002c00c800f082a001450f400f80b2000c1578015001e0dd4004879a802b002c02c84d500de103c01b87f4800b103c037400180520004034805f14c10006009800111fe134c4694001802a0114010801f162a0264117804300c6148c1d78041001601a427f80930dd21e4400e8001006601ac002803f006a006c08a805500c2015c44282ce80030ebc15a803b1816) (ReplayFast.packedGroup 2 0xe400f80410026005462d86070c1613542fd82e50f5e23d42e48009000e0dd4018401589a627ca009c005001e01c4000800b0072004c020800d034e001c05b400d801a3a92007c0050082000401c8023003e004c2ac800f11c623ec4798063081e31bc7af86110cc60194674400f800a010400080390046)) (q (ReplayFast.packedGroup 1 0x14c017804880131564207800900e2012c0318f5f0c22198c00b8ce88007000c0d68051009e103c031807118dd0026005800c800f001400780710002) (ReplayFast.packedGroup 0 0x11005a011c0028041000200e4011801f000e016c001800900ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23921 : (runProg 6 (evenMask 217) (s23921,get4 s23921 0) p23921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23921 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5279,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1116,(R Z5727 u102 102),Z1116,Z1116⟩,⟨(R u126 Z2386 126),(R Z7741 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨(R u1 Z392 1),Z5385,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1431 84),Z6002,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2608 u118 118),(R Z4212 u102 102)⟩,⟨⟨(R Z651 u93 93),Z5502,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),Z6791,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2957 121),Z4942⟩,⟨⟨(R u84 Z892 84),Z5611,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u57 Z2086 57),(R Z7135 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,Z5034⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5316 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5759,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2437,Z7777,Z2437,Z2437⟩,Z3758⟩,⟨⟨(R Z464 u12 12),(R (R Z5419 u93 93) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1544 126),(R Z6410 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2660 u119 119),Z4350⟩,⟨⟨Z699,(R (R Z5531 u93 93) u100 100),Z699,Z699⟩,⟨(R Z1763 u102 102),(R Z6840 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3031 57),(R Z4966 u93 93)⟩,⟨⟨(R u84 Z945 84),Z5642,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7297 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3427,Z5202⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z5338 u93 93),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R Z1282 u93 93),Z5794,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R Z2479 u44 44) u64 64),Z3840⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5447 u100 100),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1600 u93 93),Z6682,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u84 Z2701 84),(R Z4510 u100 100)⟩,⟨⟨(R u8 Z772 8),(R Z5553 u93 93),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1825,Z6886,Z1825,Z1825⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4989⟩,⟨⟨(R u84 Z1010 84),(R Z5671 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z2222 108),(R Z7448 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3505,(R Z5234 u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5363 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z5837,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 (R u117 Z2538 117) 121),Z3883⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5474,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1652,(R Z6754 u28 28),Z1652,Z1652⟩,(R u120 Z2924 120),Z4670⟩,⟨⟨(R u1 Z825 1),(R Z5591 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z6987,Z1931,Z1931⟩,(R (R Z3234 u61 61) u64 64),(R Z5011 u102 102)⟩,⟨⟨(R u117 Z1056 117),(R Z5701 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7592 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3591,(R Z5256 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5290,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R Z5733 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2401,(R Z7749 u28 28),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R u65 Z424 65),Z5392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6070,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2614,(R Z4266 u100 100)⟩,⟨⟨Z657,(R Z5511 u93 93),Z657,Z657⟩,⟨Z1712,Z6804,Z1712,Z1712⟩,(R (R u121 Z2964 121) u125 125),Z4947⟩,⟨⟨(R u84 Z903 84),Z5617,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u121 Z2112 121),Z7156,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3325,Z5040⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1223 120),Z5766,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2441,Z7830,Z2441,Z2441⟩,Z3763⟩,⟨⟨Z472,(R Z5424 u93 93),Z472,Z472⟩,⟨Z1553,(R Z6494 u28 28),Z1553,Z1553⟩,(R Z2664 u119 119),(R Z4422 u100 100)⟩,⟨⟨Z703,(R (R Z5535 u93 93) u102 102),Z703,Z703⟩,⟨Z1773,(R Z6846 u28 28),Z1773,Z1773⟩,(R u121 Z3045 121),(R Z4971 u93 93)⟩,⟨⟨Z969,(R (R Z5654 u100 100) u102 102),Z969,Z969⟩,⟨(R u108 Z2173 108),(R Z7310 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3446,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5344,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5802,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u108 Z2487 108),Z3859⟩,⟨⟨(R u76 Z522 76),(R Z5456 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1604,Z6716,Z1604,Z1604⟩,(R u120 (R u84 Z2710 84) 120),(R Z4530 u102 102)⟩,⟨⟨(R u76 Z785 76),(R Z5566 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,Z6902,Z1834,Z1834⟩,Z3119,(R Z4994 u100 100)⟩,⟨⟨(R u84 Z1014 84),(R Z5679 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2241,Z7466,Z2241,Z2241⟩,Z3522,Z5238⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5367 u102 102),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1388,Z5846,Z1388,Z1388⟩,(R u121 (R u117 Z2550 117) 121),(R Z4066 u93 93)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5481,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1656,Z6762,Z1656,Z1656⟩,(R u120 (R (R Z2928 u118 118) u119 119) 120),Z4692⟩,⟨⟨(R u65 Z847 65),(R Z5597 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z7059,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3260 u125 125),Z5015⟩,⟨⟨Z1077,(R Z5711 u102 102),Z1077,Z1077⟩,⟨Z2323,Z7630,Z2323,Z2323⟩,Z3613,(R Z5260 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5298,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R Z5741 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2413,(R Z7754 u28 28),Z2413,Z2413⟩,Z3722⟩,⟨⟨Z440,Z5398,Z440,Z440⟩,⟨Z1461,Z6138,Z1461,Z1461⟩,Z2620,Z4306⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5519 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R Z6819 u28 28),Z1726,Z1726⟩,(R u126 (R u121 Z2998 121) 126),Z4953⟩,⟨⟨Z907,Z5630,Z907,Z907⟩,⟨(R u121 Z2121 121),Z7194,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341,Z5046⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5327 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),Z5773,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2448,Z3821⟩,⟨⟨(R u76 Z480 76),(R Z5432 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,(R Z6562 u28 28),Z1566,Z1566⟩,Z2669,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u71 Z740 71),(R (R Z5541 u93 93) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u100 100),Z6851,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z3055 121),(R Z4978 u93 93)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2200,(R Z7413 u28 28),Z2200,Z2200⟩,Z3456,Z5216⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5351,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1331,Z5816,Z1331,Z1331⟩,(R u108 Z2497 108),Z3863⟩,⟨⟨(R u76 Z529 76),(R Z5462 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6733,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4590⟩,⟨⟨(R u76 Z797 76),(R Z5572 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u126 Z3205 126),(R Z5000 u100 100)⟩,⟨⟨(R u84 Z1018 84),(R Z5686 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7491 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3566,Z5242⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5373,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1392,Z5862,Z1392,Z1392⟩,(R u54 Z2566 54),(R Z4080 u102 102)⟩,⟨⟨Z609,Z5487,Z609,Z609⟩,⟨(R u1 Z1666 1),Z6780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),Z4927⟩,⟨⟨Z859,(R Z5601 u102 102),Z859,Z859⟩,⟨(R u71 Z2018 71),Z7073,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u120 Z3292 120) 126),Z5021⟩,⟨⟨(R u54 Z1092 54),(R Z5717 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2342 u125 125),(R Z7692 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3618,(R Z5266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z5752 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2430,(R Z7766 u28 28),Z2430,Z2430⟩,Z3739⟩,⟨⟨Z459,Z5406,Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),Z6318,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2632,Z4330⟩,⟨⟨Z692,(R (R Z5525 u93 93) u100 100),Z692,Z692⟩,⟨(R (R Z1759 u100 100) u102 102),Z6833,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u57 Z3021 57),Z4958⟩,⟨⟨Z917,Z5636,Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z7254 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3418,(R Z5197 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5332 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),Z5782,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2454,Z3830⟩,⟨⟨Z484,Z5437,Z484,Z484⟩,⟨Z1588,Z6622,Z1588,Z1588⟩,Z2694,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5549 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z6864,Z1819,Z1819⟩,(R u121 Z3059 121),Z4983⟩,⟨⟨(R u84 Z1006 84),(R Z5665 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2213 u44 44),Z7436,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3491,(R (R Z5224 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5355 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1339,Z5823,Z1339,Z1339⟩,(R u57 Z2509 57),Z3875⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5467,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1635,Z6741,Z1635,Z1635⟩,(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),Z4618⟩,⟨⟨(R u1 Z814 1),(R (R Z5587 u100 100) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z6939,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3211,(R Z5004 u102 102)⟩,⟨⟨(R u84 Z1022 84),(R Z5692 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7588 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3574,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5380,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u84 Z1425 84),Z5970,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u54 Z2579 54),Z4100⟩,⟨⟨Z638,Z5493,Z638,Z638⟩,⟨(R u65 Z1694 65),Z6785,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2949 121),(R Z4938 u93 93)⟩,⟨⟨(R Z885 u20 20),(R Z5607 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u8 Z2048 8),(R Z7118 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u126 Z3303 126),Z5028⟩,⟨⟨Z1105,(R Z5723 u102 102),Z1105,Z1105⟩,⟨(R Z2347 u125 125),(R Z7734 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3651,Z5270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5280,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5730 u102 102),Z1119,Z1119⟩,⟨(R u126 Z2390 126),(R Z7743 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R u1 Z396 1),Z5388,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1432 76),Z6010,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2611 u118 118),Z4232⟩,⟨⟨Z652,Z5508,Z652,Z652⟩,⟨(R u65 Z1703 65),Z6795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2961 121),Z4944⟩,⟨⟨(R u84 Z894 84),Z5612,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2089 57),Z7145,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,Z5035⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5317,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1217 120),Z5761,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2438,Z7780,Z2438,Z2438⟩,Z3759⟩,⟨⟨(R u76 Z467 76),(R (R Z5420 u93 93) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1545 126),Z6418,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2661 u119 119),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z700,(R (R Z5532 u93 93) u102 102),Z700,Z700⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6841 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u57 Z3032 57),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u84 Z948 84),Z5646,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7298,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3428,Z5206⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5339 u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1288,Z5795,Z1288,Z1288⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3841⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5448 u100 100),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R Z1601 u93 93),Z6713,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u120 Z2703 120),(R Z4514 u102 102)⟩,⟨⟨(R u8 Z773 8),(R Z5554 u93 93),(R u8 Z773 8),(R u8 Z773 8)⟩,⟨Z1828,(R Z6891 u28 28),Z1828,Z1828⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4990⟩,⟨⟨(R u84 Z1011 84),(R Z5674 u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 Z2223 108),(R Z7451 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3517,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5364 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5838,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2541 121),Z3885⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5475,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1653,Z6756,Z1653,Z1653⟩,(R u120 (R (R Z2925 u118 118) u119 119) 120),Z4674⟩,⟨⟨(R u65 Z840 65),(R Z5592 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u54 Z1934 54),(R Z6996 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3256,Z5012⟩,⟨⟨(R u117 Z1062 117),(R Z5707 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7594 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593,(R Z5257 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),(R Z5736 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2402,(R Z7751 u28 28),Z2402,Z2402⟩,Z3715⟩,⟨⟨(R u65 Z430 65),Z5395,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1438 84),Z6074,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2616,(R Z4272 u102 102)⟩,⟨⟨Z663,(R Z5513 u93 93),Z663,Z663⟩,⟨Z1714,Z6807,Z1714,Z1714⟩,(R u126 (R u121 Z2992 121) 126),Z4950⟩,⟨⟨(R u84 Z904 84),Z5619,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2115 121),Z7165,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3333,Z5041⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5767,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,Z2443,Z3764⟩,⟨⟨Z476,(R Z5425 u93 93),Z476,Z476⟩,⟨Z1554,(R Z6538 u28 28),Z1554,Z1554⟩,(R Z2665 u119 119),(R Z4428 u102 102)⟩,⟨⟨Z704,(R (R Z5536 u93 93) u102 102),Z704,Z704⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z6847 u28 28) u119 119),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u121 Z3046 121),(R Z4973 u93 93)⟩,⟨⟨(R u84 Z997 84),(R (R Z5655 u100 100) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2177 108),(R Z7333 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3451,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5346,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5805,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2489,Z3860⟩,⟨⟨(R u76 Z523 76),(R Z5457 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1605 u93 93),(R Z6721 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z4532 u102 102)⟩,⟨⟨Z787,(R Z5567 u93 93),Z787,Z787⟩,⟨Z1837,(R Z6922 u28 28),Z1837,Z1837⟩,(R u126 Z3200 126),(R Z4995 u100 100)⟩,⟨⟨(R u84 Z1015 84),(R Z5680 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z2269 108),Z7469,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3525,Z5239⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5368 u102 102),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1389,Z5852,Z1389,Z1389⟩,(R u121 (R u117 Z2551 117) 121),(R Z4068 u93 93)⟩,⟨⟨(R u76 Z593 76),Z5482,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1657,Z6764,Z1657,Z1657⟩,(R u120 (R Z2930 u118 118) 120),Z4706⟩,⟨⟨(R u65 Z849 65),(R Z5598 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),Z7060,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3261 u119 119) u125 125),Z5016⟩,⟨⟨(R u54 Z1083 54),(R Z5712 u102 102),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2332,(R Z7650 u28 28),Z2332,Z2332⟩,Z3614,(R Z5261 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5301,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z5742 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7760 u28 28),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3733⟩,⟨⟨Z450,Z5401,Z450,Z450⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6194 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2623,Z4308⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5521 u93 93) u100 100) u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R Z6829 u28 28),Z1729,Z1729⟩,Z3018,(R Z4954 u100 100)⟩,⟨⟨Z908,Z5631,Z908,Z908⟩,⟨(R u121 Z2123 121),Z7197,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355,Z5050⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5328 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1245 57),Z5774,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2449,Z3823⟩,⟨⟨(R u76 Z481 76),Z5433,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1584,(R (R Z6566 u28 28) u119 119),Z1584,Z1584⟩,Z2674,(R Z4474 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5543 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u100 100),Z6854,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z3056 121),(R Z4979 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5661 u100 100) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2202,Z7418,Z2202,Z2202⟩,Z3458,Z5221⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5352 u100 100) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1336,Z5817,Z1336,Z1336⟩,(R u108 Z2498 108),Z3864⟩,⟨⟨Z535,(R Z5463 u102 102),Z535,Z535⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6737,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2789 54) 62),Z4592⟩,⟨⟨Z800,(R Z5575 u93 93),Z800,Z800⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),(R Z6936 u28 28),(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,(R u126 Z3206 126),(R Z5001 u100 100)⟩,⟨⟨(R u84 Z1019 84),(R Z5687 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7526 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3569,Z5246⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5374,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1421,Z5868,Z1421,Z1421⟩,(R u54 Z2567 54),Z4082⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5488,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1672 1),Z6782,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),Z4931⟩,⟨⟨Z864,(R Z5602 u102 102),Z864,Z864⟩,⟨(R u71 Z2021 71),Z7074,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3293 126),Z5022⟩,⟨⟨(R u54 Z1095 54),(R Z5718 u102 102),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2344 u125 125),(R Z7694 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619,(R Z5267 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5313 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z5753,Z1182,Z1182⟩,⟨Z2431,Z7769,Z2431,Z2431⟩,Z3741⟩,⟨⟨Z460,Z5407,Z460,Z460⟩,⟨(R u126 Z1539 126),Z6322,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2637,Z4334⟩,⟨⟨Z693,(R (R Z5526 u93 93) u100 100),Z693,Z693⟩,⟨(R (R Z1760 u100 100) u102 102),Z6834,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u57 Z3022 57),Z4959⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5637,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2131,(R Z7255 u28 28),Z2131,Z2131⟩,Z3422,Z5198⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5333 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),Z5788,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3833⟩,⟨⟨Z486,Z5441,Z486,Z486⟩,⟨Z1589,Z6634,Z1589,Z1589⟩,(R u84 Z2696 84),(R Z4492 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5550 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6866,Z1821,Z1821⟩,(R u121 Z3060 121),Z4984⟩,⟨⟨(R u84 Z1007 84),(R Z5666 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z2217 108),Z7437,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3495,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5356 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,(R u57 Z2521 57),Z3880⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5471,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1640,Z6743,Z1640,Z1640⟩,(R u120 Z2921 120),Z4644⟩,⟨⟨(R u1 Z817 1),(R Z5588 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),Z6941,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3228,(R Z5005 u102 102)⟩,⟨⟨Z1023,(R Z5693 u100 100),Z1023,Z1023⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7589 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3575,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5381,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u76 Z1426 76),Z5986,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2584 u58 58),Z4116⟩,⟨⟨(R Z646 u93 93),Z5494,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),Z6786,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2951 121),Z4939⟩,⟨⟨(R Z887 u20 20),Z5608,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u120 Z2064 120),Z7120,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 (R u120 Z3304 120) 126),Z5029⟩,⟨⟨Z1107,(R Z5724 u102 102),Z1107,Z1107⟩,⟨(R u126 Z2377 126),(R Z7736 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3656,Z5271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5285,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),(R Z5731 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 Z2393 126),(R Z7746 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R u1 Z398 1),Z5390,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6022,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2612 u118 118),Z4246⟩,⟨⟨Z653,(R (R Z5509 u93 93) u100 100),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z6796 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2962 121),Z4945⟩,⟨⟨(R u84 Z901 84),Z5615,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2095 57),Z7150,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322,Z5036⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1219 84),Z5762,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2439,Z7789,Z2439,Z2439⟩,Z3760⟩,⟨⟨(R u76 Z469 76),(R Z5421 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 Z1546 126),Z6422,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2662 u119 119),(R Z4402 u93 93)⟩,⟨⟨Z701,(R (R Z5533 u93 93) u102 102),Z701,Z701⟩,⟨Z1765,(R Z6843 u28 28),Z1765,Z1765⟩,(R u57 Z3033 57),(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u84 Z952 84),Z5652,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7299,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3430,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5341 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5796,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2482,Z3854⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5453 u100 100),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1602 u93 93),Z6714,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u120 (R u84 Z2705 84) 120),(R Z4516 u102 102)⟩,⟨⟨Z774,(R Z5560 u93 93),Z774,Z774⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4991 u100 100) u102 102)⟩,⟨⟨(R u84 Z1012 84),(R Z5675 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z2224 108),Z7461,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3519,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5365 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z5841,Z1368,Z1368⟩,(R u121 Z2542 121),Z3886⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5476,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1654,Z6757,Z1654,Z1654⟩,(R u120 (R (R Z2926 u118 118) u119 119) 120),Z4686⟩,⟨⟨(R u65 Z843 65),(R Z5593 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u54 Z1936 54),(R Z6998 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z3258 u119 119) u125 125),Z5013⟩,⟨⟨(R Z1070 u93 93),(R Z5709 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7595 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3595,(R Z5258 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u118 118),(R Z5737 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2404,(R Z7752 u28 28),Z2404,Z2404⟩,Z3716⟩,⟨⟨(R u65 Z431 65),Z5396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),Z6082,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2617,Z4282⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5514 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R Z6808 u28 28),Z1723,Z1723⟩,(R u126 (R u121 Z2996 121) 126),Z4951⟩,⟨⟨(R u84 Z905 84),Z5625,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2117 121),(R Z7178 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,Z5042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5325,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,Z5768,Z1235,Z1235⟩,Z2444,Z3776⟩,⟨⟨(R u76 Z478 76),(R Z5429 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1557,(R Z6542 u28 28),Z1557,Z1557⟩,Z2666,Z4432⟩,⟨⟨(R u71 Z733 71),(R (R Z5537 u93 93) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1802,Z6848,Z1802,Z1802⟩,(R u121 Z3047 121),(R Z4974 u93 93)⟩,⟨⟨(R u84 Z998 84),(R (R Z5656 u100 100) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2187,(R Z7401 u28 28),Z2187,Z2187⟩,Z3452,Z5214⟩⟩,⟨⟨⟨Z247,Z5347,Z247,Z247⟩,⟨Z1319,Z5806,Z1319,Z1319⟩,(R u108 Z2491 108),Z3861⟩,⟨⟨(R u76 Z525 76),(R Z5458 u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1606,Z6724,Z1606,Z1606⟩,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z4560⟩,⟨⟨(R u76 Z790 76),(R Z5570 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1839 u44 44),Z6923,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z3202 126),(R Z4996 u100 100)⟩,⟨⟨(R u84 Z1016 84),(R Z5681 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z2271 108),Z7472,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3563,Z5240⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5371 u102 102),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,Z2560,(R Z4074 u100 100)⟩,⟨⟨Z599,Z5483,Z599,Z599⟩,⟨Z1658,(R Z6769 u28 28),Z1658,Z1658⟩,(R u57 Z2940 57),(R Z4925 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5599 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),Z7061,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3263 u119 119) u125 125),Z5019⟩,⟨⟨(R u54 Z1086 54),(R Z5715 u102 102),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2336,(R Z7689 u28 28),Z2336,Z2336⟩,Z3615,(R Z5262 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R Z5745 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2428,(R Z7761 u28 28),Z2428,Z2428⟩,Z3735⟩,⟨⟨Z457,Z5402,Z457,Z457⟩,⟨(R (R Z1470 u30 30) u61 61),Z6306,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2626,(R Z4322 u100 100)⟩,⟨⟨Z681,(R (R Z5523 u93 93) u100 100),Z681,Z681⟩,⟨Z1746,Z6830,Z1746,Z1746⟩,(R u57 Z3019 57),(R Z4955 u102 102)⟩,⟨⟨Z909,Z5632,Z909,Z909⟩,⟨(R u121 Z2125 121),(R Z7217 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3412,Z5056⟩⟩,⟨⟨⟨Z87,(R (R Z5329 u93 93) u102 102),Z87,Z87⟩,⟨(R u57 Z1248 57),Z5777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2450,Z3824⟩,⟨⟨(R u76 Z482 76),Z5435,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1585,Z6602,Z1585,Z1585⟩,Z2680,(R Z4478 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5544 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u100 100),Z6861,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z3057 121),(R Z4980 u102 102)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5662 u100 100) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2207,(R Z7424 u28 28),Z2207,Z2207⟩,Z3488,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5353 u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1337,Z5818,Z1337,Z1337⟩,Z2504,Z3866⟩,⟨⟨Z545,Z5465,Z545,Z545⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2790 54) 62),Z4594⟩,⟨⟨(R u76 Z803 76),(R Z5576 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u117 Z1909 117),Z6937,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3209 126),(R Z5002 u102 102)⟩,⟨⟨(R u84 Z1020 84),(R Z5688 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7568 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3570,(R (R Z5247 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5375,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u84 Z1422 84),Z5954,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u54 Z2572 54),Z4084⟩,⟨⟨Z629,Z5489,Z629,Z629⟩,⟨(R u65 Z1689 65),(R Z6783 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),Z4932⟩,⟨⟨Z873,(R Z5603 u102 102),Z873,Z873⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,(R u126 Z3294 126),Z5023⟩,⟨⟨Z1103,(R Z5719 u102 102),Z1103,Z1103⟩,⟨(R Z2345 u125 125),Z7715,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1196 8),Z5754,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2433,Z7771,Z2433,Z2433⟩,Z3756⟩,⟨⟨(R Z461 u12 12),Z5411,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1541 126),Z6342,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2642,Z4342⟩,⟨⟨Z695,(R (R Z5527 u93 93) u100 100),Z695,Z695⟩,⟨(R (R Z1761 u100 100) u102 102),Z6837,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z3029 57),Z4960⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5638,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2136,Z7258,Z2136,Z2136⟩,Z3424,Z5200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5334 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z5789,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3835⟩,⟨⟨Z491,Z5442,Z491,Z491⟩,⟨Z1597,Z6646,Z1597,Z1597⟩,(R u120 Z2697 120),(R Z4494 u100 100)⟩,⟨⟨Z754,(R Z5551 u93 93),Z754,Z754⟩,⟨Z1822,Z6881,Z1822,Z1822⟩,Z3069,Z4985⟩,⟨⟨(R u84 Z1008 84),(R Z5667 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z2219 108),(R Z7444 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3501,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5357 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,Z5827,Z1341,Z1341⟩,(R u57 Z2522 57),Z3881⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5472,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1642,Z6746,Z1642,Z1642⟩,(R u120 Z2922 120),Z4654⟩,⟨⟨(R u1 Z821 1),(R Z5589 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u54 Z1927 54),(R Z6961 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R Z3232 u61 61) u64 64),(R Z5006 u102 102)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z5696 u100 100),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨Z2295,(R Z7590 u28 28),Z2295,Z2295⟩,Z3579,(R Z5251 u100 100)⟩⟩,⟨⟨⟨Z387,Z5382,Z387,Z387⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5990 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2602,(R Z4206 u100 100)⟩,⟨⟨(R Z649 u93 93),Z5497,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1698 65),Z6787,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),(R Z4940 u100 100)⟩,⟨⟨(R Z890 u20 20),Z5609,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z7130 u28 28),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,(R u126 (R u120 Z3305 120) 126),Z5030⟩,⟨⟨Z1108,(R Z5725 u102 102),Z1108,Z1108⟩,⟨(R u126 Z2380 126),(R Z7738 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663,Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5286,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R Z5732 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2396 u102 102),(R (R Z7747 u28 28) u119 119),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3712⟩,⟨⟨(R u65 Z418 65),Z5391,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),(R Z6062 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2613,Z4248⟩,⟨⟨Z654,(R (R Z5510 u93 93) u102 102),Z654,Z654⟩,⟨Z1706,Z6798,Z1706,Z1706⟩,(R u121 Z2963 121),Z4946⟩,⟨⟨(R u84 Z902 84),Z5616,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2097 57),Z7153,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3323,Z5037⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5320,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5763,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2440,(R Z7802 u119 119),Z2440,Z2440⟩,Z3762⟩,⟨⟨(R u76 Z470 76),(R Z5423 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1547 u93 93),(R Z6446 u119 119),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2663,(R Z4416 u93 93)⟩,⟨⟨Z702,(R (R Z5534 u93 93) u102 102),Z702,Z702⟩,⟨Z1767,(R Z6845 u28 28),Z1767,Z1767⟩,(R u57 Z3034 57),(R Z4969 u93 93)⟩,⟨⟨Z958,(R (R Z5653 u100 100) u102 102),Z958,Z958⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7300,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3445,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5342,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5800,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u108 Z2485 108),Z3858⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5454 u102 102),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1603 u93 93),Z6715,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u84 Z2707 84),(R Z4526 u102 102)⟩,⟨⟨(R u8 Z778 8),(R Z5564 u93 93),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1831,Z6894,Z1831,Z1831⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4992 u100 100)⟩,⟨⟨(R u84 Z1013 84),(R Z5678 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z2225 108),Z7463,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3521,Z5237⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5366 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1374,Z5842,Z1374,Z1374⟩,(R u121 (R u117 Z2544 117) 121),Z4060⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5480,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1655,Z6759,Z1655,Z1655⟩,(R u120 (R (R Z2927 u118 118) u119 119) 120),Z4688⟩,⟨⟨(R u65 Z845 65),(R Z5596 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1940 54),(R Z6999 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z3259 u119 119) u125 125),Z5014⟩,⟨⟨Z1076,(R Z5710 u102 102),Z1076,Z1076⟩,⟨(R (R Z2320 u46 46) u61 61),Z7605,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3596,(R Z5259 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),(R Z5738 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2407,(R (R Z7753 u28 28) u119 119),Z2407,Z2407⟩,Z3719⟩,⟨⟨Z436,Z5397,Z436,Z436⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6094,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2619,Z4284⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5515 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,Z6816,Z1724,Z1724⟩,(R u126 (R u121 Z2997 121) 126),(R Z4952 u93 93)⟩,⟨⟨(R u84 Z906 84),Z5626,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2119 121),(R Z7192 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3339,Z5045⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),Z5772,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2446,Z3789⟩,⟨⟨(R u76 Z479 76),(R Z5431 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1560,(R Z6550 u28 28),Z1560,Z1560⟩,Z2668,Z4450⟩,⟨⟨(R u71 Z739 71),(R (R Z5540 u93 93) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u100 100),Z6849,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3048 121),(R Z4977 u93 93)⟩,⟨⟨(R u84 Z999 84),(R (R Z5657 u100 100) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2189,Z7406,Z2189,Z2189⟩,Z3454,Z5215⟩⟩,⟨⟨⟨Z290,Z5350,Z290,Z290⟩,⟨Z1320,Z5810,Z1320,Z1320⟩,Z2495,Z3862⟩,⟨⟨(R u76 Z526 76),(R Z5459 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1614,Z6732,Z1614,Z1614⟩,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z4566⟩,⟨⟨(R u76 Z796 76),(R Z5571 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1844 u44 44),Z6924,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 Z3203 126),(R Z4997 u100 100)⟩,⟨⟨(R u84 Z1017 84),(R Z5685 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7481,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3564,Z5241⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5372 u102 102),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1391,Z5856,Z1391,Z1391⟩,(R u54 Z2561 54),(R Z4078 u102 102)⟩,⟨⟨Z605,Z5486,Z605,Z605⟩,⟨(R u1 Z1663 1),Z6779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2941 57),(R Z4926 u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5600 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R Z7072 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3291 126),Z5020⟩,⟨⟨(R u54 Z1089 54),(R Z5716 u102 102),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2339,(R Z7690 u28 28),Z2339,Z2339⟩,Z3616,(R Z5263 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),(R Z5746 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2429,(R (R Z7762 u28 28) u119 119),Z2429,Z2429⟩,Z3737⟩,⟨⟨Z458,Z5403,Z458,Z458⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6310 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2629,(R Z4328 u102 102)⟩,⟨⟨Z684,(R (R Z5524 u93 93) u100 100),Z684,Z684⟩,⟨Z1758,Z6831,Z1758,Z1758⟩,(R u57 Z3020 57),Z4956⟩,⟨⟨Z915,Z5633,Z915,Z915⟩,⟨(R u121 Z2126 121),(R Z7252 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5330 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1265 121),Z5778,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2452,Z3825⟩,⟨⟨Z483,Z5436,Z483,Z483⟩,⟨Z1586,Z6610,Z1586,Z1586⟩,(R u120 Z2693 120),(R Z4486 u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5545 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,(R Z6862 u119 119),Z1817,Z1817⟩,(R u121 Z3058 121),Z4981⟩,⟨⟨(R u84 Z1003 84),(R Z5664 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2210 u44 44),(R Z7434 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3489,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R Z5354 u100 100),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1338,Z5821,Z1338,Z1338⟩,Z2507,Z3868⟩,⟨⟨(R u76 Z574 76),Z5466,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1633,Z6740,Z1633,Z1633⟩,(R u62 (R u54 Z2792 54) 62),Z4602⟩,⟨⟨(R Z808 u72 72),(R Z5586 u93 93),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u117 Z1911 117),Z6938,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z5003 u102 102)⟩,⟨⟨(R u84 Z1021 84),(R Z5691 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7578 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3572,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z5376,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u76 Z1423 76),Z5962,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u54 Z2573 54),Z4092⟩,⟨⟨Z632,Z5492,Z632,Z632⟩,⟨(R u65 Z1692 65),Z6784,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4937⟩,⟨⟨Z882,(R Z5606 u102 102),Z882,Z882⟩,⟨Z2041,(R Z7097 u28 28),Z2041,Z2041⟩,(R u126 (R u120 Z3301 120) 126),Z5024⟩,⟨⟨Z1104,(R Z5720 u102 102),Z1104,Z1104⟩,⟨(R Z2346 u125 125),(R Z7733 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3647,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5315 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1212 120),Z5755,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2435,Z7774,Z2435,Z2435⟩,Z3757⟩,⟨⟨(R Z462 u12 12),Z5417,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1542 126),Z6370,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2647,Z4348⟩,⟨⟨Z696,(R (R Z5530 u93 93) u100 100),Z696,Z696⟩,⟨(R Z1762 u100 100),(R Z6839 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3030 57),Z4965⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5641,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2145,Z7267,Z2145,Z2145⟩,Z3425,Z5201⟩⟩,⟨⟨⟨Z141,(R Z5335 u93 93),Z141,Z141⟩,⟨(R u121 Z1277 121),Z5790,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2478 u46 46) u64 64),Z3837⟩,⟨⟨Z493,(R (R Z5443 u100 100) u102 102),Z493,Z493⟩,⟨Z1598,(R Z6650 u119 119),Z1598,Z1598⟩,(R u120 (R u84 Z2699 84) 120),(R Z4506 u100 100)⟩,⟨⟨Z758,(R Z5552 u93 93),Z758,Z758⟩,⟨Z1824,(R Z6883 u119 119),Z1824,Z1824⟩,Z3071,Z4986⟩,⟨⟨(R u84 Z1009 84),(R Z5670 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 Z2220 108),(R Z7446 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3503,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5362 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5831,Z1358,Z1358⟩,(R u121 Z2535 121),Z3882⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5473,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1646,Z6749,Z1646,Z1646⟩,(R u120 Z2923 120),Z4666⟩,⟨⟨(R u1 Z823 1),(R Z5590 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1930 54),(R Z6982 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R Z3233 u61 61) u64 64),(R Z5010 u102 102)⟩,⟨⟨(R u117 Z1053 117),(R Z5697 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2308,(R Z7591 u28 28),Z2308,Z2308⟩,Z3589,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5384,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1429 84),Z5998,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2607 u118 118),(R Z4210 u102 102)⟩,⟨⟨(R Z650 u93 93),Z5498,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1700 65),Z6788,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),(R Z4941 u102 102)⟩,⟨⟨(R u84 Z891 84),Z5610,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2083,(R Z7132 u28 28),Z2083,Z2083⟩,(R u126 Z3306 126),Z5031⟩,⟨⟨Z1110,(R Z5726 u102 102),Z1110,Z1110⟩,⟨(R u126 Z2384 126),(R Z7739 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3668,Z5277⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23921 ok23921)
