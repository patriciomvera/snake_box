import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295883) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 7379508363183486566428) (lf 11611185285) (lf 11611185285)) (node (lf 114362699792580) (lf 7896107289032050409536) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023603) (lf 999880487445659668) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 1026930675532202056) (lf 1400971) (lf 1400971)) (node (lf 8707655931444491223180) (lf 8486529180390187106332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728659) (lf 1026940568519524428) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 999887084515426336) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 131949851967499) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 819754096684089396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123710025195735) (lf 7305586267904576503816) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 12885524544) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 1008906378532192310) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191)) (lf 1138746))) (node (node (node (lf 1597575) (lf 1116991671687872523) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 8855256896282189807644) (lf 12282355879) (lf 12282355879)) (node (lf 5167947789) (lf 8855419045659984740416) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 1071939182068957206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 126450682920971) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 8412697199984778100822) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 12349390886) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 10470015004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 9150485879449511854132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338081) (lf 93467615510536) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 13556711498) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884652048) (lf 136352864600136) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 130857723248810) (lf 93467883945996) (lf 130857723248810) (lf 130857723248810)) (lf 15301640203))) (node (node (node (lf 9463472261) (lf 100064014286859) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 8486367050803601473564) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972619) (lf 1080973869248512072) (lf 14966972619) (lf 14966972619)) (node (lf 17181909176) (lf 8191147086930162090010) (lf 17181909176) (lf 17181909176))) (node (node (lf 2214731789) (lf 1080981565829988363) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 1549291054346977352) (lf 8486529214475047567450) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3375405) (lf 936845485422542896) (lf 3375405) (lf 3375405))) (node (node (lf 8043492070650799079562) (lf 105565196386356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 8486484157588052852788) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (lf 3424627)) (node (node (lf 1008911880453062800) (lf 14362329174) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98530627489893313900199942) (lf 1008916274136809530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343)) (lf 85771235573788))) (node (node (node (lf 1122439) (lf 105558217064459) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1080949679992700956) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178546321) (lf 9150593976835685220424) (lf 132505178546321) (lf 132505178546321)) (node (lf 1157561459784024256) (lf 7674638256163890004000) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 11879587985) (lf 119856096591962) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8855419034664868462636) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 1080989263351119972) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391803) (lf 891820491110137924) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638235) (lf 123157516910646) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 7305577262904345001996) (lf 195719848296484) (lf 195719848296484)) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1008926169741606970) (lf 1646665) (lf 1646665)) (node (lf 132507191877809) (lf 693635712381304852) (lf 132507191877809) (lf 132507191877809)) (lf 1080949681804935196)))) (node (node (node (node (lf 548875) (lf 98959939239947) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 8412526031313100505116) (lf 15369281669) (lf 15369281669)) (node (lf 114362699776136) (lf 963875879145537600) (lf 114362699776136) (lf 114362699776136)) (node (lf 135255098540210) (lf 792716003695263766) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1026943867054456908) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 855777398694952996) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362289686) (lf 1008905279020417076) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123710025162911) (lf 84671522357256) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244369) (lf 114362363281476) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 125357211287616) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 8265105215404137693238) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071983720075411622) (lf 720652912099065868) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 13422878792))) (node (node (node (lf 1335443) (lf 900819990092513334) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 900805692213379100) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 1008911878103760960) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 6493974574551758274586) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 136347495530507) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 94563100737580) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 8486511197877514797142) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 855780697632538666) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 109962706092076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 1008905279020564532) (lf 12416639157) (lf 12416639157)) (node (lf 6510288929) (lf 999900281473581064) (lf 6510288929) (lf 6510288929)) (node (lf 3457381) (lf 122059750096976) (lf 3457381) (lf 3457381))) (node (node (lf 106113677910173) (lf 15033172044) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 105558217064506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974509) (lf 101164465717260) (lf 1974509) (lf 1974509)) (lf 16107044875))) (node (node (node (lf 10000375941) (lf 5100748811) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 900805692481929244) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040845519) (lf 8265105225299742343240) (lf 16040845519) (lf 16040845519)) (node (lf 17181802684) (lf 936853186433122330) (lf 17181802684) (lf 17181802684))) (node (node (lf 3288473609) (lf 117657073336406) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 6376087635) (lf 9150621008329054142554) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 12752191576) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8412724202890844700724) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 111059801817096) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1117002666804314170) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911055) (lf 9395961868) (lf 16040911055) (lf 16040911055)) (lf 963856091224653852))) (node (node (node (lf 1188959098322862084) (lf 981890277923356683) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510458404) (lf 9150548916650155622428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080978823360086160) (lf 1026930674659786824) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3219847) (lf 101165807894560) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 1117015862219309152) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1008900882987483180) (lf 29140480991253) (lf 29140480991253)) (node (lf 745501) (lf 76974940848136) (lf 745501) (lf 745501)) (node (lf 3522875) (lf 108864402554950) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 12885426234) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421881) (lf 8486367065097252634678) (lf 106115691421881) (lf 106115691421881)) (node (lf 129757741858980) (lf 7305586270103599759372) (lf 129757741858980) (lf 129757741858980)) (lf 10470121500)) (node (node (lf 55528894341157) (lf 16644030584) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 119855223881786) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153054011731837104) (lf 7305631310497920057364) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 85771236130844)))) (node (node (node (node (lf 1106053) (lf 963869285364187188) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 810733703289798684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198019) (lf 1035933474257207360) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 891817189890899990) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 117656804573260) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 1720468) (lf 1035953265466703948) (lf 1720468) (lf 1720468)) (node (lf 3293455) (lf 792723700276658212) (lf 3293455) (lf 3293455))) (node (node (lf 10537312403) (lf 109961632350236) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 8043645206227906461748) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265145767599913156766) (lf 7305649318299359805448) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227993) (lf 936857580050448454) (lf 3227993) (lf 3227993))) (node (node (lf 14966579355) (lf 12885934144) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8855419040162426601526) (lf 4765294659) (lf 4765294659)) (node (lf 16040960227) (lf 90169349013516) (lf 16040960227) (lf 16040960227)) (lf 14362402902))) (node (node (node (lf 872488965) (lf 1008906378532012039) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 1026906483658801180) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 720660608680460314) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 981902375571374166) (lf 1302663) (lf 1302663)) (node (lf 62125695672337) (lf 1035922479140782124) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108003719927611542) (lf 1026938371241181270) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309861) (lf 12349423658) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1116991671688069172) (lf 12953526453) (lf 12953526453)) (node (lf 123710025113761) (lf 936853185225162760) (lf 123710025113761) (lf 123710025113761)) (lf 3457383)) (node (node (lf 123705863938193) (lf 16643981388) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495683) (lf 1026926274868150330) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 909831587729326092) (lf 16175177901) (lf 16175177901)) (lf 16644137080))) (node (node (node (lf 13221666949) (lf 119856096297018) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 8412616103305648078876) (lf 32438613270563) (lf 32438613270563)) (node (lf 62128917192781) (lf 9150548940839411433544) (lf 62128917192781) (lf 62128917192781)) (node (lf 210015244632158) (lf 108861986488346) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 5436219409) (lf 1026940571136852058) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1035922479140929580) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8855464099248444571744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 13289062470) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 8486529193584326639668) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 999873890375893000) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 123151745384506) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856716849) (lf 7305586274501646270484) (lf 62129856716849) (lf 62129856716849)) (lf 981870490002604060))) (node (node (node (lf 900799099506311300) (lf 105561572507659) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 8855419025868775440412) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1117002667207360584) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 936853186835775520) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1035922480751755308) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567305452923486236) (lf 7305577260705321746440) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440961) (lf 13557547082) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413228692) (lf 14630469690) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744825) (lf 8043681236124437119030) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808365607) (lf 828747003226963980) (lf 61029808365607) (lf 61029808365607)) (lf 12080021511)) (node (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 1035953265466703930) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011597390000) (lf 999900282278887444) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 94563100622859)))) (node (node (node (node (lf 1597573) (lf 1035926879402246196) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8043600157037493141532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996941) (lf 8412679173491640680512) (lf 5167996941) (lf 5167996941)) (node (lf 8523800631) (lf 8191246163922941165590) (lf 8523800631) (lf 8523800631))) (node (node (lf 774704907479523466) (lf 123151745384459) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 819749694074175532) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 126452293746764) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 12752027684) (lf 3162391) (lf 3162391))) (node (node (lf 12147990677) (lf 123155772080156) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 7896107282434980642868) (lf 135802505322663) (lf 135802505322663)) (node (lf 1004422578034032798) (lf 6494001586253917896712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211615) (lf 13288276038) (lf 3211615) (lf 3211615))) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 8486511180285328752694) (lf 13624713411) (lf 13624713411)) (node (lf 16040878251) (lf 855777397084340236) (lf 16040878251) (lf 16040878251)) (lf 15033171975))) (node (node (node (lf 2483134469) (lf 1026920777309929483) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 864776895462899740) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 981894675969966152) (lf 14027448519) (lf 14027448519)) (node (lf 17181909238) (lf 855777398023864346) (lf 17181909238) (lf 17181909238))) (node (node (lf 1695903) (lf 1008923970718318603) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 864785691555921964) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 8412724223781565628506) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 999900284157935664) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780468) (lf 8412679166894570913844) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709957996704) (lf 7305793433487435923464) (lf 123709957996704) (lf 123709957996704)) (lf 3457393)) (node (node (lf 1008894837821505680) (lf 125358687682646) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543813) (lf 105561572507706) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574799) (lf 12751831052) (lf 69826572574799) (lf 69826572574799)) (lf 810733698323546119))) (node (node (node (lf 73735) (lf 125351036928011) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 981870486714155036) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595529) (lf 8855419050058031251528) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249018049) (lf 10335485978) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 1117012563415990362) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 963864886713696300) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1117015861346893920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 122058139484248) (lf 3408183) (lf 3408183))) (node (node (lf 2214830093) (lf 105565330604086) (lf 2214830093) (lf 2214830093)) (node (lf 105565935550622) (lf 100060658876470) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 130851011411976) (lf 55531981545509) (lf 55531981545509)) (lf 3359103)) (node (node (lf 12013854883) (lf 131956697071716) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 136347495530554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192107217) (lf 6493947549655459119124) (lf 132507192107217) (lf 132507192107217)) (lf 1026906486276390940))) (node (node (node (lf 352267) (lf 963880277192015883) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 8486511165991677591580) (lf 97318390243469) (lf 97318390243469)) (node (lf 12470404365078690807826) (lf 1080981565829988428) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3178761) (lf 108862389141536) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 125353386295396) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 8043600170231632674868) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 81372987424776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178821) (lf 122058542137432) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 16107044922) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 9150485880549023481910) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526599) (lf 7674539165976971395084) (lf 131407143526599) (lf 131407143526599)) (lf 12214919222)) (node (node (lf 99517413499043) (lf 774704906270769180) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614661) (lf 1080990361923141690) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 12751896596) (lf 679987) (lf 679987)) (lf 1008900880973791239))))) (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 810733699934355484) (lf 15369347237) (lf 15369347237)) (node (lf 936859236700815496) (lf 8412616123096857378880) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 9932832788) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 1035937874786959432) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486540) (lf 8855464061865049227292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1035947767908483148) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 10738139168) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 136347898544135) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 900818886352912436) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123710025195727) (lf 675614716802023432) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457353) (lf 891820484265033796) (lf 3457353) (lf 3457353))) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 1026920777310109750) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 855771899526119436) (lf 135805189808295) (lf 135805189808295)) (lf 12886007872))) (node (node (node (lf 1204363) (lf 98965107228724) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 9150404801462079504412) (lf 15503581351) (lf 15503581351)) (node (lf 12248998395249496195084) (lf 8412724209487914467392) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130743) (lf 122055857782806) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 131948912148491) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 819749698637578284) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8486484176279750525014) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 12752044070) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 98967589650476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 900818889976905780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 7305703361494888349704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375461) (lf 999913472794493008) (lf 3375461) (lf 3375461))) (node (node (lf 87046201075363972919820304) (lf 13422805064) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 1035927978309894198) (lf 15235342531) (lf 15235342531)) (node (lf 130857723052202) (lf 855780695619272716) (lf 130857723052202) (lf 130857723052202)) (lf 15301959780))) (node (node (node (lf 10000343173) (lf 105557411708939) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 8855301932278463594524) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714443) (lf 1117002666804346952) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 999900282681540634) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 1117010364392734806) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248956297302) (lf 8855464095949909688410) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3391789) (lf 11811881008) (lf 3391789) (lf 3391789))) (node (node (lf 981871590655615114) (lf 109963242962996) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559221) (lf 8855419039062914973748) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 891787498916200456) (lf 6913040483) (lf 6913040483)) (lf 3539315)) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1026930672914726970) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194319) (lf 111060070252556) (lf 16175194319) (lf 16175194319)) (lf 864776894657298443))) (node (node (node (lf 1237127) (lf 105562445021248) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1116978477548535836) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 1008916276150272072) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162371) (lf 792721501253402656) (lf 3162371) (lf 3162371))) (node (node (lf 14027071633) (lf 1026943867054456843) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 1117018060370149476) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440955) (lf 107764890927172) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 125356540198966) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369008) (lf 8043645207327418089526) (lf 21475369008) (lf 21475369008)) (node (lf 125909316706469) (lf 666609716570521612) (lf 125909316706469) (lf 125909316706469)) (lf 3539327)) (node (node (lf 1351717) (lf 15436071014) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1026940568519524410) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057660081) (lf 8191048004439824875540) (lf 132507057660081) (lf 132507057660081)) (lf 1116978477548142603)))) (node (node (node (node (lf 286739) (lf 900818890580885556) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 8486313007608072929308) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 981890277923455040) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 104465953898518) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 1117002668079775816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1116978477951549468) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1035951066443415628) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 765702102512386084) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1026919677798334516) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245099727) (lf 7305631303900850290696) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162451) (lf 999906875724726340) (lf 3162451) (lf 3162451))) (node (node (lf 14966595743) (lf 126456722931776) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 8412679167994082541622) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108012517094375590) (lf 8781370831999322030092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 13422362635))) (node (node (node (lf 1597587) (lf 963870384875814966) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 85767007715356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 855771900465643546) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302667) (lf 136348770959436) (lf 1302667) (lf 1302667)) (node (lf 62125695688749) (lf 981879282807029804) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951430) (lf 8855446079352376918102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244321) (lf 792726998811541546) (lf 3244321) (lf 3244321))) (node (node (lf 963857191810515078) (lf 11543347244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526455) (lf 1026919677798481972) (lf 12953526455) (lf 12953526455)) (node (lf 6510223393) (lf 12349145096) (lf 6510223393) (lf 6510223393)) (node (lf 3539301) (lf 14898937944) (lf 3539301) (lf 3539301))) (node (node (lf 123705863954589) (lf 15301640268) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 963875879145439290) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 999900281742016524) (lf 1941733) (lf 1941733)) (lf 16643981319))) (node (node (node (lf 11074117765) (lf 9328754746) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 7896107269240841109532) (lf 101166882259080) (lf 101166882259080)) (node (lf 1712209) (lf 8412679177889687191624) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 104463940124698) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957257) (lf 1008926169741606919) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 900814491930394668) (lf 16174817457) (lf 16174817457)) (node (lf 6376087579) (lf 1035947769519194202) (lf 6376087579) (lf 6376087579)) (node (lf 3211569) (lf 122058542874718) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 123157382692916) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 8486511179185817124916) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 936823495189987336) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 3422871587) (lf 136354072559706) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 109959619084346) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911023) (lf 1071933684510818316) (lf 16040911023) (lf 16040911023)) (lf 963856087935844363))) (node (node (node (lf 9740205138888510980100) (lf 981890281211904064) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 8265123215508996046876) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670224) (lf 9150620998433449492552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227907) (lf 999900283084193824) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 123154363039840) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 9150611975841031946284) (lf 169328347856932) (lf 169328347856932)) (node (lf 794701) (lf 5534689829625983565832) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 999907981678854214) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 13422362682) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421873) (lf 9150449851752004452406) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062975421309026468) (lf 6051225687487578062860) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 11543830572)) (node (node (lf 55528357404677) (lf 6641602571436743295004) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453641) (lf 1026943867054456890) (lf 44535120453641) (lf 44535120453641)) (node (lf 1085498367919390896) (lf 7674566191972782178324) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 819749693805658119)))) (node (node (node (node (lf 1138821) (lf 981883684142137396) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 819740897981153308) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1080969471202000960) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 104463671689238) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 117653516156939) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 8412526040109193527340) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 1080989262411497548) (lf 14094467220) (lf 14094467220)) (node (lf 3326223) (lf 96768029491236) (lf 3326223) (lf 3326223))) (node (node (lf 12147925139) (lf 10469605404) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 8265006135112823734324) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708973726) (lf 7453223270889304653832) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342681) (lf 8191291226307494019142) (lf 3342681) (lf 3342681))) (node (node (lf 12819095703) (lf 13422395464) (lf 12819095703) (lf 12819095703)) (node (lf 5570601027) (lf 9150566945342316298294) (lf 5570601027) (lf 5570601027)) (node (lf 16040960203) (lf 6272640659568023879692) (lf 16040960203) (lf 16040960203)) (lf 14630469639))) (node (node (node (lf 1409359877) (lf 1008906378532012043) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 1035913683047759900) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 1035933475868033088) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 6272631660065350516762) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433735) (lf 981902372551442443) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1080958476085575724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553853078) (lf 1035945570495938646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162407) (lf 104465013866538) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 125355869110316) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 98964502839348) (lf 136902151184565) (lf 136902151184565)) (node (lf 141302345490593) (lf 104462732165128) (lf 141302345490593) (lf 141302345490593)) (lf 3285391)) (node (node (lf 123708011454621) (lf 1032268) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543875) (lf 1035933474257109050) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 936853185493598220) (lf 15906676909) (lf 15906676909)) (lf 1106046))) (node (node (node (lf 13221798021) (lf 123151745236999) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8855337961075482624028) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192777) (lf 963880279876485192) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563640414) (lf 936833390794637338) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9731940489) (lf 1035947767908483083) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1116987273641558060) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287405265141786) (lf 1026943868799320160) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 13557497930) (lf 3473717) (lf 3473717))) (node (node (lf 1946378261) (lf 136351522422836) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372703) (lf 1026919679543509044) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859779) (lf 9127526408) (lf 1859779) (lf 1859779)) (lf 3187075)) (node (node (lf 12013838499) (lf 131956428636256) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 125351037075514) (lf 118211393151171) (lf 118211393151171)) (node (lf 202317723713616) (lf 8191029990041315360788) (lf 202317723713616) (lf 202317723713616)) (lf 1008892084880637963))) (node (node (node (lf 1138699) (lf 109960223096904) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 9150566931048665137180) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 981902372551442508) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 104464342777888) (lf 3482023) (lf 3482023))) (node (node (lf 5570224147) (lf 1080989263955099748) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 1116987274044571692) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7453151213295266594824) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 114361960693840) (lf 3473729) (lf 3473729))) (node (node (lf 846764701413228684) (lf 15033172026) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 8265042165009354391606) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 855768600991186956) (lf 61029808136231) (lf 61029808136231)) (lf 12080701492)) (node (node (lf 11611185315) (lf 8043555121041219354652) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1080989262411497530) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 12349243412) (lf 974947) (lf 974947)) (lf 963864887586111532)))) (node (node (node (node (lf 1138823) (lf 1035926877187244043) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 8264961085922410414108) (lf 11745419427) (lf 11745419427)) (node (lf 5436448837) (lf 963875881829974080) (lf 5436448837) (lf 5436448837)) (node (lf 7986798679) (lf 108861718052886) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907278172292) (lf 123154631229516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 65427317923927) (lf 1117024657037197388) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227927) (lf 108862657576996) (lf 3227927) (lf 3227927))) (node (node (lf 12147925125) (lf 125354795368476) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 8043681235024925491252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 747672310840082440) (lf 1843297) (lf 1843297)) (node (lf 3277151) (lf 1071965570348023878) (lf 3277151) (lf 3277151))) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 16040681643) (lf 7305676342096147333132) (lf 16040681643) (lf 16040681643)) (lf 15033491552))) (node (node (node (lf 2483200005) (lf 1080963973643681803) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 8043645193033766928412) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1008916274136842312) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477880) (lf 7674611231267590848538) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695919) (lf 1008923973604081750) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 8486511200076538052698) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 12349472816) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 11543756844) (lf 120407194837147) (lf 120407194837147)) (node (lf 172627285393450) (lf 963869284760207412) (lf 172627285393450) (lf 172627285393450)) (node (lf 140752589668512) (lf 7674728314962298044424) (lf 140752589668512) (lf 140752589668512)) (lf 3482023)) (node (node (lf 1008911880453079196) (lf 126458199326806) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 109956263641146) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574767) (lf 7305793435686459179020) (lf 69826572574767) (lf 69826572574767)) (lf 810733698323546123))) (node (node (node (lf 188423) (lf 125353654517818) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1008892084881031196) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353743) (lf 9150566955237920948296) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952545) (lf 8781650062872800903194) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 8265123224305089069100) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 1507416) (lf 3424567) (lf 3424567))) (node (node (lf 1946329101) (lf 109963377180726) (lf 1946329101) (lf 1946329101)) (node (lf 105565935485086) (lf 981884780365168694) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 5682263784414951669772) (lf 195719848542276) (lf 195719848542276)) (lf 3383707)) (node (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 8456339514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192107185) (lf 855768601528057876) (lf 132507192107185) (lf 132507192107185)) (lf 1035913683047514123))) (node (node (node (lf 614411) (lf 981894678989979720) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 8855446047466539712540) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761491) (lf 1117010363385823308) (lf 1761491) (lf 1761491)) (node (lf 3227913) (lf 936836689329520672) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 125352782102539) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 8264961099116549947444) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364451415) (lf 5682272789415183171592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293509) (lf 1556568) (lf 3293509) (lf 3293509))) (node (node (lf 2214846487) (lf 16643981370) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 900819989488533558) (lf 106115557105825) (lf 106115557105825)) (node (lf 127008828350631) (lf 693631314334793740) (lf 127008828350631) (lf 127008828350631)) (lf 12214255627)) (node (node (lf 125905692565667) (lf 6715425576528734748700) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1117019159478976570) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 7453376399873705295892) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 286725) (lf 94566456066059) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 8043591149838238384156) (lf 12148056197) (lf 12148056197)) (node (lf 110514207752328) (lf 9150485886046581620800) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 91269531746326) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1080973870792310856) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026906485403975708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1117012562409111628) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 1071944679627096096) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 136347898544139) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 98961147248692) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 82472499068936) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195211) (lf 108864805060676) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 1035927976699068470) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846534) (lf 7305631306099873546252) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12885426187))) (node (node (node (lf 1335435) (lf 98964502642699) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 819740902544556060) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 8486511185782886891584) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 6051252716781923729434) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 131950724382796) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 864785690750566444) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 9150566962934502342742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 108862791794726) (lf 3277083) (lf 3277083))) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 963869282075770932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 7453277314084833198088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391845) (lf 13959364688) (lf 3391845) (lf 3391845))) (node (node (lf 10625756967207516225552) (lf 14362001484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 129757540335786) (lf 792710506137124876) (lf 129757540335786) (lf 129757540335786)) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 109960223064122) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 9150449837458353291292) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 109959619117128) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 12349292570) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 117656804900950) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248486510664) (lf 1026940570264436826) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3440941) (lf 108864403341382) (lf 3440941) (lf 3440941))) (node (node (lf 981870491076804746) (lf 12080218164) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559213) (lf 9150566944242804670516) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1035937872303685690) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 8781587004781436207116) (lf 16175194287) (lf 16175194287)) (lf 85767007469579))) (node (node (node (lf 1368199) (lf 963875882433953856) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 85770363306012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670280) (lf 8855464086054305038408) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3187075) (lf 96767761055776) (lf 3187075) (lf 3187075))) (node (node (lf 14027202705) (lf 1080987063388209163) (lf 14027202705) (lf 14027202705)) (node (lf 819754100241744018) (lf 8486511174787770613804) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794715) (lf 1080990362862747750) (lf 794715) (lf 794715)) (node (lf 3473723) (lf 13154893892) (lf 3473723) (lf 3473723))) (node (node (lf 103914386186389) (lf 136351656640566) (lf 103914386186389) (lf 103914386186389)) (node (lf 21475368992) (lf 8265006136212335362102) (lf 21475368992) (lf 21475368992)) (node (lf 130307497435301) (lf 81373255860236) (lf 130307497435301) (lf 130307497435301)) (lf 117656804573195)) (node (node (lf 55528894275619) (lf 136355548954736) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 1035947767908483130) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303419117745) (lf 6272613642368306118676) (lf 141303419117745) (lf 141303419117745)) (lf 1116978478823964700)))) (node (node (node (node (lf 548883) (lf 98965106819124) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 8855247889082935050268) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 1008911876090331200) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 109960223506504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 7084360466799689891884) (lf 3288719399) (lf 3288719399)) (node (lf 14161584277) (lf 1117015860944044108) (lf 14161584277) (lf 14161584277)) (node (lf 3244303) (lf 93469494558756) (lf 3244303) (lf 3244303))) (node (node (lf 1243008891726479364) (lf 10469457948) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957911) (lf 1116991671687921716) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245099679) (lf 87970057289736) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359063) (lf 13154058308) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 131954281152576) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 963870384271835190) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720617126) (lf 855774098549407756) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1105996))) (node (node (node (lf 1597603) (lf 963870381587218443) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 981870486714007580) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 9060728908) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 1008900880973905964) (lf 35737416605713) (lf 35737416605713)) (node (lf 999917328870719638) (lf 9150593984532266614870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277089) (lf 96768432144426) (lf 3277089) (lf 3277089))) (node (node (lf 963870385950048390) (lf 117659287601196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 1035926877187440692) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287299617) (lf 882809989696618504) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359079) (lf 15972810840) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454623) (lf 15435874380) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 981890277923356730) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941677) (lf 12349177868) (lf 1941677) (lf 1941677)) (lf 16644104312))) (node (node (node (lf 13221601413) (lf 117656804573242) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8043681221830785957916) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 8486466154184659615816) (lf 53331750395977) (lf 53331750395977)) (node (lf 210015244697710) (lf 999903581216423962) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3288604689) (lf 1008926169741606923) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 981879282807177260) (lf 16174686353) (lf 16174686353)) (node (lf 6107586587) (lf 1117012562812010586) (lf 6107586587) (lf 6107586587)) (node (lf 3375413) (lf 1556664) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236557) (lf 125356405981236) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 9150593965840568942644) (lf 12684992669) (lf 12684992669)) (node (lf 1892579) (lf 8191291192222633558024) (lf 1892579) (lf 1892579)) (lf 3449251)) (node (node (lf 6644097059) (lf 14630764634) (lf 6644097059) (lf 6644097059)) (node (lf 118211393167559) (lf 117653516156986) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080995317645164718) (lf 130851279847436) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963856091493089308))) (node (node (node (lf 13490004101) (lf 1008911876090232843) (lf 13490004101) (lf 13490004101)) (node (lf 1351104630041640972) (lf 8412697168098940895260) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8855446076609906933904) (lf 1035937873914544200) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3252619) (lf 12349341728) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 123153758814219) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1026915281496997932) (lf 169328347856916) (lf 169328347856916)) (node (lf 794653) (lf 5682263782215928414216) (lf 794653) (lf 794653)) (node (lf 3375425) (lf 13289111622) (lf 3375425) (lf 3375425))) (node (node (lf 103914654638221) (lf 622650) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 900819986133090358) (lf 106115691421857) (lf 106115691421857)) (node (lf 129757741613220) (lf 6272586616372495335436) (lf 129757741613220) (lf 129757741613220)) (lf 11543085067)) (node (node (lf 55528894275589) (lf 6715389547731715719196) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 1117015860944044090) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445818464107209818288) (lf 720657310145576980) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819749693805658123)))) (node (node (node (node (lf 1204357) (lf 1008905281906409524) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 7379517370382741323804) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 1116998268757835840) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 999903580947988502) (lf 8523800679) (lf 8523800679))) (node (node (lf 702640716170477700) (lf 119852807847947) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 1605780) (lf 125352782102604) (lf 1605780) (lf 1605780)) (node (lf 3195157) (lf 999900283352629284) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 8412580087702768582708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708908190) (lf 90169080578056) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490139) (lf 114362497499206) (lf 3490139) (lf 3490139))) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 981884782781349942) (lf 5033746499) (lf 5033746499)) (node (lf 15906463915) (lf 91268860657676) (lf 15906463915) (lf 15906463915)) (lf 14630838362))) (node (node (node (lf 2483101701) (lf 1008906381418037302) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 1116978477548388380) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1116998269160849472) (lf 7449862223) (lf 7449862223)) (node (lf 25233924184) (lf 6493992588950267789338) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695879) (lf 981902375839809622) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 1116987273641410604) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 1080981566769725526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 999903582290165802) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 126455380754476) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8043744285419708792884) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 999903580008464392) (lf 141302345375905) (lf 141302345375905)) (lf 3375473)) (node (node (lf 123708011454609) (lf 119861129461846) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369576645) (lf 1080969471201902650) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 104463000600588) (lf 1957999) (lf 1957999)) (lf 1032203))) (node (node (node (lf 7231862348606289805445) (lf 123151745237003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 9150485866255372320796) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 101553310987325458780586000) (lf 8265123239698251857992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018097) (lf 8191291202118238208026) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715085) (lf 1080983764853276679) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 94566456328236) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522869) (lf 114361558040656) (lf 3522869) (lf 3522869))) (node (node (lf 18143888187405) (lf 12080627764) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1035926878798266420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859747) (lf 1071931485487562760) (lf 1859747) (lf 1859747)) (lf 3219847)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 126450682921018) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713584) (lf 6051225691885624573972) (lf 202317723713584) (lf 202317723713584)) (lf 1008892087766876188))) (node (node (node (lf 106507) (lf 109956263641099) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 981870489130188828) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 1008923970718318668) (lf 5839151171) (lf 5839151171)) (node (lf 3547567) (lf 999903581619077152) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 1117018060974129252) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447573) (lf 7379517383576880857140) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690034775) (lf 666607517547266056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 999913479236993104) (lf 3522881) (lf 3522881))) (node (node (lf 846763051944411276) (lf 15301640250) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 8412616117599299239990) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219142) (lf 7305604284502109274124) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 12080021515)) (node (node (lf 12148056227) (lf 8264916049926136627228) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 1117018059967332410) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 891817189756682260) (lf 974899) (lf 974899)) (lf 981879282806915079)))) (node (node (node (node (lf 1204359) (lf 1080962875676033076) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 8412535038512355262492) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 8265123235300205346880) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 8781541974282720559126) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 125353654517836) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 7379517379178834346028) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 131949851967564) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 11006574628) (lf 3277079) (lf 3277079))) (node (node (lf 810733704834072708) (lf 126454307012636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8412616116499787612212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338137) (lf 91268592222216) (lf 6510338137) (lf 6510338137)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1008906380545622070) (lf 15235326147) (lf 15235326147)) (node (lf 15235375275) (lf 7453250294686092181516) (lf 15235375275) (lf 15235375275)) (lf 15033171979))) (node (node (node (lf 4630683653) (lf 1116992772206690358) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 8265006121918684200988) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1026930672914759752) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477880) (lf 765696604954247194) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7600842271574581133446) (lf 1026938371845161046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686383) (lf 8265006130714777223212) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 9150593986731289870426) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 12752126000) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (node (lf 172627285393434) (lf 8265123228703135580212) (lf 172627285393434) (lf 172627285393434)) (node (lf 1153045214564843680) (lf 882780299661443080) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359091)) (node (node (lf 8265006124671624773776) (lf 131955757547606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 963880277192015930) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 891789697939456012) (lf 69826438291535) (lf 69826438291535)) (lf 810733704162213916))) (node (node (node (lf 319495) (lf 126450682773515) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1026906483658948636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353737) (lf 981894678385999944) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952513) (lf 855777398426517536) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879456905) (lf 119855828156506) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244874) (lf 1035953267077333092) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522871) (lf 14899675230) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397525) (lf 12214435894) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144030826654) (lf 1008906378532044854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 6272559594774731063308) (lf 195719848542244) (lf 195719848542244)) (lf 3408255)) (node (node (lf 12013887651) (lf 15301853284) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 1008923970718318650) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141303419363537) (lf 7305604288900155785236) (lf 141303419363537) (lf 141303419363537)) (lf 1035913685531148316))) (node (node (node (lf 1155211) (lf 1008916276754251848) (lf 1155211) (lf 1155211)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794259) (lf 117656200593484) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 114359947362336) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 8412535051706494795828) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364418639) (lf 6493929528659879837704) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227975) (lf 14899724382) (lf 3227975) (lf 3227975))) (node (node (lf 6375612447) (lf 1032250) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 963870381587398710) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 8191048000041778364428) (lf 135805726941383) (lf 135805726941383)) (lf 1105978)) (node (node (lf 125906229436579) (lf 810733698726395932) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614601) (lf 1117024657037197370) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023651) (lf 891794095985967124) (lf 2023651) (lf 2023651)) (lf 1035922481355735084))))) (node (node (node (node (node (lf 155659) (lf 819754091852234763) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 8264952078723155656732) (lf 15369412773) (lf 15369412773)) (node (lf 114362699792520) (lf 900825487046672448) (lf 114362699792520) (lf 114362699792520)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 1080973871060746312) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1035913684658733084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 119855223881804) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 130852622024736) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362289702) (lf 981883680853540916) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025162959) (lf 6493947543058389352456) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391821) (lf 936856480538820676) (lf 3391821) (lf 3391821))) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 100064014467126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846502) (lf 7674566187574735667212) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 13422362631))) (node (node (node (lf 1597579) (lf 864791188308672523) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 864776894657544220) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 6272613645666841002010) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 136348502523980) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 900814488306401324) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 8412724221582542372950) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178785) (lf 11140792358) (lf 3178785) (lf 3178785))) (node (node (lf 118209782210711) (lf 11543199788) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 981883680853688372) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332689952801) (lf 96766150443016) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424613) (lf 1071971067906162768) (lf 3424613) (lf 3424613))) (node (node (lf 10625756967207516209168) (lf 14630469708) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235375299) (lf 900825483422728250) (lf 15235375299) (lf 15235375299)) (node (lf 130857051963562) (lf 96766418878476) (lf 130857051963562) (lf 130857051963562)) (lf 16107233392))) (node (node (node (lf 13221568645) (lf 109955995090955) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 864776898818342940) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714439) (lf 8043744296414825070664) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 909831588668850202) (lf 1941693) (lf 1941693))) (node (node (lf 2214731785) (lf 117656200593419) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8412616112101741101100) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 8855473103149164445786) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 114361961480272) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 117659824472116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559197) (lf 981883683269722164) (lf 12953559197) (lf 12953559197)) (node (lf 1876195) (lf 108860778528776) (lf 1876195) (lf 1876195)) (lf 3375481)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1080973869248479290) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192058031) (lf 999876089399148556) (lf 132507192058031) (lf 132507192058031)) (lf 85771235721244))) (node (node (node (lf 1630343) (lf 963875879145439243) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 104465953980448) (lf 3195139) (lf 3195139))) (node (node (lf 7674638256168252833928) (lf 1117015860944044043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 745549) (lf 1117019159881777254) (lf 745549) (lf 745549)) (node (lf 3506491) (lf 936857586895552582) (lf 3506491) (lf 3506491))) (node (node (lf 103914386186381) (lf 12214845494) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 8412580088802280210486) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741859012) (lf 855766401967898636) (lf 129757741859012) (lf 129757741859012)) (lf 10470088732)) (node (node (lf 29140078338053) (lf 16107159664) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 1080983764853276730) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837136) (lf 855771900062990356) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 85770362912779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375254580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9150395794262824747036) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1026926274868248640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 12349259798) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 109960491941960) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 810742496027377708) (lf 7449485359) (lf 7449485359)) (node (lf 1720516) (lf 123153758814284) (lf 1720516) (lf 1720516)) (node (lf 3260687) (lf 855780697229885476) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 864790089602433076) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708973774) (lf 6125057697579801018376) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178841) (lf 111063962566726) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 8412697182392592056374) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 738667310608580620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1138764))) (node (node (node (lf 7158066364012550996100) (lf 981884780365135883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 1008892084880883740) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 1026926276613275712) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 7674566195271317061658) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 8456339467) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 1026915279751823404) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1008923972731666518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227941) (lf 999900283755282474) (lf 3227941) (lf 3227941))) (node (node (lf 963870386419851398) (lf 119858310889516) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622839) (lf 1080962874132234292) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490641) (lf 891817188951375880) (lf 141302345490641) (lf 141302345490641)) (lf 3424615)) (node (node (lf 106113677893777) (lf 16107044940) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953832472922519257092) (lf 1008911876090232890) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177957) (lf 891817189219811340) (lf 16175177957) (lf 16175177957)) (lf 16643981323))) (node (node (node (lf 11074183301) (lf 117653516009483) (lf 11074183301) (lf 11074183301)) (node (lf 25841543503907) (lf 8265042150715703230492) (lf 25841543503907) (lf 25841543503907)) (node (lf 62127843418185) (lf 8855401035659521736776) (lf 62127843418185) (lf 62127843418185)) (node (lf 210015244697694) (lf 12751945754) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 5436088337) (lf 1008926172627337306) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 1008900880974053420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909905947) (lf 8486529217773582450784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391797) (lf 13154844740) (lf 3391797) (lf 3391797))) (node (node (lf 2214830107) (lf 126455917625396) (lf 2214830107) (lf 2214830107)) (node (lf 864795044384964764) (lf 1008905281033994292) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007363) (lf 114358336749576) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 119852807847994) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 5682272796012252938260) (lf 1974385) (lf 1974385)) (lf 981870486713761803))) (node (node (node (lf 13490069641) (lf 105562176995392) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898621072) (lf 9150666034429723279432) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3318163) (lf 909831589071503392) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 123154631475296) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 9150620983040286703660) (lf 169328347742228) (lf 169328347742228)) (node (lf 630813) (lf 855765302187819016) (lf 630813) (lf 630813)) (node (lf 3408193) (lf 111063425810506) (lf 3408193) (lf 3408193))) (node (node (lf 720662262378037388) (lf 14362001466) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 7896107283534492270646) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 6493947545257412608012) (lf 1892455) (lf 1892455)) (lf 11543863340)) (node (node (lf 10773132750418740527108) (lf 774704902915325980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 123153758814266) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731607728) (lf 7305676346494193844244) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 94561892663307)))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 819740899189112860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 105561572606016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 12751912982) (lf 8523800663) (lf 8523800663))) (node (node (lf 774698310208405636) (lf 119856096297036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 810742499382820908) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1117019159478976588) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 12349374500) (lf 3227925) (lf 3227925))) (node (node (lf 10537312389) (lf 119857237147676) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 8486367063997741006900) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 8781388844198808289288) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178845) (lf 999907975236354118) (lf 3178845) (lf 3178845))) (node (node (lf 14966841503) (lf 119860189937736) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 16040878283) (lf 828755799320117260) (lf 16040878283) (lf 16040878283)) (lf 14630871130))) (node (node (node (lf 1409392645) (lf 1026920779659116598) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 85770363158556) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 963880277192048712) (lf 14027448523) (lf 14027448523)) (node (lf 141303956299961) (lf 828755800259641370) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1433759) (lf 1008923973335646294) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 94566456180780) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348809) (lf 1117010363788755030) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 12752076842) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 131952938975276) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 8265105214304626065460) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668560) (lf 12751798280) (lf 140752589668560) (lf 140752589668560)) (lf 3441009)) (node (node (lf 864779649745649808) (lf 123159664394326) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490495621) (lf 1116998268757737530) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574823) (lf 999903580276899852) (lf 69826572574823) (lf 69826572574823)) (lf 774704900767711243))) (node (node (node (lf 1105927) (lf 123154631229498) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 900805695837372444) (lf 11745468587) (lf 11745468587)) (node (lf 123709085573321) (lf 8412697192288196706376) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 999883785980543002) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 1080983764853276683) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 1035951068054077536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 13960151120) (lf 3359031) (lf 3359031))) (node (node (lf 2214830101) (lf 12214288438) (lf 2214830101) (lf 2214830101)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 122054918258696) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 11476983971) (lf 15033417824) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 131948912148538) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723467824) (lf 6272586620770541846548) (lf 202317723467824) (lf 202317723467824)) (lf 1026906483658555403))) (node (node (node (lf 221195) (lf 963880277192015879) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 8412724189696705167388) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 1035945568885194828) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 12751994912) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 1117018059967332363) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 819754093328646196) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 8191020976244990836744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 13960200272) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413179532) (lf 15435874362) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171377) (lf 8486403093894271664182) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 7453178237092054122508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12080734260)) (node (node (lf 15369281699) (lf 9150359765465805717532) (lf 15369281699) (lf 15369281699)) (node (lf 12101460473106039095364) (lf 125352782102586) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 811059) (lf 909831588266197012) (lf 811059) (lf 811059)) (lf 981879286095626284)))) (node (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8486322014807327686684) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 8412697187890150195264) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 10067050518) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 126452897726540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 819749695282135084) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 136347898544204) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 93469628776486) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8855337974269622157364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338129) (lf 6494019600652427411464) (lf 6510338129) (lf 6510338129)) (node (lf 3342687) (lf 130855172161606) (lf 3342687) (lf 3342687))) (node (node (lf 10625612834976808796176) (lf 131954818023496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 1026920779055136822) (lf 13624729795) (lf 13624729795)) (node (lf 130857723248842) (lf 765688908372852748) (lf 130857723248842) (lf 130857723248842)) (lf 15301927012))) (node (node (node (lf 4630814725) (lf 1116992771199516683) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 8412580074508629049372) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 1035937872303718472) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 8191120065332397817882) (lf 16712122552) (lf 16712122552))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 8486367059599694495788) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987498056) (lf 1008926171754922074) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260715) (lf 108863462883376) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 12080070708) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 172627285327898) (lf 8412697181293080428596) (lf 172627285327898) (lf 172627285327898)) (node (lf 140752589553824) (lf 107761266884616) (lf 140752589553824) (lf 140752589553824)) (lf 3391859)) (node (node (lf 1008911880453079184) (lf 136353804124246) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 981894675969933370) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 8191246158425383026700) (lf 69826438291503) (lf 69826438291503)) (lf 85765799510027))) (node (node (node (lf 581639) (lf 131948912001035) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1035913683047907356) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 8412724213885960978504) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 8781415878990712094752) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940553) (lf 119855223881739) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8486484153190006341676) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244826) (lf 9150666049822886068324) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359035) (lf 15973417070) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397517) (lf 119858981978166) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 1026920777309962294) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 855765302456254476) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023)) (node (node (lf 15235113123) (lf 131956831289446) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 1026938369496236090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419363505) (lf 7674539170375017906196) (lf 141303419363505) (lf 141303419363505)) (lf 1080949679992307723))) (node (node (node (lf 1269899) (lf 1026930675263766600) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486564) (lf 1008892086894460956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1008926169741606988) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 8781587015776552484896) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 126453166358630) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 8486322028001467220020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105784551419033653416149022) (lf 855766401699463176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260743) (lf 15973466222) (lf 3260743) (lf 3260743))) (node (node (lf 2080595991) (lf 109964048269376) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 981884780365316150) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 84671790792716) (lf 135805726941351) (lf 135805726941351)) (lf 475147)) (node (node (lf 12148121765) (lf 7084360458003596869660) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 136347898544186) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 108861583835156) (lf 2023635) (lf 2023635)) (lf 1116987274648551468))))))
set_option maxRecDepth 524288 in
private def p27017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc37446d58dee1b5238ac7210e291c7639d87308e071cec381471b8e761ca2335c75b0cd51c5e3ad872c8dd71bac38f47138dd61c4a358c71d0d611c2e399871a8d5b1ccc35645fb8e8617ea335c73d0bf513c638b84f088f31c2c23c400f8cd6003a331c663001d406e063805920351cfe02e873ea07b187c31c503b8c4218f27c2c0811f093dee0278f7a84e7020413944178106105a04dc07d013508ae032822a84bb020412e41d78102075a1ecc06707b104a60318128825f018c097407180c201c2049c07d0125026603e8098825b018c096412b80c604aa0a0c07f028104fe03f813e828b01fc0a243db80ce0f6a1eec06707b90f5e03383d6a073187c7d34f67873e3d9a79ac0651e6902560b48094a037406c0345037830e3f2e0318fcaa06b154c01750338cc21922818c26d205f1b4c363c73b0d8d3fb60648feca05b0d1413f502b80c6061c09480f702061242814c657204f188431c50258082034c7e6409580fa035404a43df80ce0f7a35fc5150a2e1a9624184e2871b1afc3524385871a19141c2502380ea030c1338039011104860758120a04303e40174f5187a212c2347c0471ea10ace13380c30565086602e8218813f1a3c04f4fdb8082034c7e84fd581ca3f2621d80bc9f8b0aec05e42bd857a02f23aac45d0be11cfe1488fc48e0b1d5438246b981020a5c05e46a3813e3f54091469f862e0d7a349c693013d1a26344809e8cdf19bc10c467f8eae1cfc2fd400b818e0a34002c0590cfe1c7435c8217001600147e4467f80b219fc34f8fda8cdb1a6c3514667801e027c3368666a03f0744141501d8536179a80dcff7033d406633d8686a02f0a641ad501583063ee419e90138eba1b863ab86e08d7f1ccc35f5011831e0a8c1ad4fe580fa035c13c8fe4a01f1d2c3784f998c1a18c236fcf990dbd1d2e3a6874aa01b0b54176500b85da402608584909f430d8c7d086dea00f3ec4175500583660e2a801c61709f2193a800c2d505d53ffe0c7835e9ffb0b6419e47598eb61d647dc4ffb85aa0cf436f875b0e8e18c27fcc35f03120e3a7efc0d31fbd3fd616a8ff48d77094c04f866d0d751ade3a286b69fef1aac33dc7450cf53fb602e8fec9feb0bac0ed833c9fe71d6c36f4ff181720d7a7f7cfb10c611b2e35d86cb05693da60218f689fdb00cc0344feb9f6618c2342c7550d093f0e7e182b4812f01f404b46778cee1d643274fe99e7e1c8a7e3c5fb1f8e1c8a7f3c3ab091d3f9602580929fbb01e402e81c91fba094c7f1c6b50eaa1aea7f0c1b3071d025e06c80969fbf01f402080928d1b1a3404f46fd8e8a1bf2380c6b90e3a1c027eec1c904313f4e0788fd29fb701a400181208d971d543654fd981063f5e21b80bc9fa73f4c04f469b8e8a1a6a7eac69b0e8a1a327e9c68f0d3a04827e8c07d012d1a663a986988ccb016c3324fcf87f20eea7e6c07d01291ace15183208d431d4c359468b8eaa1a82336c7550d1519a635381a0828701fc0a1466581e2027c344868b0d1a1994334866d0d4e1a8434d81a1027213d40914fcb81ee04a27e4c12100d21a643a986788d2b1aa43aa86949f8f1d6c39e4691836614f2337c6b9013e19bc348414780fe051a7e2c1c9042d051e07f814685670acc7e1c09f0d921d4c3444fc18732159a7dfc0a50e73029c1af463b865e18ea339c6730e713ef61da848e9f2b01fc0a34f45888a146236ec60d1e890d66222853686af0d6405b83568ceb19d436e41db9f2a1b7a0ecc1d903b618227ddcf9d1f5f3ebc3ac4fb98c1a193a7c7cf8f0dbd3ede16a8fb58c663ece1768fb18e921b3e3ab86ce8ce31d2c33886f106c53ebe33b87470c653eb61538362894b186c1df84a49f570b6c17e4fa982160bb2196c6230cb20cb431e4fa78caa18e27d2c60d0c653e8e0e9802e9f4319dc3764f9f88f63e6a7cec6190c9d3e6e08c84909f3319dc37683648daf1d6c36b46d18da20d9433886f09f2f1d647cac75b0d993e4e16982ec9f23196419b863c8e831d042fd4f8f8eb61d1a7c6c4630a7d3e2e0d9853e9f1319c436d83088e1b1d6c3864f878e9a1b427c2c29f04b93e0e2fe8f818cae18e237cc3af001e1be43a986629eff192c2e9846f8eb21d6c39a446588ca02a42374f7d8c320c1a139c1d104e609727bdc2f301f604727acc39f1eb13de61988f7786860bea7bac0f702393dce32b86409ee30d143244f6f815202e40dc4f6d87d2351a7b5c06707b218941eb4f6980c2036c038469d8e661a720eac0af016a00ba0e9c1d303aa1822256c625095a019c21f83d89ecf019c21f83d69ecb019c31c861f0c420f7a7b1c44901793d862fe8603095d3d7e32c86408383187c31f41bb838202940dd4f5d81c20b3a7adc29b0b993d66041843f082d12ce25985ff095914d629a86489eaf14bc3244f55895e12b43128512841f020c1cc820e8a2710e403383f9072e0f62287c5130172143a7a9c18b0a6210ec28a4f5180c2037c1ff8070841f10dc20b41fd841e07f40174f4f869a19227a6c3470c91075e0eb825c9e9718c42ae8f498e921c963ab87249e8f181c2ff818d031e0c7a22bc45708be02f27a2c6311e8719347a0c7471e7f1d6c3ac4141820e050279ec6130c653cee23f8481005d3ce615785d69e6f0b6419d4f3583ae0a741154f33855e09a2798c44f08a63232797c3bf07ed) (q (ReplayFast.packedGroup 6 0xdf41b787bd0fb201f40408ea904ce36623ecc331068e44d41be836f0f7a020474480830102097c00980250fb11ef612f808300fa004c04080251b461f646c047a38662097c0418013010200943d1837d06de1ef46ae8dd71ab535761b7808100fe375c71c4d5b9ade38cc3ecd05904211ef6041808120b21ef412f807d0026020401282110fb207a46c08e888f471da401180130662047412f808300fa0204012807f1aba375c6ad8dd50eee416410887a303d235aa6ebce3502661e5a6eac26304ca055471482391c49356e03e807f1ab6098c1328dd9047237526d1c26504c2368a6c6c7490d9e40026b7c07d00fe09941308d6e9b0336341318e8e9abb02046eb8d5d029a05446f24d5d9bae01f40408d5d029636028a2c1b302e538d6041807f228538ce03e808100fe35ac71982631c69450e23e84e2a2830afc13e4ddb8692376a89fc5b10505375e03e808100fe35b471381551bad44f6184913d0c61376e0ff82849abf357c6ed4de78c2644fa6afcd5f1bce05446c14e2b9f121d7a6edcddb1c5544fe1848633227b19d43a8513ba0c2168a89cc08300fe1a9289bc61305b20bb43978308a26b01f403f8172a26705540a58d78a1cb0d148725131876a41da897c4e910a144b6310912b8cb218f26edcddb02aa35ca6afc14b029a357a6c4c1511b1107760ee81df0c1144a604b834d1f99449e28b80a508d54496072846a8cc701740e28662885f10bc1ca85730789448e07886a2885b01ec2168688a2431854326511f831202f288ec0e12237062c05e5119888e0f72137c29704de445e0e8825ca22b3cec87b5113808a01c2888c5b718dd1d663ac8746a21f15847a48630a21b121425483a30c11442e1e4802ea203018c88051098baa441e339874ea20b427479e510388f612c2389c4170b4d1a063898680a203019c25950ff872e123a87ec53108cd43ee040829f01791a8e02d86a2a1f3014c01750f78a9e43d63138608a1e711141ee50d1887e4342878c2db06960bf21aac18f053e0d52876d0ed071d43be2248f5aa1db3d8c29f50eb8a861572874c57721cf1c5c39150e5857e0e3a871c3371ebd43860ff82faa1bf120c26f50dd81f204fa86dc6030acd436623e848ea1af0a8413950d58b521922869c0d908d543461cf83d8a19f17fc24750cd8caa1922865c5af0be1432631c85fd0ad1431e36a82ea914317dc2ad44d389f6134a3edc7db1141234e23e84928fb71f6c27388d3218b11f424850c38c520c7a860c65d059617a285fc47b092542f61da8494a1770d0c1038302a173196c32450b78cb6117429f50b585a60c22856c47b092121761a1864890370b6c17f47db8fb6042c08c881b10ba42b4859c6e31f0e4032858c4f309bd42be2a3859ea15b01dc03c833ea15706cc1c450a98cba0b2c1c750a7853e0d6a852c1170925428e2a58549005d428623e84dca13f426429e509da01e0d9284cc1b1035602f23edd0990fb5426e07081b6a13313bc450509782320c02135c2af04d5425636386e4a127151c2b4434185aa0d02848c2bf070d423e3a58632a11b10ec23180bc9fff0a7c7ff468381b201347e641bd81c606f2090c03700b6030484681210d321a0a846c1550111422e2a6859e8a17142c844c48309b9421e0c680ff027d421626b8140a107041409f50818906140426e507f81f206140ae813ea0b316ac82c41c784c2071c365507d809a3f4281ac555206915e62bc857d0c1141ee1d183a10c110e0e1a582fa86f70e0c1bd8648a0f310e41ec507788f6123a1bac36b06ea192283ac2db05f541ce22283dea0e3018c0c980bca0df01247e8506d8a6206fa80cc03107e210740359019011541ae0ca8128a0d300447e650678a8e159a2f2c2bf1fbd178e2f285e30c9141962a1855ea0c702ec23341bd8a6206f213cc0d7009609e47e84f638532065c7ea4701832e3d8a0f8c1c704a61c040f850618b9a417e2a685a4a0bb170c05e505b88920a027b1c2a51ec541662a385a4a0af15342c550558b521692829cff70341414622283d6a09f0b5419d504d82a20432825c43907ad412617590478d9e1bbc1b150458a5a0682821c0a7014a0d6a1b8c3710c91410601683ba8cd31a24334503f80520842336c1230cda04e280dc5a50a8e15541085015872e0f7a7fdc1d304213f7633d806a9edb111c1cb83d885030a942e6427d8502191c13e475b8b5a09fa365c28b0d96094a3abc2a506b51d4e06a8fd0820300a408082fd04211d360bc814b0066406a3a2c39707751d0e2d682828e83038c0dc473d8cf601a239dc6f506c91cce1ce839b0c111cc60c086888e5f1b5c36647018d5e1af2191c323025502560248094864718a418e431b86361804191405f8e02017a332c1810cc90ace03a82b28cdf0174337472d8c263fea394c17f202912b625684ae824305ec090400b82f6002a393c2911fb90f0e1fa8f6c80d30164034406b80b201aa10bc05d042d023603a808c84a701e4129413980ee04e202fc05f0785022603a80888783017c1e043c580be0f12091c05b0245103e03d840e811701d4045425580f20952390c74d0e811c7e3a6872e8db71d3436d47118e9a1c9a383c7570e0d1b0e3ab86c2801f1d1400746f78e8a1c42357c7450d5d1a5e3a2869688f31d4c23c46898ea61a22331c7530cc51bd637b86f48dd3) (ReplayFast.packedGroup 6 0x3c941f083e707da14bc0338f0d232619248d99199016602c4051806500c60ddc11c8e9d1d063a9c70f8035018e05ec03486790cfa1a8435681a104f60b3c2f08f2d0ae61c2213dc27b229637240a68e5880170f1469083ed07d607348cb852f235e002c76a842b0a7d002e0e69197078a34841f691af2366019c032806323323a0c7538e1f1d86002c182918f1df546ce298842b1db146c60f482ef1abb35742b051af8a5e467c1f683e707c219248c98f0ca33f0fb46acc3eb1e4934861e280671c02019c78c83c500ce46641e283f3232e3484298852f07c2019c73c8f051ab2464c324918f1dd9464e05a80a3232611a26acc06300ce386c0bd80c700ca3a9405a80a3060a002c75f846900ce018c70d80651d4a178478f8295000934860338f1c8a5f019c6908d270a5e3c72693c0671c0134861f583ed1e5614bc79243c580ce01841e28d4700c234766a9806107d2353a3e4c7591f3110ae00e801105ea05ac08e43c5a32e07348cf83e10a5e0f1405180b508d201848d58ce8878b01940308d1d232a019c03091af1a8e0f8405180b508d2464c7ab80750a62018c03080571a0a343424f817b018210ac2f08d59052a10cc2b983c488570184693842b0f923484131876a8f9302cc00f825c885701842988d0d0182018c682849f01620d348a58d090856053410785010f9146be0338061235b351c1f28d3e878b1a8c003800d078946ae05180112252025c891c5b10c9110ae032806300c2341468e8d0d1a92342424f828d02f601ec2159122a353184c8d0cfef1f25347e1328d1ea33f01846ab477d9f6e1df28cdc3eb233d465e8b9879a9c033c541fa8f18839b073437fc0671bfd07360e683ed215a380405a80b1218a14620e6d0ad00c2018c675869d19e9072e0e681cb0cd51a7624f8790800f1bfc37e869d0d1a001c09151738a364684711919723360f8403091731a95469e2a28568a34b180c2fe84b0a34718948bd519f87c202d405183ed233d46868cb91a107c202d4051806708ce3c528d0c3ed07c202d40519197233f119c792458d8d9e0bba2c4c58d0bfa16228cccedb20d30fb47684e2d87c245ca6c2c0a320d135d66ba8e2d02a236126bac155029635d28cbd19907ea465c0338f18a33b183432551999c4646648cdc4bd0f5946668cb806100ce350a8b1c1c522c5465e1f583e9232b01846a95193804200442d783baa32302c400e8f94a31f02cc058836906b91ffe3ff881f03d223d28c6c6cf05d5462e2a1855a8edf1dbc31a518983d215828c3c6d1201946162d78566a3070d14163838ea30316cc324517f8f36114c3d3517d80ce0184203504985a641228bbc8b521d5355603380611aaa15cc6a14e23a2ee388a8bac0b50162019c031851722ea14528bdc06700c6440a711d17b066e388c8bd80b301620cbc1ae8ef89c4745f40318e22a2fb45ec19b917d093e45ec1978067016202cc1ae8eeaa2fb018c03384b30f2145ee8bb8edca2f316dc7bf5177816a02c403380630a2e14543109175890612c28b9c0b50146119a8b8cf9d22df0d8c8b6c6f50ec545ae0f182a7048945a6032806305b60c828b3c5450b1545962cd859d0b09458e146866e9fbb180c30381e08e13071410cc2950431115622a8fdd0e11010602080d300e1458600c8021004e00b48afcf3b092545760ea83d8a2b7111c1ec51598a9a169a8abc5c90a9a161234fc2a30d3d45561cc841689af135c7ca5153874e18228a8c0fb002e0b7408e45ef80a2101c1dd45eb8bd6190c2f7514f82c64372336c17f01e2052c336514d8772013c2b5514b82ca43728a4c34d02e605dc8a3c0f91f2945163a487250ab54506307862ea25711ec86bc6290c113dc632f8f708c77188c31d50c78c5212ba837c3ad0ab5401632386432009417e3238f5182e641bc0b84ecb8a8e416486b859e9d7318a42554ea985be044c1804e8f809a026a744c0830102417a477c2a70ba92386388873691b7187c89548b5a18e1caa42bc07d0102450240ac7cd00fa020415f81ff04f9200e0ff83028fe70ed420247cd8f9a200c42b87bd0f8213a43f9480389ca1fce71a88508fa33ac46d682631d751f361b787cd0cbe1f4431e80af015a020c04085fd0c3e37623e8c7cd0f7a1f441b788030fca01f403f88ab010e38d440a88da8f9b1f443e687f2902b04cc6b847f391d238d427288da8f9b0dbc47088ef0f9a0d1c32c80af015601f4040807f1c6a40ec0b987f30a2236ac75782631d960dcc75c47cd91de23841b786591c6a40ec3e680af015601fc45a8511102923be041807f09e613841b7865911c223bc31e4e33889e174a477c621116a22ec27b88c891c323bc27988e11bcb020c03f84e091df125c1b780af015a02ac1af85171d95238647788cf09f22382477c4f509f623ba40ac1331c851f466f288150fa238d46ea47d19c6a1f1e3e884e70f8d20d679f864c902b1ef440a88349c5316bc32448158c261ef41a3807d00fe05d40858119102a3fbc8064e258cba43526f2ce3509ca1e5a6ecc5a50b4e16a42e64dd78b6a19326b7c5c10bd11dbe3a486cf20190dbe1b7876f057e35ba6eac4ef09d2225a6b7c3451ad701f404087429abb1c6c3694d5b868a01f404082c7227d1f6603e807f02e90dbe1b787808f7b0d1c03e807f22891e8e3128f5086df1e8c1988347226a))) (q (q (ReplayFast.packedGroup 6 0x11f4029920d809e124a905c5af074d19c63388630a41307a48245207877e12ec319874f0e3a15d2902c5430c1e3d2a901c2d30c3a19aa900c2cb070d407680e85f0a3ff189c19051fd8c423e9a803d0071e7947ee32a863a857b0b3415e51f98c4a0f4425551f783d2150c16988b50abd47d63078630a3e7012c04d51f183d247be16982eaa2a70e948a951ed8caa179a8f5c45d0bcd47a621a8fc2a3cf0a9c13f51e5886e14da60dc6111835478e12591e1a04a0a1a8efc45d236547763128584a3b71cec3b151d9840609fa803c2d3200d475e15285eca3ab07cc13f51d3a01a0bb41698b5ea3a306744e751cf857e01c412250bb868a42ea8e6c13314a1472e0418f3b091e12441cc8111005d47264e784bd1335471e05c835ca043020c2478491073240828e2c4f91941423e306908ea38703e408e51c1a0fe14ea8dfc005111922260028888a37b0a7c8ddc18f06b546e6085900ca36f195c32451b5890a00ba8d9c65b0a6d46be1618286a357186432641db83b6413a7e0cf991f1e413a7d8d00d1f623e621d3c3a71f81467e8c79085a10a1d7a8cdc6030bfa12aa8cccf93232f3e5c32651958da23e4a8c8c5452305406615f9018a31f18542db864aa307187c2c2458d8b1a1d228b9c4870c1132a627d8ca8a2973cfc7ce5145a01e18c2894c65b0a79449e1628286a1fb02dc0df50e98682076c80047598eb218ca85dc2bf050d42be79f83c4841b08342b550858e963e62829c1850179202e002880a8adb080c2b6504d840615a2825c2bf0709406610182869fdb0fec1224fbb85820a1a6d1cffd1603404c32644558c1a184c58040cb819611526c0c6191f75040607b8100885718542154cf99b4636021bbc43b224d03b60768cf8811b00e4046427b84f60dda765c6471d95134e23984d28eab196c3aa40c5818a4062686c1911a193ebe32e91829e8b061c095469f83261a7a0dec18b03793b562d790929d7f0cc485d4ea78b5642ba083c191020d09ce14f8272853b064484241d7853a075a752c4e509d6225273cc7d309de2262718c04b0421216642c8e2d80ee01e41a04e1f8892386e15080bc9c3307a41364e0d82160bba701c33f10113806388855c9bfb17fc31c4dbf8a8e16ac2b44dbd8c0e0c826ddc0d90131362622481970a291bfe37f8d891c61186e30d86110c2e339a6c2c5450b090f0e6c28d4f0786354a6c2d19f1c01135e2538f44820f041c26b4d7b84b20a126b4c47d09bd35660c890dc9aab18243998d278aa200ba690c3972095347632e85ec9a37041c26d8f949a1b110426c85149a170d34681c65b224534061cc848e861b03dc1868128916f073c11547958a8643ac2db90e88433183c2a191450c6100ce2b98218800b018c00280330f2a0fb470f479580c60184682467d9f5e192a216c4c70a210a362e0858880af05ec06686a2800b00cc33e828d00660f9c1f68f0d00660014146842d07c20fb402b8e8302163404085816f0ece1bfe0aa814b1af510b62168033051a14c48808791094600cc1f68f2a885b00cc8cd828d80664654002849f1a050736085849480af464c05a80a30022119c2349129217100ce37f806723321bfc0028067039a3afc3ca8033000a1bfc45b80c902160f8405a80a300ce019402b8e011a163a94787828d1fda19e487e842d1e39342e862820e885b060c21648b780ce018c70d47958dfe019c1bb476589d21e521b3c2af06cd07360e683e100ce22dc70041cd80ce042c1f0802100220ddc1dd84910c0608e42b4416d82da1922019c0671cf200cc0e6470982f611b6063846c806702cc058806700c600cc0bd8e0d1c221c241b4835a8e1300cc0bd806300ce05f470c800502160f847168f570eca1c240bb876680670f8405a80a308ce1bfc00280c70066342c39ec73d0d55342e28d86ff000a031c0588067003a06840a48d0b027e35d23b2c067000a1bfc685815507c21d948c98dbb07e636f23b2c06300ce35a47ab8dbf1b7a44043b24d0b82923612681c10b215a1e42680d0c5232133e601b904c917f17fc24847098c8602d405191ab08d11a7688385d288db414c034408d84ce0232215c5b70ae90f162db91208017181c30084b4800b073403183c5000a0fb470f800b08da0f1400283ed085613cc88087091d8510ae0328ea6800b019c0328ea500ce018c70d846d00ce3afc14683c50192002c0c1869d1c5a13cc8808005060a10ac3b2c49d0f2110ae1f080671bfa3ba421587650c9222de8c983768ecb02cc058865f06b91c2621880570306128c3b280c9051a1a243518679000601a234ec69d078b01846a9800b09e644041e286ff80ce01846a3442b8c8a10ac29d452f8cbe19241bc853a88db01842368cf908da1bfc1f68e0288db002c29781cd00ce11b48cc864509e60f8405a80a3085614ec233446d8c8a13cc88083e1016a028c033806300c21c24215853b08da178445f8d431a02342c24e8525116d22fe03280670b1213cc880806300c234346818d1b1aaa128c45f4d0d80c2126445b85251a191c260308d2a8d3b019c8cc452f8a5e073233ec061233e3472297c3e1016a028c2f18468878b018c030869d1a090dde78283f31e3109ee1f383ed1e1907360338061039a0f0c13d8d271a8109ee1f68d4e839b46546ac8d26801745cc0e69197078a34841f583ed0016) (ReplayFast.packedGroup 6 0x4ca486b53618d4a13849afc43b0a2d4d762c492f31ecd4c0609e9300a1af120c86b527da5e649f214bc297053616829adc26f0b414d6614b825ca55702949555357831a04aa760c0530acd398e7608e62a6ab145475c5353831a03fc0945351831e3e529a7c399005d4d3605d825ca69703ac09153498a8e16bc2d085a50b86482e9058416a68f0b1c14343a5874a105a99fc321063a064c09541fda67e4cc40fe46d18da20baa969c0a525a5133e370867f099e0cf2940d28109c54d1622283d8a687186485a53418a8e16bc75385a503a24cba99fc2db21ad4cf620a8ea686470c8c18d533ba0f2456c2f5533981e2015a397d1ef0e5e42d299bc13b09bd119e2f884670bd14cd631393290c114cce1cb932aa4e716bc9978ea6a4e349cc93841038642040c30453318c5245ca997c5a50b8a0972996c10f005d4cae16e82df005d4ca61709328a60b0194059930488cf10f4233532985c600ba993c43b08cd3d0e3068f428cfb183433e532588fa138c0b190c4994b13e465250138c9e404c19f48eb9d520c0416e802e918b23ac46e84f511894c8e314848705c61822252c47309f61292990cf3b005e04442484cd58ca2448466484f719a94c7e303831c96032c0419f531d929213ec4a349b5936a270c27d89b6a637273498cc4f513814c5e3158608a62b0cec8098650a6271b6c3af4bab975a13ec5d540fb81f603f43045311815202e40df530f8316145a986c1db20014c2e16a82d316b94c262a3904d8b5a4132983cd8d1f314c1603180b106b60c6a981c08f02e5452684c80bd011e4522980c48b09bd4bfe3078cb2a50718c47cc9282a10b42148ce52fd811e0a0a97dc5ad1ee14be6225819b0a7d4bde2228406a5eb181c24752f38c4a161a978c6430a7535766ae82ea8e2307a438886c504d14bbe258906b0955493e0f4924ea5db2d1c2738b32a5d7272c27389b0a5d3029c052835ca5cf41f424952e5872e0f6a971c2492226090a43dc4e710f54b8622e8406a5bf13cc7ce52dd88ba4b0a96dd2c905f54b661d582188bf707a430c91f1256e0b4c36a84c90bf54b5e19b838ea2db45b432652d58c3e3e02969c0a90a3119de2798676a5a312e44dc52cf89d62caa966c4e525754b2e7e88172916b22d42ae52b98c0611fc92c4d278c4a18242a78d26a52315449484c8f89ce323a3acc60d0eb1480632e9200a11f400c847875e8e231c447c382ef05d6042c2fb92b9092540c61699030a59307d4102802ea58f189c112854f0796162a7a5cf4b03c63de2962c2d30c321c82961c3d108014b0636186ee906b12142a7922e81a303442e8828f1f851cd641a87348abf15042af409f813e1c2c27f52bf98ea13ec64752bd826205c246dc33711b54aee2758acca5730eac2af52b79f3a3e5c8f7503183d240c24dac4f709f226d2379c2af1e721bcc1b152b5859e09121e3c3c707514ace08c81768a23110428852b185a645da957d07b07bd4ab605485169e873d0c31946f38ce61bca955c0b908cd07f624281fca553040c09652a781c606fc952c0b908d54a8e2428608a5431d4c94fc04d02e94a76197863ea53718546265299855e175294bc2ad0552027a94ac17d244d4a4e1e88406a523087c2c551dd87a24772946c62725194a3e2da84f323394a361e8858aa517139c65e475382e21d4c0ba50f58a8a43d2944c2af0ce140c681882eaa50f0b4c3098306a50b40dc7aa52838c1e2d52940c4410a2d49fe0028788a4fb0f5c2c44ba38c1a184c3078ba290fb21cc275887ca4f713ac59952798232125286dc48f0c86436a59acb35168e13d459d4b3589f213dc59a5275929612e44a34b29a4ea2ca293bcfd102ed49d627584e5164d49ce25c84bd132944d605080ab037e44d2938c999097626da738ce711dea14b473a4e718a4a148c7384ec18a4e3b02937ce731de6149c77c526d89d62692935c2af06c549a630886131711499e0868695034149963068fb49fa7016c7e952638c1a45e292ac627044a15142c345f988e217e492a516fa2de1932930c471091d497e27d919ca4bb44247cc525b8b6e174a92cc58b0b0e111c1eb469d88a61a747cc525784c2175292acfa909252b3e56d84e7159d494e1df842aa4a307a4306924ea4130abc904524f9f3246367a587490bee46328c4c1e9221e462445ac5f5116949360248092a49707cc14251c589ee4712640c4eb09ca3202642cc8509ce13946464c85997a13ac64252498c4e15443044cad89f613dc6565247a48e32f42748a7ca48f13942768a7296532ca42738b3c940b281450384e91679281627284ed1409490e92184e509d6321a922c4eb170d490e64784e7197d30769218c0d09ce3072921c4e509d6302a920cc8909ce32e291fc3a5091d48f679d848ea47713ec6535239873248de02883baa46b11f4247839907760144248523389da2912918c54b03ee15a2917c6250c1148b62768a0ea45748ac53184eb14f948ae27784ed191948a69118f92a44f03348b1514ba29614a428e922586ca45b47ce514b9e7a44143a385212295486e90d84eb09da2972911c10b2189488690e921f981a13bc51e521d89d613b451c521b991213bc53b52198c4e355290bd217191e13bc53f521789d613b4532521599a613ac64a5213a4262ca42778a06a42713ac2768a02a4232cac2778a08a41f)) (q (ReplayFast.packedGroup 6 0xac1dd53c587764f0e016802b278505560bd8155006e04340d253c385ca1cca50cca1909ce285a9dfc19b0cbe4efa9e0c2cb08d14efe347853ea53b188c94e53bd869a16b48db53bb94ae293c27b8a4ca6af195c29f5045819e4112937ce7124dd03fe07f9356a773010c7ba53b781b606fa9d8c43f073e0f7a927c99113ae067449050c18b5e430243ec5ab10f947960208240a05b16c4816518d81ee04b2878c50323ca1372847c10b1f6122d684785f31169423e8c68630a0e30cac18e832104920d441649070839b0b4c0e682ec9ef3014c1084a7d821642b253bc6210c7d28f625c908e940f153c1ea858a93eb0464878471982324312345c4ff02721a2c38c48e18b6e1b723eac5d311c2156a210ca3d0842438c53e44218faa16ac51e87d5084229dc3168a070b5a27d2503ca7d1f321d24370860d249e281c7bc8e2b0c0e28bc50d8ffd0f9204c426584f32761108651e81e30b5629dc9db8a7911b629f4306910f0b5a27d452d924f140e0cc4102809b084236b29dbd26514f616c44fa93b9276e3d7c53e53b98c2a0cc419b8a07249e29f29dbd0eb0e361d3c7cc53b5844a189c9d9c54d0b0d4ec626f8a6aa75f093482753ab8b8616829d0c35307094d3e38e87609c570d0c71547d5947a438c3ea8a2ea127113c52d47d58faa29dc51e934f0e921b3c84981e3040e4e827a5c343040e38aa3eaca3d14fa18349a787471e7e1f547a5864ca74f105426e4f4b94fa18349d58a7b13ea493c5038f4b269e1d2437085b50b6e29e42a685a1145e4386126833a9e9717dc1688f4a8fab28f49d58a7b14fa18349a787470dae3cfc3a486e10d9e1f543cd8345057e4e9c85d827f049a096451786dd078a413c2da8a79140e1534845833121c241d418182d10c020b7c50d8049060e00bc109839f0b1d4eb61128242a74f078c0ff93a6a7570b2c32e8a7d0c1a4d3c3a38f3f1bae17a29d4c6d520014d3e871934ea74f28bc9d0d001140d4d3e7cc8a7ca697121c2585265878a3fa4875516b91b60cdc1968fd79e6a090a7e4c3271f5538ae193907491bb3fcc19e48d980a63a2a462c5731da1230e30c8e2b1f3922c60c2807f01c63f5a456c185027d227e0c1849d2695224606f8061032e3f220efc25d03be167a43ec5470b4121969d386ee902316d49a7480da1660cf23bec811101a21f43be88650eb121f6408879b0efa12e486288b0902320343be88111186388c432d0c5118920463cd84f91c46431427288d8901b1df43cd90c510f91df63cd88ad101a20443b98e230f361df43d6484d89da1e6a3bec6170972042c3be48119c46042c40888c3109a237416a9264901b227c3cd47838f361e0c7118621114d1e0e43287ad101a2374448878291bb4ea43cd48918c52440427987b30ef21dcc0328061112121be7cb900c90cb21944378e230f5922468b8916b256d21be4068865016602c427993a110de188c1ae8efa90df44044614865901a237444884f30f36440443284f910dd23763cd88910a42182c84e863291231d643d9405f8866071402f487d89ca2372406c79b10fa203444893a989721e42448c79b115a22443ac887ca74f1b849d153a584321e7a458c4e511614e8e16a833c91231e6c40693a109d622429d0c79b09f222b627588ac833f031c0cf8ff79fee01aa7d9c1311ff923163cd88c509f213dc45848a78f66227e27c879090fb438c3d6480d901a18843cd84eb114d2036312879b101a20de275889e901b2034002887d0c5202d40589101215a145408590d907560ed441b82d31f6647d241bc219106d20363cd84eb1019000e0018122a20f441c318539f8a8e16ac1da8566a73b18142fe8320a7371b3c16a85f90cd54e661d5844b08051cbe30c872ea72f0b6418353958b62197416385e8a7270ed48c251698c4e45a29a7c06700ca162280cc34520311e5630a8794a22b16a49a746918cbe1a42046c0c301193d1607b8f448ccb00b488a42c580ee1992003c05b000d017e2b9805f00650ae616282b901794e460218070a1c30d24870538f869219229c6c2df05f94e2e2d78568a71340248065387a13a18c288ec29b22394e1627b8f9ca24f023c89348458b5e21141a582070ad2181484b538384f6354a9c0c12509624d14257537f8c8a17c29bec31f045e0c92998d32926614dee1888608a6f3132c7dc41098bfe180408448458b5e21141019092a6ef189c11292588a9315241d98566a693139c5ea520b8c0a17f418f51bf843a07823cbc603091d1e3e3c784e70f2d21162d785470ace15a41d983b903c607dc905847d26ee202c00291bf269221129bbce3526414dd61a381b302ed4dce279853aa6e3065c1ad536f89ba138c285819101794db6313858aa5ff11f42408f94995b06147ca4ca5995a329465e52a38a8e15aa755c6292545186e30d92fe821f0d2c0bb8173021e3aaa8cbd197200105960b284e2a6d7171414b85eca6d3140486f46959d2e36b41328eb0821b1a54086536784c20d8a9b2c3b322c14d7655484eb15594d3e2e085a0a69b09848275349a61a3fd4800824d02621b342d084df1e7e16d42798650a4174d049a4920b03a24d3255ecab909d62af28b9c62522e53aae03f802e9d23075c9ae4e8b81064d3a6d2c6450bd1363e6c78eab1b4a09947484d8f9b1e09841338d9e9b1f363c1318e8aa6c7) (ReplayFast.packedGroup 6 0x2f842768a2c945f13a42728a2e997f29d42768cbe9a4313ac2778a2e9a3f02040419058841b16cc1dc820c9a330a1468bc0d71f9934561a481ff04fd344e8b6836490cb21941b24d1181b6444a687c5010a6d341e7a490ea9a0b06248614cfd8c263fbc8f74cfb8bee0baa67bc0d9086e11a267ac1b30a7533ce7e3855a99e3108453f4ced8a86480a675c0e1050d26d6309938690bb254c0f489da8bb317642f347e1936a4c6c4eb47698c4e0c9239ec5ad0a9a168238dcf3706c609348f347058d9e0eac2fc46fd87564e6a37bc31d0642064c081912b02551b4e23e84910d57138c6ac84dc8d5313bc4d446a783d222d234bc01720811a262d985688cf7036c0dc4663a66200ba2ecc4492239157e323817281d703ac0bd9266898311ec856848f00a23dd2236d0ad0863014424744198a9a4452046c4ef0119103607c80fd09bd102e19490748623170484542818bfe4c7a05fc0bf00d5069e21c83dc83473e8479b419f8a6e038c29d406980d23582074c7e50fd21f8493187dc8183415c2e640859ac637840a68dec80d337a40a68ddc8073441c2eb400f833603049df8159001e067c1b0851b034e1aac35486850816103420c80e90502068c32f853f0a7610ec353867b1ab200e4034805110ba3dc4188890720360212188c1a31ee2197c42e819b01824efc0ac800f033e0d8428d81a70d561aa4342840b081a106407482810a7e14ec21d86a70cf6356401c80510756047448689090052400412e86d305423a9c2cf871b0abe246a0e1c029023901a632f853f01ca14ec21d93c0807300e407293c0807300e4044825f204601d418880690386341c6928d2303ae03c41ca86631a31068e14080e90832103420583610a36056406081a70d521a14355867b0dfa067c0cd800f277e068a188ce0919fa0fb470341a38cbe14ec323853f08764f741c58197071e464c24680511ab2138c18884630b5e17642d890fb077600b4013802b211a0a8c28c849708da10c40d1808500620222218c2f72795021604284311b1d0c4621d831108d111b603481c2886334541f68e9a885f139c4f94311814e065c969835f062212c2140c40d0816066c32f800f0a7e14ec21d848d00a2021408883470f7a05540c8864927ba464c802838f0b5a16ac2d483bb08d200b40538f8527c60a041af830b243103a607480c102b20d8428d81a700621cf2074c15901d21ef43b440e98cbe066c007853b0a7e103469085010a12125c1b0851b02b203040d386ab0d36067c24693bf228e10bc0748d0502f6048a217c19b010a05541cb806700a200bc289843b1ed645446aa4419885e106406083610a3605640d386ab081a1aa434286f70336197c007853b0756244408c894308621304308910f231200e4044443189e61d644d1442f82b210340cd865f0a7e14ec21d891113420d1c9ee92d688330564206865f13362444207c3470b561922206c3610a36056406081a70d5619ec0cf819b0cbe14fc9df83e107f24f5428d8361034e1aac37b83e11a0a354c9ec8d4688170d8428d81590182069c355867b033e197c0cd800f0a7614fc2468051277e0214041820f0732140428284d902aa24543b3840d08160eec1f083f927aa34146a9849f1a8d102e21d865f0b56102c42e8f710c0204740148289070a3e1443e8701054a118c1af90f505010a262a385ab0511103632f819b001e14ec29f820f02b2021426c81551242042c4868331066e24247d8891e881716ac2a3885d064f03ec08e429d81e204e2034c03900d1093e2e5825b0b41067e32f819b001e14ec0ac80c1277e02141b0851b034e1aac33d824f033d0a2614b8fd4849f065407b805120d604ac1938501023a051c0aa419f81ee01440cf8347068604720d1c1c30346344a0e1c0392046347c04441a39a1e345c2178d10833f197c29f853b08760e3c9ee83e127aa34aa0aac34702e503b60ee825c801f03049df8159010a4dd4007851b06c205540cf819b0cbe069c355869701da14ec14e93e719f5067e28d83610182003c01b81590e7a069a007c19b0cbe003c29f405988824552007d3bf010a4dd485681590cbe003c02c8031033e068c0bc817d1ba603fc6f141a38cbe03049df8159010a4dd4007805900620d8428d8ff70345067e1b081c30336197c9f3829d1b9e05e40cf41c382f6067a02cd0ad033614ec9f38ceb19e20fe4488400f833602149ba865f053a42b41f08d2101824efc042937502b201d41b0851b19da05e40d186ab0d521a9c342840f19e200c40458089001e35a410784191bf5003e12f805902f210ec9f38491218a37441d280f11bf6245c206840b001e1a240e1824f051209746f7440f86c203040ac851b277e42b4676817903461aa4382808526ea11b420793e719d5103e6b48cf7041e10c4679839509a21064207446da77e42b4676817902b2146c018846c99d733d4675849f12294f9e856819527cb1244240812a99db0f846908ced1bba0fb46f04dd382fa05ec6e953e38b56169c9f0c39d07754f7e0ee8f84853b14ec14e8490834b1cf40d253dd8bc64f6e0728468a7b3127c26053d787f234829eac03100d54f4e05280b908d14f460438938a78f00549e353cf832204fa9e6c195025d4f2e029802f07663de2189c31706260e129e4c0df0a7d35b603c80771ad905560758154a78f)))) (q (q (q (ReplayFast.packedGroup 6 0x481a080c015020149262d4936a8c37183430d4fa3868a4d1a781c2e124913c066238c5d09f2315270dc59f0b4a111c70d48b7916e0922288c4d90a2136f60278fa29a83047402890d887fb0ff47e34d3d809a0e641dd4d3b831e43ea69cc5ff1b792f765ee8d3d07da0fa41f28d3a97bb2f7469c83f307de350269ccf0107ea34e25eecbdd1e05503e32b8536a5af17f430292d69f9f0e5c7e7540d861a40eaa05c5b11e9d50261a382c9035e0e3aa03c6bb0675501623090158812405420350ab831642aa692c34d1a4918f632b863ca1db197c1a390ed1f6d500e1d8848ea213442431852bd82164af288dc3d10c4a446aa00c5b70c2a4fca746c43d1d194ffe856847b250a123a9fed23521414fee9cb8f118e4e3cda0b2d0c508fa48d40b24bdd97ba3c428ecc5b3068a0afc8ec4d43868a19746a15177833e11a429b50238c1e08641d591f50e924e6c3a346b583d245da342cccd02662a2a046c6b50d0a023481153f982fa1d629b7d36f082602f499bc50d266d4d3e2a1918f269e10aa9fbc5a50b3e4fd615085cca7e71cd42e947d58b6e1f522ecc5d90be11aee03c86ba895b421c25652858a6e4a1429d53f181c206fa9f7cd4720f54fb625880f725dd4fae12093e9854608aa255d0af0e450e762798d68861b11ec856848f00a20eec015839d072e12ac258819502520c3489541fd85b607f2951c5ab25454f9e16c867ea7c707a467dc7250d9e33ec2ae4dd78a8217cc6eb85a08e773e943ac87510a421cea294c491021614a48c348c38c1a4f8432787590ec614a439d466d91861d743b186cf0dc21bd4336900ca7c313cc29090df02622192336c3650cda0cf26c6cd8d1f494f6697f816ea0ab40d482a53d585920e3a2efd29b20b506860bd81a08bb7177c2ed8648a79f19546ee4d5d85aa35729e0c65f0cae0ce2885d0c71d720494885533380ce4cca9dfd07b07ad026606a8098a76710dc20b533182e601240b8531f809e012c0ba51b581fa46d298dc5070a7210e42595123868a448a96bd07b07b54a6e32d90d4a4eb16942219154a4cf16a42d682cea4c7329466c522f8a0a4cda8d7c5b1040246ba90cc47b08fe4dda8b2c5a9062210647ac91649f2f47bc7cb91aaa3cf19742d882c70be141762e2905c9f930d0c715804f1f9146e61a68170a313153c1ea8584a2db18344e6516187a2459a8acc34903fe102a88dc47b0955369e01580190239364604184412235098e1318da71b2209846d051378c86191c1c34ca3994613e465d467b830a19ea88fd02f092142c627589b08a23064428850ab9ede145a817c5ff0c0e0c7a7dbc65f068e42aa6a1c2c7070d2f7669e83f11a851f562a187d4917716a475393e10b3d1ca681782ea8e3316d443e468ba23e275c0a4879b0c4a182c2fe86010bfe1c6445d8bdd05b23edc45f810b0232045c59b91370e52123c1d893210d16403410f81e30d9a07847f993ae8d1740047fa86cd01e23cfc7dc864d086a132c3454fb79f6e49c47d287490d9e40047cd8b369f6f078c84b8b37092249c40858fb6a12f0d2c84b471992e6447c4eb86250bfe1c643f08f9d0eba1b3c248810b023240344a54719a23e275c31285ff21623e743ac875d0d9e124438c91b924e942c688f86250bfe42c424e84910e3249d40859136a16317fc4eb911f1f4a1d2437090b0a2a303347e15147861212747ce41399e6e3ff4129838d027142c67fe813121621d62477c5ad0e7a09fc2da88eea27f17fc7de511f8c4e258288ec1970a2d4456105811b06013ab606c80929d2716cc10191a69d1b0a9488f45e1868e0e2a131c2631d5a0994749426384ce098c746429b85361784167442786863f22006c5cd08861692004c39707ad001e213817b07d2127c00380090019001e1f4817b093e001a883c5ad050d43e622084d9082d0f062bd85830c11001e00383c0a1870e5c8b050b38a9a166c2c350918e6643e283ac195025541ae13087269e0f42cc9d14d4b869a023c0bb42cd859a17c406f824a9a7b352c69e83eb1e0d352e1f183e71a953356326860d19a9331654284e9198934562d882c31a2922de45b824a973f3cf45cf5041869e192280dd3292185406609390c6a00b0f7c80a8ff78742123a7f7c0cd038d3f564e284e71355378e6f182849f9b17049d9400d8d46001c00683c09f8f037c9c84fa18b520a5c2e285e89f1f10ec95585169eeb185c94d4e9b932613ac4cc4e0996da13bc50a4e0783ee36fa6fdc47b245d376e37a836291a30894124480f8106020482a47c7855e068a37fcf3d1f1e3cda087c07d0102376a042c6ff0109006e00d807d004e004c0128e351baa203c08787c6919f37543e3489d913a139c46848979c6a225a44dc5b32031225e467889b09ca225a467c4e709d6233a3c7ce350f1d203e40984e7101d378e00980251bc537be30384909bdb0d2c08c87d89bd304640dc4d61815a02ac6b04de3858608426f0c6452269377616185e89bb316b47444dd3810602048ac4dd18c0218142c24dcf80fa020489f4d6186be35826bac61f20ad01a66ba80689ac30dbc6b048ab815a02ac1ad47e58fca13bc4554d8f815e02b404180811bb1358e01380130775358603e80810f9a0d1415f8d550c860a0a6aac3452121351e016802b05c934962d890cc9a470d0c7544be189c64f3c26e4a2f945e) (ReplayFast.packedGroup 6 0x3882709d1951c25476e0d79302a1b7014494f414188fa0502415c6110c2620aa829c59f0b4a0a840764deb89de28c26c3cf671d4d35961da90db0c712cf607d848d1b79054659e8151029a37aa59ecd650296361a59bc07f20a52cd659a8b371679475e0de8286a3833c3478c83e31e4935de03a807b1aed3f4e03b8fd289ab135422083a4a37f18a425891a50c0e198a5c6c61117193aae2d887548cc73aac3315195a32a128c24e8ee8a32b3bac24f8ef8a313122c244802ea2f714fc0c58536a2db151c5ca93f6a25f11742004cf189d613bc678425383920a44129503b8b5a155412c85a090070d244014f619ec24bca70fc0811c3d1cc603b8730819700d40654b37969e13ec59b501ba476334a80cc4f709ea314a7a0cf3d1e8246aa702c05b00ba3812528cc3d09de2942807c553082a169a7aac4131ea93ea6994937a9eab140c2704193832604a2763c3571d8d3d4e8688625095d3a3693889a09b3701e403a8d9a9ab3181c23f84812592425a690d1db0789315624c849d1c21302e30086050b0d2fa60f1900094e70d3453184e7069a29cc23e8be909212ff62a1906e97d30d345398a350692283c0de8a6902162fa4366900c97f309642aa91be97d33fcc79f93a3026235a454584f3168f185c3274a7d84b20782511c48f092a120408e4a058aaa0782294c621281906f629481bd282d1b7e36f8ffc8a5314a41a68a0509da2d1a502ca0514460b5453e81bd0a520d347f5916d161b13a45864b9389d23152502c1bd0a520d341a48a0496974ca4017855522552d1e27284eb14b12d162758a5e961b139c52d4a238a520d3451781bd94fa06f2509c4f317f11a162218416837b284c60581bd05b240a42948497069a0d245118b4505da1b343678f3f0dae3fcc3778f371ffa38b43428619230e19347ce934306c610d414993389447284c60581bd0a5219141a683491446184c4da863103361d243a3853b0dc23cfc2798ffd1f7228440998b469447184c16c8fea837b284c2948645037a40a4605834d069229f45118be9215a11ec83b928509e61f22511cbff161a46547c9819b0d9a14ec79f92de9427302c1a481bd069a14a48148a13169634842798bfd14fa21bc51184e917253486322853b033629f48c38bfd95f213a44fd4bf98336489246ec509203109f603e827c85330d6c14c91d686b3191421c835891870d948078f98837b06f4294834d0692230c46e4b45968a13a450748dd8c5211ec0c690ad0216047407b84af09e623745fa886f1397272c274891e97eb2424274894891bb23744904baf80460472461c64520751306126873c837b191481d8529069a06f489787c0837b19140de853f0c520d341a4818d215a41dc2608d212206153428941bd91860d341a281bd014606da0dece8d068a3564821834d037a14a4279862906921914323847b031a42b483b84c10962369c1d58d21077a4ca42ec91c1175e2fd45fc8bfd17d32fa42748a3697f32fe410c8bf297fb42142db8a3309d22f925facbff17fa2fec9a78bf49d1b230c1a68345036d35661a688c3068a19140cf48c38c8a142409388c30a6d3486991811c98170d141a685291477302c51d84e71471302e27484ef1815309e51384e917592ebe2fe917b08f644c485180f7095e4d148d24b958b96422a359c0ad26521aca509cb5b09d2284a5a5cb9509d22892589c1f3040200ba359c6290d66406a500cf531185237627489cc833f067c0db853a918711ec7aa848e90cb066c9b945298c8a14a4406ce8d215914a61a2834d268e120c1a488c30c4a18a4406941310ca237450084ed0a52348451545298a521cea500d36b097a123c1d584ed1416280410c9131141123765d78865a8260d141a4834d268e230c314880d0c4a2374432921e91bb0d141a4834d268e230c314880d0c4a17f42418b4b091e41341d5821916912196985886514f2286c4708a7b218a46247d44865a6162f44432900d230e1b340a788dc90cb055c0a98864901b5054263849716262d345f68c2717364c2c33684f321be42b4098810b10192c4e9169233098e125c2768b1327c228d2461d4131186505a589ca35141e19b451148c39626230c5d7c345069a4872589c3450692230c6ac8baf0906137c27990c5021621bc58948c391860d341a4921291870d34a0c84ed118550662418d5909be13cca0c8fb905aa1d74367922305d950661a68bd19a422f42461c4eb118628aa6acc34d283235648625419869a421c24184aea82f4d1c1a6922aa82b2a2c2768cd8a8270d3490b54119fea2f229b5c4ed0e7627fa9a3c645204d12b624184aca0770cbc81d51c187820c9284ed09d1f4912b625684dc8cdb0b643368f9ca313186432286470d9a1b3c79f86ef0c9a0d8c2da82a70bd1449e3c1917a895b120c25690de86170c2c1ab486f90de3ee2891c14b06c93a369b48501238122b66ac88ad0a712e36309860d171933366528ccc819f038c7464007819e001a836c18b20d944561a3912699eb197c67a50d38cba448a816c62523110b1e1a491148537039414d424f8aa2093a05fc2c7205900c601880be940f18945035067886e434a30dc62d0c353e8e2d88fa29adb16ac83343118b520c42236c0751ad9063623d846c828f06340a34665804e1992081c2e302054cbe2d4932e81a310a406852078c22)) (q (ReplayFast.packedGroup 6 0x2d865bd8b7911862d827c5c5c90b9602f2384c0350e113d8e2e49157087e422a38cc71921153d2e2778c429e7713bc61b4a49816a2922745c543204539a648884ef132530ee1d5910e977711ec45e4b718ed61242206c40d1a81292652684e71491285650a84e916e128a651484e9177d082e10584ef09da30ea105ca4f09d629220fcc3490926208c240847f041607e401742c1945213bc5dd42b7856e0b0405e4e21815202e40db4395a18a1244240803880bf0e5402f4e1f80ce169a70ec01704b900e601c817498cf041c3484c03a18a124424a848108fe0eec601804d007131967ca815498b7310c2738c5a96e731642738c4096db2dcc2758b6c9807436c1dd43af9786319c6328c0316ea0ebc58e4e1b848e090c06ec0dd00e136f623f848e9a8f351c9df4da98c064862388c0b70e2132b66f68119195a124262fcc5f09ca315a415c2c910552cf60da853e800b001459e4d91800a457a6bac0051c3d2cde0028b369ab300148df4d3b800a4622331c0050cc52d2e0028b4a9a4f00146de4cad800a3562589c005162530e60028fa88d6700143594ac7800a386a53bc00526dd033e00280ce91f3001469d48f5800a43b22ecc0050bb10af600282bc91e7001482a48f1800a3642475c00523692366002909e917b001469348b1800a442a453c00520b922360028fd8911300148484885800a2362426c005266920f600290a2905700147e24289800a0a22414c00527952066002923c8573001415c4811800a22c2405c0051d151ffe002936283fb00140fe47fd800a4c823d9c00526551eb600288ea8f4f001499447a5800a45223cfc00525911e6e00290208f2300148e546b9800a1ae2332c0050cc91e2600290fa8efb001484c4779800a4232380c0050e011dce0028f62817b001405e4457800a115a017c005005d1dae0028f3a8ecf4ea439547199ece163a389c34b21a91c4600280b927a6427a1d7c61305aa3fac3968671136a042c09882af033646e45634391849a16821bec5b1279d02d627784e91871026e04d8e8f0092124a059c29701ae0b3a058c00523124e9c01740a380ce1822049ce3500cf001481a4065800a4b6a031c24d0e3101862d68648807332b40bb4021830a05740db401f800a0454996401d8cb647aa008c0f7025500160588005066e02c47af8005800a38841c84005872202c40338061003a0cac203844b00221eb400282a7105600e400280b105961e9a008c3910162007419880930efa33d42798005057e00440518fd1068e0df40bb848d05960ed419583ab054e02d4059806700c600848d18501234a173440c8713049a007c45e82190e221ff200fc00501620afc3ff88f5107900761c883b5000a02c415f806500c2004400f83af00391d9632f8f8a875f001405882bf0022028c7e88093068e04640bb83731d990e460588093072206cc32f8347000a02d49ee853e87231e6c444800501620b2c15387a70f1245fc25e85d70e6e1d2c7d287b281271d9c42680930ece4404280876481271eb4049800501620afc3b5877324fe4874353879e8127024c0588331000a38ac0f191691e960b2c3d987a70f3e49943d2409381261eb20acc391075d024e058800505960a9c4158093110a1e9c90e879f21ce1e9440887788127004405883310146001415f80930ece1e440588da914ee0dcc0ac8e68803b08441234005800a22340338061080a0194122801f076a3de42d688f0800b223445380b100ca018400e8011048a09240f1832b000a22244058829200e22148939101215a41dc08e9193068e3d5a478c0b11ee21df245ec8f3117a23c2453d17d24fd2236058806500c20cc412448858f1212ec3c8487f9bde0bf2439c65f068e3f82411c28d06011e3608c878c903f04646f790968ef31eb43bc91090f4d20762d685a09033207c40e8823233e206241bcdef06011fce45f8f808f2f131c20b478da12e0a36303849281630a3405888a71aea02cc03380650b1202d40608627067217fc7cd878c8f07081c6df40b181621e92146c7f30f3602c4146883681631e5c05888a70f061fce442927e81631e5c058832f114d02c605980b106ba15bc05a85cd0f4e1ecc2db8efe8f2f1e5c3d647839f4e0cd43c1479790e61e5c3f9887f000a183c31887471e7e0f1444648bd8ade02d405988f90b9a467c2db8e1d09e6440445e487f8c1e21cc3cb87f30c621d3c339806700c2101c225921d24b623e23cbc873000a4654710887f0f2e46128cac87324fe0ed43cf488580ce018497047f3800a019c03088850fe623ca43dd3671e6d21ce8fa87490e4a150c00288730ab60eac710887a90e74b6400288731c43019c030840490f7436443d4e1d80ce018c8428e210932127470e5009869a09fa70ad0091f2523f68ca8e14851b019c032828c91eb207c47a92b111f9487603380610fe515b62d983b50ad945d61d590d88efb1e0c03380630efa45d425950e780ce018410c93990071229e93f88a70f5a48743c890e7260a1de23c6c78d09de1d9a90ed077234644c41d593a50f49439e05980b1060a0d7453b4f738cb63c6a762c1190696388e249860705f929de0318a771c16127c7644a7780ce3b12215c543077e156c873842a914f3dcc53b879b114e388a6bac06700ca35d2884c61322113c6e2d8938e9c43019c0318f1b0946) (ReplayFast.packedGroup 6 0x13bc2748b7e970313b45c05083a00e484a286c47b09ba138c84c850d21052e062778b80944b2e1c2778a24a29330ec1ea93ec97d745245f55151972e13ac5c14a1d943a13bc5c14f418c1a193279ecf3d0ea21bd47a08435220a0d8c0be9150a477029c11192e2a46703dc83a51e1a3c20912916c04b009e05da8b3c54522ce0e5c92c521f87720ecc3d3912b08f6350c41e521d890e350a8d1c3b3234526b627789aca4330ed424792a308fe12048dc51eb841207dc40c51e78cbe3d328e6c2070815472e15f8872a37f16cc7b8439b8c521e3c2a385ab1b7e35b4740904d246246e4442839b20a546e610481f7005d46d61048dbe8ee70e2429d87730a7d46961a8831a86e3029c05d846a86d30da41b851a38a8a0ee482e519f869642e28cac4e909de320a8c9c34f2171462623d88dc9d03151c9914e579b8e395c0a68e80a2ff170c8aa4d438c524e025a2c91d033a274253ccb4514f1033e9ca91e7019e350a8beca0b09de2cb26c6cfa50ea21bd43a486e11b1a4d341b14087923626ac04389329d1f3a3c7ed8408a2d312e44dd514989d62f4a53cd14914f1457e1d887fca29313bc6454b4589da2d12893c0151fa1442e2d485f0a21311ec25a501ba03632e2880cd6908821aaa87dcf45063543b60d483470276439e9988fd102a942962419336a14706a41c441df83be168a355c47d0d550c3e1878320a13f0d4c1c4509d814a4ab284cc47d0c114246323937ea11b13ac5a75055876e4154204505d8ed6213282ac0430925116622c8461017936963238da4a08f01241435035837a0a12332c0190cc90c3e16d830f025603dc17e50238ea23e923cdc4310f354086301854f09222f0e08d8bc29fb3145c0c884e2886310c42484fcd8922123c6d392369d570b0c7554fb389d6305a611c9c10972275a58ecb1d18453d4e11286271f992d269678b489bcf0ec40174b3d88ae2cf405e4d818a0602f263cc0f9028931a627d8fb898bf13a44e44c5d9e8a124262cc3b7214926f64e984b91379315e2758c78987706341dd9076980f04946ac4bc7a0f610125e1c113005d2efe29f853b0a0a115a51fca3f09d2307a5c9c91b09d227125bdd0c51a82153407d4b79a08e40025bbc4e719292dd6281841309b9089e113936c96e715344264b6189d6324a5abc54d16052c7e27589aa963b13ac6074b1b82064cfa581c22525192bd610e81f5048d19f627c84b90cf92a763cf8e2a917b121445e4a57836a4f52529c09107752946312830c949b0d0c94d4a29816a268209cc1890e7206e205aca51027228a44d1896b016a11f436f90c50d9a042c7c98a4d1285294609c8910945304e470442c58dc2053c7fe4139858a04e450ac65d068e43524cac697091d21be20a859e858b256c4d1896b132a25fc43782c4932f3c0427b84fb189121be74690ad021604644cc894310de14948c342c582920b124cac95b12d604e44d1897f0cb6266c4cb8cad2816265423d90ad20ee042c94284f310de250a4cac943125226540f4872f093a4ada162c2d91e7a36047a0909d1bce1d243a884350dc21bd479b833d06c60a2c16249978cb63604432909c89673d4c25941398272268236fcf3f1fe63e742798996875f0d5c19c8ecc8583489436f815389e604c46b44139875e0b045148a51142a0b6452b8b790f921d2427986e11ffa04c46b48a530f9213cc5bc87490dc23ff40988d690d9e0b6409c84e902a60bb458d4a578c26295c5918feb09d2042c8628c5c942b28a45bd8af51f62488c50a4a5198d22dd458e872d0f9204c41ce8c5694532d5c581861305a63fac9118a28932f3ecc6b443af82920b041d7899714a22a744d187c9027213cc58f872d026235a45b9413985b2184c5bc86dd0f921d243a385bb09e61b8436b8f371ffa0c241838131030203c40e48138953b2bd45bd8b7924a23a2c36e8749153a2ddc2da86e10982413a528c34718d22dd458e872d1f621f24098810b09e605c46b481b318bd265e5e18bc716ae2c0c5e59251177e2a9a1d7c14905820ebc5bc87490e8e1b8436b899714a2184c16c8ffd06760c241838131052205fc07881c916c21f2427981399ad204e2162c0cd058904e63e48ffd09962c6c928813896c3184c5918c071fd61a9c4da810b1596066c8dc4a5196f21d243708b7b15ea2d849288fb12746066c54e810b140304c48dc499796f21d1c36b8f3f178e211c5ab8b0317962e9c36e8613116a4a1c3e483c5136a19c42dc929485833f6465682c1132e29444d18a0108fa4314526c113246a2f82500ca4d0c262e4c32f8c3b05b2184c7cc87c90e921d1c27986e11e7e1b5c29d85371ffa451c81b8a010996311a61dc343092a30ec41b4a4d8c2618bc3ac874909e61b847fe8131099635a405a8a4c932f3f6465682c118b23e643e4874909e61b847fe8131099635a44cb4b938f9214745c993ba98b340843a48b7894a7294c0998c58a0431b847fe8a57180e053c4da4fd9995a3822160c2c116ae184c7ec8bc29fc30afc8f290ba9783197c0d985e0977f3e643a38f3f0dba1f241e285b509e62f142a685ad20763dc45e084f9270a2ef45df8dfb26020b92401c33110053f6608c881f092a30ee0f18c3a9f8b09346eb4fa98e4e4a1a7cdc4c11e6d376e1578dda91eb06cc3de88f519e9315e8e68c5696f318c47cc861316f5))) (q (q (ReplayFast.packedGroup 6 0x4d6415d82c9061e0f0a062c027040e358c1a1802703ea14f40628249265a3a5494a85530b061e5491d8664916f41a476d4665a22e16943218ff9226d160e2a9802b06860b6c332888906320e141c391370cbe3dbc9fb453da65a020c1cc9294818b081c7af802705760b240628815068607d49969295072e00ac514826f26620c3e9e9888c818b0aec11681f5040e0d0c013932d1ebe109c187811325ca09bc35591ad0c86358c03385a70b9a43bc21e85370786265a013ce951ebe0d0c6b680271c563ddc181824b048e205430382dd1452046c15d82c9252a08ac29e8f67082211a45ee40278686078c10281f5018a160c3ca8027010605123cac24927ba22dc9f4865f1b8d009e12482131ada311401380a1015e0f6c2348bdd0f293116213811305b60d0c990929500ce0ea43048f01063244dc2cf4583818a09240fa82051d2a0d0c468923b102a4c8494a853d1ece104420a8c4517ba292229ec54d0752160c78080ed0b4d03160fa82051ada3d7c1a182c91a72020c7b39295082211a45ee8a291a720d0c0fa820501064a542088d6d1ece0b242348bdd1ebe08b415d80bd1c4610540158fe5084e0d4c137831b235a03147a290750c8614f2711c881145134e615d822d03ea08147118343084e0c3c089826f235a190c69c8f45213e04aa69cc2db064234e42fe8d8f110e0ea494a4e9583fe4c0a4e9ce9513a6113c4d44e23902a0512443cf672231033e0678fae91074eac20b4881844a0c3a3cac881110e223c3ca888282730e3c09c8386828b4c8424740c58686388c08984b70a1e051476c83dd1ede1f840624ed98a1e2f7476c4e8d9db612de25b8e8c9b8f371c1c249979d1a265c2878f2aa52b1ecc94a4e95889a114c4d744b7a4e212da6d5c7e11db9311623289bf08d131062d690ba987f197c3b9441d9dae3b3c20e8dac987b31146208c3f24ca30f2132cdab1d2a0994757488d88d210f444680af1c3d446688c85a6a7c300342d04ed9932e3b62150c2a104b946b680c8f5b001a154c0ea50198b42168c041806686670d0c1998659071d3c2e7b483029e03160488c47418a6a1d02067cd5b019d395e7bb82dd23591ce639c84689b8f029c05b81b8818b35447918dc71e16395c0624891912214ea187c34305b6189c18e835305b6189c1874997932e3c0480c8c62a7bb09249f48386a35b4fac1c3427b84f646b29eac43b0a7500262228008a0d341a469553cf845e496252bd11300e2046c18149bf8cbe295a25bc9d5096e26fa998cd2b1dae0fac768454f8c0a153c2a8929597860bf27f8c0bb1fe144760cb911d01760d7a84dc45d0cb642dc8bd909aa32b20f43d3912aa25f0ee408b88d299074a5464184e5191529ae8ca8a5e94b329ac52c84ed09d231fa26bc48f0cb611748ef912f22f6135a4dcc4bb13712b363be9330885f2b34277842e959b27bc2748acc945b4f3c2778a2ca79f2f3c2748a2a9bd737ac5e95123a746448c80648a1a1b2042c1d588a11fd54f2e0f188b480fb020403e82849bc716c4040807d1bc60a0a9ddd0d917e929ae27784e709d629aa516c4e714594ea68628b92a74f02a4a024f3b9e76292a9d2c919097a24429ccc9a50976264a48ac915097624429cac3ab21b24e164a4938189ce25129bfc4e712e14dee1268f36a6df15146fd536b822e044441e4fd79d26080c2d98fd704fd4d9e7e383e71a552dfe79a824094332dfc50c536392964d3e2758944a50b13ac48951e5921213bc4a251db83c609fc1438f3523c947462a483da94b717e49014a5994b6296248dc91b23a226227fbcff707b52bd61948af49d8b0d148ed4ded9bda3b128c4d189250941b6071906c9aef01dc6bb51478c2e451a93ad2750b4129de2418a768513347c144534d8216300e1a68c02a68f113c79c43e39d9e3b441f18ed6a6733bb469b83e71dc9163e31286050b1e1eca99bc43d07854cd62468608a2934c142474a47948e13bc60b50978c4a11ec8568a1b229140866fd8551204132fe0fa820505ee2dc23c6cded0f1a4b3c84b458f87aa163a53fccbf09ca13a453f532d840a0144181532b97861e7c181532980564ab61ea92aca6430cc41a18607090211fc0325305876e0ec45e18b70a6070afc12552f383664dd407c81549fdb3fb42c4524199024902968cb1f139d43b696889ce995702948764c5798ae32aa1dec3bd080147e6096918d090212425c5c4830a0247e252dc4e514b52a0e64984ef15051eb63088613171507e60fc83b7076207fc3d652ef8b12161c9eb90cea5c3013c24a51c5a38a1ff28f0c11d005e0ec46c851c58762206280dd1c5203546be1a68091235d32a616185b10692345479a81ff23c1328e65184f719514b7e36f86cca107420c50b52db892a41f41ca4ec582320d2c76282fd259f0edc1d887b2a5932b542758ae8943718941e8847b1435236627988d8822b141415e401f822a08140fa801ea563065c25a52ad890a4bba5c0c60705be4bba08ac34b07060c0c08a87b2803f0d2c00f87b305f9285e5c08a168b8f171c2c44a1ba7da42b250bca1709d6286a8b0c62522c13a3e6dd8e8ea53f14049ff529589ce13ac65d528d8a921ff262fd0ad1b4e30ea05ac62d016929c662f8a6109ce29c2521cc1309de290a06bc0d706be2f02942c50927fd49fe0208244a47b32542778a8496ff) (ReplayFast.packedGroup 6 0x16a41d185c10039160e28084ac8af7337c67183c519b5153e71a8145265514f649a89371266499449d450d8ed64522213c6031b1e1daa103cc790332044c1038067084d081e5e18553040e4c5a0cec9d5033a263a285c80f114e4062230d1170b49109e63c8f5903322b1a20ec53f0a764b4c1ea43d99a6e3bb41f68efa87ab4f4c23480bb04ba22321e9d2350d55077e1ec915b21a202ec0ef43a38832153418885c11d210e1e8e489da868716a4997859e8663202c99788ba828b00ac0a2431f86ae12dc18f42cf816e0294167431f8a1e1f8477c4317882a1aaa189c3cb1ba1081e7c58588825309749f04027825229340134145882a2f82013c331025223d4013820703ea05141898e3503c629c444e8dd50fd249943ee4313862600641988b5711010c4e01381f5102a0512181c91f09de26c20a2c019260a0512094c33102520d0c43f42dda59e124a094c34300320cc416e81290cba0b2c854920106a637a4230910a8253046409442fda1f60e12179cd8f0cc504e62a9901903aa1732094c01902260b740948027040a07d409c85ff091e0ec444b802e82730cc4440802705e6006409c835302560c8411882fd014202bc235901485fb07d400c8a9d11122f1a09cc1391e8a0c7a094c2dd004e07d417e830306a604a2181c331004e0bcc31481f5063e061c094c129014206e217ec1ff040a044c31482f303ea0d0c198813906a23e1417e838f0c8604a404180af20c2406217ec23b0c5207d400c878f153a22241e4840485f7154c2d342dfa502137a16ec815004e07d4198801906864c84089940326550a8e209850a82530cc400c834302264cac1d8907681bb328c66584f51965024e6518cd6808b32949318ccd09ea32da013c3311eee38ac40a8019259e4bd200fc4f518f900661988093004e0d0c00c8e2b1f920b6c3148231064201c409281f5014201942a986628033011440a801f0032024c1a1853d00e2029c05282c906be0e12022c04501260d0c0ff82bf10063da41c7864323c5011606e8093047601141a1853d0251073e7df838482530e147df807081bb1f347bb809306860c0c02187b305ba18043038f69004e0374121838527d20a8c34f835f07aa4ac206ec09306860c0c02180dc8127024c7cf8026820341dc3998c3a8127024c71580270c520cc416d81010642073c2138fc9044a04a20c4c02b243904a683b811322061ccc8ae4101804e38ac31482db024a11ec83b912b03a622242b18d62812704040ff81010126197c198802706861f3417d838f035a04a40c482fd0c0e180416f82dd0962197c198802706861e7c1ea93dc8313024c17d87cd0202013c1a183310cbe0e3c0d68129004e07d447593dd0c4a062217dc0930f9a0bec15d834301260cc44df865f004e0e240d680bd0a0e4ffa115d077072e30ea080c0930662009c11588151eee180430383430606197c1c78101206e06260c484b084570cc4049881504560dcc1a18c3e85f70d0c1b9865f0bc508ae15d833106860c0c7bb82dd012626fc40a82df0c02181c32f8027071240dc0d684b1017a0f4c99541898496013c17981f5117a15ec12441018686395a049c1890662024c16d80270c5241ec7e48e2b068647348ac81f5045645749a284870202431a09cc31d045a0e12049c1890456062421382db004e44ac08980930272028405581b882733f2403340938312109c089813922b238ac0fa8343004e18a47e48331012608b4189838f070a44243218f8520b64062049c189084e044c16d8027225611ec1a191cd0272456423283c31c5647cc0fa81e30c523f24198831d06a6024c61e8eb90a2a02bc444841c84570b6c332802683130cc40c4912d004d064e9a283d90b1e12ba0c4c193102a0cc4013834308f606240fa820521fe4a520c4c02708f6064c40a833106863ddc0c4848e83270bec0c982bb02721194198822b040e0f0c05a83331dad08ae7bb824705ba08aa17dc8150662009c1a182fb07aa153c6fd82df05ba4caa17dc343102a009c198854f1bf618945c0419382721194198802706860bec1818ebf03ea28a418b81930f290c5e7b78ff10709064e1a18303040a205417e87b307aa0b7c302860103ea200c18b81d7044640b45ee88850a1a064c89b9060832736240c99108862f0d0c17e82df0c0a1804181847b217e22142868317226e414a18bc7b305be064c2c142fb86620bec16e82f304820c5c9f48dc704550c5e17d811b102a1ecc3008113255a009a17dc11302362054198802706860bec5dd81f50f2904e6165813883134cb49994139868619741988387071e06240dc80a11ede009c09c8e2b084e3f2416d86291886049418b847b0dee349c1d1809326a9310e3148321039e3564475907b07824cea09cc3430cba0cc409c4129a06e4e3409445e38a7e14ec07285e314af10ec234499989a2352213dc27b2705265e3808d1c917b45cc45e802e932745549fb46658a9a37ea1f8c3f10cca0fcc1f78d4e8ccb34fc1fa8f088b1f02e47e545838c02163c1ea8d89221114f66888f0a804f32b401343f19e1a3c941f88d52866731bc621845118c1009e1988026861f267c4c9845113310316303847f17860c02013c343004e295c16480db137e0ccc7464027868638941a18f5f1d2a009c99680c51a4638ac7bb8dbf0496205416e93331452)) (q (ReplayFast.packedGroup 6 0xcc5d180c50196263409791f5240a086446187490ea20eac37086f524f20d8c06681c712f23cdc19f814f1441032e01386310e921d1c3a887251e7e1bd41e280cb0a86156c1d59279148e0d8c157893a825f32b454140c59746031409789de818b2e8c8a280c4825f04bc31887510dea0d8c1578934825f2ecc5b486310e8e1b7c6568a3a825b16f47e140cb985e49ac57640c598662bc49358ce4818707d42864033995a00ca044d22f017900ce0198007011207fc1a48dd90602181c16e4089911a02243c78cbe8113009c4468007006602348628e8f0186172c2e480c5019602240eb858120c2455420240cba18a08fc1ab8a71145a10bc50c8a3b19f21f1a044c02701120912062c647106d02261ab829b059e3d7409781430a32357c9378088818715346e980c3043e075c2d08647018a1242061c8bf0b0d023631283d117021992044cd371cee3a643848e16806704644468007006608dc2a6808907fa0ffc867858a8113001c44682f705e200cc11b8335047e40941d2854d1bf601bc013880f01860fec2c485c90112023471a86ab007a166c0f0408d86ae455409f868f0c86032c2d24089800e2234019823707f6162417b82f1204a08fc1d2802706ae15346fd80890d1e190c744803d03c209342cd86ab0119030e20083cf21b20d5c2a68dfb025a030c09fc1bb13aa143c738412d88020f3c86c83570a9a37ec04480c3818622f40f080cb849a02365388a2d085e28643e38a3a811326f461186dd1dee174475e4033911a0bc417b854d000e009c0198113023602241d8848d07f218242348dd9040e2f0a044c54d1bf6009c20290d907960f3c044845f01862f0c103808c818702ac74481b70a324bc2046c54d043e078412d92b48113449423582450142087c5e14033804e223417882f70a9a001c1f08dfb0226046c01983b1091a17bc1e08579048a374c1538d17005e078481d824d059e04fc044851b06ae3bfc74c8ef71a6e36e4214841f0195022616f9221142e068c517403d87622f0a019c409000f0c7c003834b0066010408c8177036201c402392788067223419a812d004e00cc1999279000d00ce08c8007911a04b401382e7000e069c020823f047a08dc1ab803d008e06ac0388eed1d3236e475e8ea30f9a071404680331dfd00f61ab8e991bf236e475e8ea31dca00f413380c3038a07bc357868702b602221acd0d11eda167a0d3c027111a0cd40968007034e0cce514835707b206ae85692e4834f223419a8a29000e04b41f8827b215a069a003c88d066a04b418f802705ee0bc417a81ab047e010c7b48fc700e2028405280a925d21f347e58a290666123475480670a72182431584a91d7a39dc7768e171dee3bfc77d828f000d0cce3d9822b07b906ae4468335025a009c0d58a2906b20fbc1e1833307b10fbe11592e486b30d641e1833326710d6679a907725ae221a0d5c88d05ee09140d580491a2d06ae4468335025a0bdc12282f506b216b40878285145209640d580511d522f0c2c8880b072e167c99b93f6835706ac5144359945206ac0288ea90d2e0eec1cb83c301ca0f520d5c27b07e210e49ed412d863e2234096823d046e0d641a58041023205dc18087d9035606c47c58c0a86b32234096823706b20c7a1d2c349220d0d6661e80431ed20bc47e380710142408429c83d325a508ce2248518825b32b409642078a9a087c53e412d825a37bc4468335063e04b48568a29040e08cc85693d70a9a12448628c3d0bfe083c11782230b0a455c18086470692075c8304233911a42b42488c3d078617fc303822f277e0d6418042078a9a234c24985ff08fe496411782231046191c1a48f6303ae16841d29060825b009c2a6888d066a28a418f82f705e20bd408d81130cca04b41f7848d0c121d141e1868306ae11a42d68dd9050a0a1c7ab853504b208cc07280b1040d11a62bf8469048915fe2a6821f03ae15fc40585a688d30a6c2c443ef911a0bc4332833514520fc413d848f087217fc9df4333a5d2200c234431f911a0cd40138a51178e08fc11e8237195a0c7c1ab804100863f1c03880a50f9a3f2c70283ef06663bda1f7ca2906ae2e8c61f8c4307de3bda621ca290c621d243928c3f097a0e1c8c589d0987f06ec74e8f2d1b923b0c7418f2500ea099c92793f901a12f1e656888d066a009c5e3831e833b067448f4bc7823628a423283c30e8a2f1a61ec491215a17fc95c4a51804e223419a8a51096e203a5e3c46521b20fc4524431fa15a431418f4ae393ee13a457141dfa1a2077c5ddc02d01b92b1e889823b158d2e5640580dc96ff426c3aa4b57808e01c2563c4630be11f7644285910fb92a7621384908d1f01bc3478a4da2f606dc29f48bd82361432146c28d092607d410284268b2315542c842ff8236206210dc59b001b003410d81e0851b0a3417f44618a9a2e5423048bb8dbe1d1a453c427092522761dd93c71016154c3ee459180ce16440409018911b009c444433386663cc44f2488986ae3b32440cde51a76137a40ac815007121fe28080b0902b3f440528f94901f0d5c77d48038176471a3f4c5a921991f769fb80bb02511f3605380a90b99164603385990b2202b409c40dd8aa60d0a049c0dd01251ece8e087b31e120fa478247b387de0f9478a43a9882a0ea23cacd1904fd178e8128b7e8b1f) (ReplayFast.packedGroup 6 0x45643c18fab1036191c0fa8205051a086c44e41c5838a00ba103c45321250316103806f0189081e9d380c483f30bc499a41df876e234a0e3c5a10b46154c20b419f805e23ac07b84ae8037006c8ac8006829f274c18740cb81964b4c52b8a4c80371e0c00d40cba2ee02e40cf401b810e032c00d8f531119037631482db004e00bc032821d0c8a0c7419081270531006e00d81f5040a109c003808713ea03740a780cb0b520b6c01381c703be086c45382f9022642e42a792711492081c3d985b5255607e480c41c7800e021c013801b03ea081421380dd029e2a7408981ff007a123a0a7c20503ea0b6c013862905e60c8418e8553024a22ac3cf40dd803607d41028427000e021c16d80cb01ba0bcc2a989f50922071c4678bc281bb075c116820503ea09440a782f9114e0eec9e380dc829f16a47d590b9029d094621385a90eaa12440a7c027022607fc0a7850f1b55086e1dd93c71729071669d83a881bb221406e401b800e021c40d82db0706009c17381c50236044c8958067014202ac0db801a838b001c043881b019616a416d80270236044c0ff80670436087c1338251005a0712128c6f70bfe0942133c21d084e09460198342843f206c089811b00ce0b6c1c1802708fa05145e1821d03c2096c10f421b800e021c40d81130236009c0ff806705b60e0c2058645019616a4924821b005a087437b85ff043e09442da848f07762dfc10386dd184509462cf841701720d6c191421f83620c8c18d8195210e35a210dc007010e206c089811b004e07fc03380cb084e00bc6808342840f186c316862f0e8e3cfc66a9242838b4ecc2cf829b048506c68dd937109bd053e017841511e503a680c808100ce21bc01740cb810e001c16d81a70c5a021c003814f08f61244089811b0c52009c4fa82db019644ac2c880670c86028444b81c5149a13cc2258dd501d1056623d84910226046c16d840b0c8e1644895414f829e08140fa8159004e001c04389f5084e124408981b103ff02ac4558d8f0256482a0d8c1c70226109c5e1848f0fba00f432192710362107407183d4829f001c2058647010e206c089811b05b6009c2c8814f03d707ac10e86f703c217fc2478993017207e6853832283d7046c08985911b1e0bfc01e889c829f021c003881b0236044c20586470b22363c3228159004e27d416d847d21b22f840e383d30756086c10e901904b6053c4de90ed184607ac0f7c4ab231507ae8b489d0838f38d48628317178507160cf853b024e34120d8d17b0a6e146405d84490822445c17d41ab854a0a7c2d041a78c4e08942a686f683470eac8c54159810e3b6a0a7c47d091e1a3c5df8f5d0481032e71a80ca827f11249fb410f950a463c540408d8b6e4a62043c329000d01360268814801b24c42768906800f1e0c0438007001a0d2c94d400d911a0cd41818007010e196c78d8007010e16a48cf800d0b1e02344b3897d1242043c4f1408d800e021c2d4919f011a242c277895c811b001c043800d0b52467c2c7808d027e247448991f509ce1d1c36f8916827f26b4087d1f50e920b144da408d921a13bc4b6400d810e001c2d4919f011a009c4468335001902360438007004e16a48cf8a47000e021c7b98027111a001c04385a9233e163c046890f12b2262c27491f511762612046d19f17622ecc10c83ab2172309c17a88d2810f223419a808d13aa02344eb8027000e021c68a824d011a261c12f85cf021e25cc30689611e6e0b6437186e90e961b6c3b191f5272e0c247dc91ab228e2744109811f09e616d47b089b6821f1d647a18fa5086a1d243a886e10dea0d941b180cd051e0ad4364810f0dfe0cfc4188730821f2d7442988551e79023644683352162021c0038d1504b209341a4888d066a009c08784bd097228a409f814f011a308a0a7c4ed229632b4485413f800e009c4c1808d995a0234654410f8586373c087873b248a1bfc4be410f9f661d642799221183a46bc98080b0810f32b44468335004e001c915810f027e0d5c7478087029e488490b8a17229643645e883ab058208645a2414fa442485c50b914b161a270a043c1bb1236021c6c1413f8622043c2e0841903ae16247ac90b30c1615348ee824d027e308c86c83b71f9e17ac1539221142e452c0d18bd0827f477431987510dea4bbc2f582a706c64882087c3a32456043c097d2350da5043e5d1810f0c621d243a89221145a285c641842f0dc21bd443d9204821f246c1c38963220a28fa07ad0d121424d1488690f28197019c84c40c588ba196c526403f891e10c43a240339016123a006cc1509de2912003c7830066001c013888d066a031400683e105ce279401f8bff19ce24146718af3120630d45d28543055e1bcc30e81a306c6094437787250dc24f9c875918b1ffa0e4c0f5841b01ea1be201fc10f019604bc09f86150b6e0f142a192650eba1d7c3b093f30e4a1c7c339918b0aee15d494c803f083607140ac81ef0d621bea09fcba115de0b64157836322e21bbc37686e10dbe0cf42658cc8825f2fec55a85b7078a11bc94c40cb8af6032c575410f986230b45b58ac1176e16dc1e2926505b21d743b086e10ce6495c19d40cb9bb61d8a062c033000e2234062800d83fe0d242d68ea9021e07e4178811b117a019c81d8259001903160198ba3004e031406589e7004e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc10c8b85245229aa217c6cf075615649cd85f90cfe0b4c5ac4333965a2fd48ba821883db001c0f684ef174618c43a486cf03fe0eac10c8a8683ff125486c81fe83db146c08781ed1f321d243a387510d9e1b8479f86f506520f141998c1086530ca452141ed821e18347cc87470ea213bc36b86f5085e45f45208a1f116a26d48d0934306c607b406680ea885f3e643a786730e921b3c27787470a8608641d5841b24b6283452d8a20803b117400e87550b8645ec15e421f821e001c217821f02972ccc5c38c1714ca2f6c30982d3136a1cb40a58fea843f196c6df821f05863aac05a84550b5235ba22ac3ad043213bc543421f821e087a217c10f0b52196c36e85b51bba087a210c60309bd087e2d480072325043e10f810f242d087e210821f09da244a210c10f06c226a42778420884f1a9c574421f821e087a1f7c6a713dd0a6e12d81e084c7150c929410f9b7e043c7158263242227745c990c5211e37aa131d2fb021e38ac111c2630446099e3068f990e921c941f788a12189098e4aa82630c4e2dec1f7426387de436496c917c833f197c31490772312063485683b1023a00a401180f7033e1acc2838b3c84471a9c56a84ef13f1043e6df8223021e425c3d6800724222e4c14d8a1c8447197c11192fb0d4e10bc23e929f171a18c43a486cf125613bc70a89ec84474bec003810f17ea115471a865f08fa0f04318874904c6123c18090f109e614142139085167a16d415d82231fd9098e0038bf508fa36fc7e6410fa5f62e8c1318dbf000e11bc27982670c621d243a387251e7e11ac316862b218a43646a083ab01f615042ad89ab13b213bc08742678cbe001c5d190ad253e099a237c30108d72e4c1f7893b0d4e4bb21f7cf990e9210bc9f18bf484c7098c2e083ee84c70b2c13180bf1f463aac79a927e828b11f40a243d58b560f521d4c65b075111a62728b0c885344fc6b2440d800e3fea205c61923310ff62d692748163379405843e382fe3f4a1eac0bb22d90bc607c88ac84c736fc17882630b6a001c90b83e3210a13cc180c40d2189098e13182cb0cba001c6df84290601098e1318dbf2436098c90b8263000e0f540064263859619746df82630852001c5c98ba30c5e1d2439283fd0815098e165865d04c610a622e910a884f4f8c4aa426385e216d416580071b7e109c4ee8429210a13cc1314427974618bc3a48725000e109c205c46927c6102a234cb3316aa2ff459144279b7e001c1788427085316d484284f317461974316929f1ad24284315859721320b4408283c11f6a042c469869705c9109e17885b5210a13cc1658263813242842cd826288172bc42058aca85e30bc4712441d8b5217a2205cbfd15a90ff62178b9324a22fd2180cc5f06010fbe178929a87c7486c21783d5a4a2484a0ffc10b03fd0f4e0c28d6885e30b2c6d240898f7a2dd404442998b5a0a6204ccdbb01320bc21e7c5b71c650f2e2778a1084cf042c13343c193d613bc54743bba1b2135a17dc2fb05e90ea622e8d0e8437151410683b30746086c8d143a59c6a11f486c8f0323450e8e71a847d10990e1e21a866887070c3c24743798a06104c850434ba7aa14fa19acd1f25463a04187433394be1d4437a87490dc21b3c5ea912316590cc650593a314650ca65eb8b2f22462982191c9c10976268a190c5470b5616948bf887c863f180c9b58492863b08948b042f38eca0bcc67a4317897a275a187c3b907664652180c91509de4e6217fc015022e00e217dd351059f449c16742f583660d1c87342f381ca295a178c65f0a7d0b76856818d08f6369c6a1811c859f06cc9798c64832b06546b442c586f219220d4c1a927410b061a682bf1fad0ae657b84eb15f50ad657b8b591f822e1a151d2cd159d0a6e91191a0851b0a345a740d788fa32ac249937520fa029c06b4299a14a44541a682a314ee0ae412b827e851b1b7c58442678c621d2436781fe843f0d84678421b84b240ec82c85c9082d081607d849083ff28647c98bf483eb3e2c07441eb90fa3a9c12e80bb22a906c605292a48097044c01c804b102906ae12c9274834f1cfc7f1825282b302646dd853e8237153438c4113a63e1d4a080c61305b244f206ec0c50a6d006e22b853e800f001c19482db034e006a026c039009a4a82065ced11d9e4d9c1f140c5a5ee4052043c2a5036100f60508070803732b400d402784620c6a00dc03d0036021c01340658bfa17fc0d581b0807b431400d4027911a11f471a814502261e7c10f401b810e2234013801b018a4a743f29077111a11ec248811b02260b6c01e83b103ea01940ac864701ba0ffc57a40c5810e2234013862905b61e0c08040c391060d0a013c087111a009c16d801b01960814089811b03fe019c13386230186031491540c3810e2234102811b0226009c0ff80670196030c0898087111a45643c182db004e102c32381ea840b021c446881b03ea081454e40cb810e223401382db0436044c08d81ff00ce032c133c6f70c12087421340cb810e22348ac87830196086c08d8027022607fc03385ff132a0cc424740cb8436046c0138087111a044c0ff806722b20b6c00d826703ea109c3048623051a190c06580450a1e12dc79540cb804e032a146c2510252029c14b92e284cf22348ac840b0c8e386c128c21d044204a210dc087111a) (ReplayFast.packedGroup 6 0x459c6b64103844a1514313810326da4eb48dc83971ad915fe1088f79241915ee80d8cc488d7189c23545798b5a105409f82a28ab33d1c97f455386a6049c18d454f9b4e430a29ccda707b514d63218647071d0f4e85583d289730b8425c44a998b20e2c8e24375868e0afc164837306ea4bfc9a880f918b249da208c11721b6124a1bac2bf05920dcc82f8374878f10441d883c68483077c1a982df027a019c1a884a90826105405e802f043a0902254c35305be0d1c71290a1027e190c1c7815d218909061a38e25000e502403786430481067e003819f215a0634254811c86bf0d1c1a990a2854b0b8410e81d303ba2812120d3e1054a09020efc11703bd0aee32f88731f6e502415d835306be0b3a0cfc8f5033e0b72286c6030c0e2c6a0cac0ff032a0b7a0e2c8d3022e044403381c48a0f10c48e24503824a2d2a26bc2250c4e005403683b7267e091c303920c89530b8c07b84a889831cd494c44bb9fd2462a25cc1f317f112ae63d83bf192d0b7e23e82de895308948ff446f809e0842152d20f054911ae8ff80f7267d117e3068c1a88ab0964151443b890a00ba217c21d03e6090a17fc09105fd109e0d693a087df1dac7e643cb817a141c1e688b12336181c331427d810209f202ac091040201b41db811700a90e2e01482e1043a4cfa070c0e1166d0bee36786e105190bce2a68f8b23b90a960e88210827f04fc2cf4089800e0222151d3010161041e67a87650876117c17a8191167a0a8c3c482a505f6041c09e84d90b4e10c403342b98cba502a06bc0d712550a8e415838a851b403495e93a281af13ac573408981120a8c06b8557051a308c50d9077075608644f1428d862e02d206bc3cb0546035c0a58347051a2ccc64e8bdb0c6a1d3c33987490dc21b3c74590011932078c9d788ee851b13ac04480d70546052c84686350e921b3c2ab8bef173a3a2c800900d0c26335c0f1810b24861a2c46993c3051a294c62042a381ae097c15c84eb128a25744b68f990e8e1b5c3a486e105450ae606b8089129618340a58557051a300c0858fb112e50a8e7458fa9209d0a366b0814b0546078c10081f3221e0eac14642a3829616b46b082bf068e310413f809104b2457c146c76b0c5a124c83b811100ce0b94304868b0c55035e04480d7051a49ec35392c8851b109c5a740d78112035c59486a70545035e06b82b90d4e3e643a384eb05190ae67cc8747057213ac235428d95521b7c54f40d79f321d1c06b86a7155a1b7c55040d79f321d1c14682b881134bec0a580d705e60b2415d82f501120b3c0c88cf481130bd43de8cab0112115c63342f381ae052c3de81b30cbe0d1c5e08ff10a761d940cb845f05f61e2417a92db0e0204f426c81171c3d035e0a583cb05e6035a1afc47d01110b3e17a82cf1f29035e0a587bd07962f041f7819706be029c14f82a505ea0bec26c80d7201e04f42d381170aaa00ba1f7cff10f7a197c34887110e710f2e50a814a8783341c8a0439d9b2a15cc6e043339dda15cc75143318a86481a0a5c00703fe052c57b861301a2078c31887490e4a15841d593ba829703440f188b509de052c50843298926013c81f811c84cf1a5c7bc41ffa79603420a5c0d103c63e643a487250ac20eac36781fe81a3001c0688dbf247a03446df814b021e303c5958a5d1f32099c6f5414b800e03446df923d1b7e03440a584ef14ce1844194863081d703ac18443298e8e3cfc3a486e11412299c51893a318d23ee4098839d14d90c0679f86d7228d099e3a487510d9e1b8437a91228297001c0688dbf243636fc0688b93028b140418040d1800e052c0688145166629946df8bdb1d160b5464c854d04ce184463e847b16063f32133cfeb09d2042c8628c86828b043c068814504ce3e643a886f50e921b843678945224625b2133ca3b161e2ea410fd2231f6105167cc87471e7e1d24392860d140605142d68a2b06521bf42ad414587de280a068c00701a2099c27784e7043e3a2c0a28a7514de3f0412686dd0b6a1cf20a2c21f1d1613bc0a58e3508fa0514248843102163ec45b98a8686533f147e0421f89de052c51b8a2d0f823e6423e81450e921c947f382190ab628cc2a0843110990346133821f04be0ca42778bf50f761ee4508847d1f32230c3a4874f0ea21f2436e86e10ce61bd4279843502fa16d41b184df019a0a3c06881311f86496c19884c1067d099e19986a709de099c4fc4333843e043c1a783cb0c1a13bc90983c125124a6c506432989de27f210fc10f0296087c2778a3b13fe3a2c520862716f50ad62da8e32843f13bc513414b8296043c10f8a172442485c8a589a8843f052c27584ef123107b69cb8e8b1e21052e10f845503da15bc003846f056a043c0a542b5821e22d43068f9904ce1d243a387510b5a1c9436786e11e7e1b5c21786f50652156c2fb8dd7049a0cec15a8ba910920cca237c455000e2bdc30986310e8e2fd4599846b8dbe2c1222ac1ed000e115430686131449115627784e708aa15bc31887490e4a1b3c235855b0bee3fac085846f218a29d2237c10b0c621d4437a87470dae3cfc27384ef021e43145388a1914761f3c199446b875607fa22acbf513f6184c50886310e8e1b7c4fe433399fa0b4c36e934306c63e747be85b90306489c4da41ed800e07b45d186310e921d1c3678333116a)) (q (ReplayFast.packedGroup 6 0x32c02780150c8a483c02540f781ee02042d7831e81ef211407b410387e241e413d40f783a2001c2e540dd83a2097413785c50839032e0e880070421032625d918e818717dc8708dd6813341641ea9116812b07a483240939a8e0f5a037c3d10c4a4fb2036d3110f9a43f42e6405f98aa23f202dc525136d011e0bb85c302e901168a984168083029c83140358a9e0f6a018d29d1d19004621e85cc801f0cac00d801102423ef41958011003612dc007865f0b5e3b541658ac70491003e19584b7003646fc0818dbf001e444c05387cd222e21f2007c32b0022006c25b91bf020636fc7508305049234ac1378eb10e7e1a8433c82bb013236b4018800f092a14e4065400f8aca003c1bd8e6c8023006c00882311b7d004600d921900360cb41958e8d237e0aec195801b065a089474691bf03ae00d41108dbf045a109c0088425086602f42d790b908c64242008cd2b1d620c142138ebb00224374064828b1c1e0f8c7224035803600d41168dbe806b0cac00d821d049608245b8401b8656010432f803511ea011402381210862047401480f706360d441a9801b06e6090c97d846e808f0cac01a804111ea011432f832d0442011c036823504620474213810f01f22cf488089ca808f010401a82250442197c023835308ae0372023c2250442087419588f5008a197c6aa846f021e037422b81ad177e0cac47a832d1395011624884950bfe12041db838b23c1010601a804100da0cac02292c7044a1e9c2358046808b00d4020806d07c20cac0238045057e08d411d805b06360d4c415806f06ea104c8508449088a3a8474b8ed31dbe017c768406f86e60d4c11d811d21ba179401482df1f0a143c76e8e451b5a39b434a814d0b81016e07f8f4527723f6c0aa4045865600d4020805b00da011421791c4808b016c022832b006a010419681210486078c02382fd021612a430582410656143c642863102863b7202dc045065600d4020832d0486078c02382fd06a600449ce806d023a437407d82df0c16143c923863101263b72022c32b006a0104023806d043a0884118876b00b60c648e2806f06a602f4196832b1ede437429a82df008a0d148f140459fbe4f7c068804480b7087403691c506560e147a2913700da08743b582311b4e42ac33d84df012a0cac905821d03ae030c195920b04a1011e0368b71043a04842484041806a0cac0208627044a23441c582bf048e135c10840418656011c02080350242124402d8353105600449ce812b032a09bc0d2841309ba11242d341a586a60dd20cac0470656091a02dc32b05920afc18d80ff1e8a065407b805b068e045c965405b865a491c08e804f021d011e0238041045a087415f803503ae016c16482bf065a0cac926862f06a620ac86e9101021e0116287804504ca2b8a0b8c85d1271011e020822d05920afc196832b0c5e0dac1b9804702e205dc2ac92e680830cac02082488287163459a40939e92024a090c5ff0a19024e049812121d643b2090c3c10af5010610e80350242016c090804106a604ae86e82df14b10486020832b02420d4c095834702e21564248412b86560d8486281430b910486020821d06a600d4195836d024204ac125804f238a16b40d2412b88de092a090c04106da0d4c01a8121043a0cac24885590ed6436c24a41219ede06e4071901480830cac1c280410502317418d404186560e1402081a907a6296204ac0952175010601a8121068a0cac020920b205e088410e9137070a092c100812b034a06bc08880bd078e07520d2cf6f0e824052095c32b0082447a090c32b008240bc10e857f0495016e08b91c4808f0344915404186560e140c38040806b00d431784b70cbe011c1a888910a7d00d61958035096e197c023862f00b60dac3b9405b86562342020cf4527c900d63178353096e197c1958305008e439402d8041006a0b2411d80711cda36b400b801500863e140958df30d2a0484707403580b600d4195865f06a60d4429a838f034a4f2422d41a580824b8c750824301521f3413983dd1dbe3ac43e888c50e4d016e01a835306560c14124882b084a3a841238d2b1cda017413780c71d6201e439f82910d6e1a340bd81791c1e03fc72240358656197c872835306a20d8434f81d7006a010411a82310a6a016c166845a80b736b47368eb108663aec7078e970516016c0bd82b2806b0cac32f90e503ae1a7c10e835306a2146c01a8535036a3e3422d403586c208b47368d2b1c1e3a5c063803502f606920dac24b03c638c43e8853c808f12dc31781b506560dcc97184b7036a0fbc7b48071008e12521f7c4b70c5e0cac0d98373043a0fba2fcc0d113950fbe12585f904020fba317c32b1d99186e0148015042117e612585cb84223de49704433884a0f742e68ed108663b7a25bc32d096e0cac76d45c98a1e1f846948e6b1c861d346f8456ba14e405c141420d9cfa3a1c2e88e6483f707ec106848e8393072414886ba863f0ed418f85668a97042c6a5415182a238bc0a891331bbd081e527820714f507ee2d9854b03f615aa106c603041a1daa2e1c18527e1116e05e845b132e44a22e0c9f313e213ec4fc4589a1e64ec41ed83a109b91616311863c8b0323d408182dc8aa716ac8f3425184a2469409444478b32166c93941038c4e151492a822526da111c081882b0aa6) (ReplayFast.packedGroup 6 0x253415d89530a520b06871816484c747f44a982bb226225320b2c94125aa05944a6894f12aa195c13189510b6e0b02131d1fb216e477c509893c82cb4b544a7894d12aa251c4a2865712862ff4391871704c6254486a84ef270a059448442cb8cae10a481482cb207a253a165c9470c2e173c8bc84f3263a45dc23e90f0857718b415d831f12a90aee4aa82cb0c5a25043ba877105763e643e488c30ea210d40be86f506c6251414780cd09d613bc33442cb8596434c4a842cb86424d3c16543218c5a24f430986310e921d1c4aa86e11e7e0c7c36e83c50b6a24fc7cd894e859725544a59381129218b43ba87711f321d4437a819f12820aec49f85b90b761f24461836302fa033416581490cd10c7e4a9831f128202244a284eb033e252a18fc92312a6183418f894f128a13bc48480cb2512254218fc953272a086218cc77723ca0c6490c894286370ed485e804f01f90c6618d874f0ce60c6218dcf9912a90c664a2844f1b7e175c18d831912810c6e157820312450c662a9824286233b042b442fd9a6e0fb477640e18cb636fc86a80e11d950be66e083ed19d10b364d893d1123d04162d4810510f90b2e7cc87490dc21c9436e85b50f9213cc06881e31ad204c419e833f0bee09342ae887d24210b262a683908093012407c816302390b0615d903d129e150c30a864d27e61d743af844b0e4a1c7c2ad857507560ef215dc6dd12a50ace048828285034d4c9e68280852b47c436786ef0c320b4c366866b0dae17ec7cb90490e5e4adc7be8365052a0ab40c184a1086a148404f4291804600a4603428d8a624c9a144cfd90a1d0a0695484de841f131c10740fd823a03f4247427b8c3a16dc8b742798b5a0d34143875b0122115213bc1e304e70abc824426f8c860d340478ceb1a9509967fa93a303c61b8413f86ef1f5909760cd828c84a30a9c3ad424b863e2112124c47b0a06431a02fc05f1c25091e5ec930d1661090e275894a8387005c0e14241898e143a11ad07d11a508c668f8007001e3a0468f8007001e0cd48dc80071a3e003c31484850b56151c1d3904d20a5067e19580070f1e003c47a819e8097012c9c5422d822e1daa10ecea71eb23612108ce9323b2226c15f82030582178a0edd1db24c906e60ed900c835b186418393131f3906a623d8621032741dc24883b303264fb20bac5450c3e4f3a0b7d11118d502d60ba81a9180205bc6258c53035a06e452590c11daa078c1088b6f23de1b3479f8ff30b6a02d47ba8bbd1ffa194c098813309e635a46234211835a06a460082cb02de312c32e90cb0372084476a82091d5a16bc91890c115860cac22387d0842305bc9848c4a837305bc6258845035906d676a8d6d00960c820d6c1a9180205bc6258f3b035a196420741ad989e314c62880b511c231320d4cc53177a02d47ba816f18960b540d491970c9a078c3ae87630dc21bd4090833b06c6292c12682a704c22b0c2d99008835305bc62580b5189a16d42db8c4f0a8e21f4126930d03c64e2a0b7c0b5189a21e443b8c531eea2ef40b781a518a206b46278655035207a48cb8b790b6a06be153841c835302d46268c531eea2ef40b781ad189e06a456141ad85aa150c1e28d2128021d743b1852b0e4a1b3c370867f0242156c80693a301de0e4c20d84cd08f213c20d4c87710f202d46268c531eea2ef40b781a518a247ec2d8837d16de16d47cb91ab03c61d743b186e10dea048438d834d149506964618fc10d4e1b743e48671019a05f414985b723d105be5de82d5016a314c7ba8c4d1802438c6288631260e49443a481e315861b844708c4f21c202fa067c337019d02d60b780b482eb001c58c40b598a602d42da86dd18a105be30f8c3709d63e0462440b582de31440038b19016a2b0c0ba86a7189506560f18dbe82eb21f42a680b51d223a9a05ac5ad1d2605bc62880b50c4e089408d416f8286312c30f854d000e2c6446d91830b0e30047b3822521160c445b785ad189e4824561414d8caa17a20a1cd87232104ae2ff8f81037618e43228394807b004c01e405980b2083c29b41218dea1b543749122822b2c8c8008bca821f18c47cc860f18d901062d78041074e043c20b8d6d1b7e110c190826f0bd5043e020810f219619542f58597230a0ed442285b501c2485c36e922a821f36fc0fb810f09b61e6a087c5af0a8e15a42d783a701060454322810f024104562ed85af0229048626f848b237104562a3935a821f0b2c26c8dbf0b5e010471485e70b2e09dc04191850732001c2ec8279069e46e4088816e81c3010404185af0cb6432c2f3901d0886165c8c2856922aa014c08784d901c244a2087c11509be07dc69d410584de17a2020cdbf03ee35b421b915508fa01043cd8d6881bb18240e98105110901062a3808301ba010432d8fa10ef1010621b8d6d22aa16bc2a380f7218a0e640418dbf000a182c085884501ba0a2402984f300824d7c3ff810f024216d42ee8e2905f206f449d89250816248a090cdbf0a8e16bc6d2904d0241043e020825f021e048686a85dd222e1682087c10b03c6369417c85b5021e0bbc909410f8d9a3cfc325921681ef151c9c940dd886e35b48aa85470a0a4e4c955404da18a124424a84810099032e7a980890622106431680cb0f22074440f83ae8197045c21890c50bfe4592025c0dd01ee))) (q (q (ReplayFast.packedGroup 6 0x25c20e4c97b028a25e4096897d0e8e3cfc067896f24be25c43a786730baa0a9c8ce84f303c609e4068410982121e0490c4109806204b43a78673028a25e4067896d1c6616d47538f6726fe36fc0a28979025a1d3c339896d1c6616d443e81d11d4e033c4be83cf12ee16ac2a38781267a483c82e80e9050236140e484d90212044419a41c992da0a8c19a4145828a03840494145828a024a0d6c0dd124d05162d4865b12ea25ec06e8927271e05944bd8f4f03fd037635382ba819f033c4ba896d12fa04b43a78673028a00c40d689791c660f3c2da89770c4a08744be896d025a051401881ad12f21d3c33980cf12ea38cc2da8ea709d625cc1e789770c4a151c6df848326d2037483b41ad92da033c4ba80e107090516067913112e904b64be8f9912f5033e003812d121a033c276814512e504b64bd897d02ca155c92889270f0225b427584e712e625c42809369214a42b49fe914f024503c62fa8630819f13a44b840bf9f0e02d60ca91ee81270b044b9403f8aae00c4049892b23f6249481482d3125a00fc96a893512762ff41df8f1906021c8a01fc497007e40e41d083da812716c432b8f4f0aae0b9c7e685ff1f0100c6018899f01260c244cd4093816a024c4bf8031133e16a486683471cd102d605a8929012625fc00c8165134649444d040b5812625fc00c8165134600c44cf80b513423e644b58749260e1b840f180be816b024c4bf8031019e267a049c007016a024c4d089a30062267c3c5878702ca03c44949039133a150c14a812c81e302d44d1825f01e225aa096d1fb12b503c60b28031133e1e2c3c382d516f240049868ff50da21b34126828b02f2033479f8419133a04b489040b5812626844d18031133e1e1c003816503d20794494837d23f625ac2da895b05aa186468980f122de03343659314812700c404982bb13463e643a886f512d6230c1b18fef1f81024e00388b502c900c615d80311342024c4cd89a31f321d4437a87490dc21b3c92889290b5a28a445a81e312d63ec408580b512fe23841958fe1044a267205ac36522464e8c0cd8a011221024e0ca85570062268467e80b4806300c432c80930c76256a049c9a3060a00c419b88db133a024c49485ad03920d1415f81db1335024e01888db133a00640b282d30d6a266c6df81e323de42bc366403192fe00c44d1800702ca09dc4cd8093133a0f142a1875d0ebe4b1438281ee812715bc4bf800702ca00c44d1827713364824494827b0c320b4c182878712d60d5c0498f9701e24c5483581ac8127187c2d68f630a9a0a9c2e785b50ba2422c8c185871d9a3bdc049822f19ee475a13dc5ad0c3209ec8b78363133a16d4377854d0b421b849bd896a84ef4c2449482771b7d00c64bf803112520abc003816512d624a44bf8b7903d202d2018c95b065e0f040de858500610f062d691b71d3506a62149077072a06a21dec76721d50ebe30990b48523005414842b3869a0aca1cec3b503f50bfe1a682fe851b038c14642278aa2089a14ec5450d1105fe0bf829c8273153409c4395876a487a1c9c65f167906ae2d681aa872316a4285438ba27221fa183c54d0b2105be361887d049a3cca087c195209102d64cd8307253a0e2c0b782311b7e080c1c882e71f3218c4087888f0c2215146df80b51b524c8c0fb8829091d0e46184899f0e921d3c367867307222f2c5d38aa7055e4a641a985b524aa2f121c8c195200105be62d83091e96222c173816f06561604007416f88fa2f246388c0502de042c8068f070d9a04c479f84df26d213cc5a380b482df11f452a912f1116267c9b290ad0f4e02d487a861713c205bc68983c522de066c3ae82af05f629cc564438b861208c4330838b0b5619241c7cdbf1d9608240fb879087170c24118866105ce16ac9849040870b13ac4b94309908a0384105430793360c1c4cf80e116d90c1e4cd8e091b7e080c0fb82090b9e1e4404c40bfa75e02fa0e5c6dd0b6a4ed20c1c00702ca25844eb879d0f320b4c8f792b70c321cbc7cb90490d9a1b440c18435051e1b5c06683070d2619a437584e909fe128433581cb0ae219ba082c1051b7d072615f91d9040645aa091c34d0b5a01548e28259249503c68d5875d0dc23ff40c08f370ebe1b6c8b793971a260c24066825301e2072435e84fd0d36048a1bdc61d0b6e13021bac6310e921d3c361867300c73ccc0319298849716bc12540f781ee21121b9c47b0a0d0db605d8416868301445a688e9191a0d043d38bed1736042c7c986cd25162e6c36f8cd8868332345a6860505a2181c085864307320bb45f686cd1fe6139c65e84e302620d0412685a486d70d341b0c66100c10d4e2db925c86a325a44ac899125be403219ec39d1b990cd6277890c865b5044590432183c6034218fc9a5200626ca18cc1e30f190b2e2769284858313ac4b642bb800e0592131d3c3246d090e27589d483d70a840f54165a6c6098c0b28943048625444aa82bb129a4b544a782c10bfe18842478947075610aa160c2630486195c96a894f12a225547c889411a424be4a0042bb84c605944a1824312a22554165844f1289098e4a982bb129a090c18c895082cb090c4a8816512a60aec18c894c82cb438c9b1842920520592121c945063e090c4a982bb273e2532121c263128a10a41608242863f13ac4a580e10cb6) (ReplayFast.packedGroup 6 0x16b4030830703520674038838102aa08340f982750f221692106c033037a005409c807f08f6104424781250b5a044418381a9033a3584762829907fa3cd48e7419d802a00cc03f8119037a11ec208848f024a16b4088830703523584312819d2786001414c4071802a04e4019807f037a11ec2088071091e04942d68111060e0d64106801500fe08440d4420d916e28a20cec0150cca067417241a986ae091a092c47b091e06f409c8033082201c408c811100fe005442282b92816076c0de8de30b62019c514923707320e5c2cf85dd266101c67b4807101a605ca03fd077215a005423d862127da0e5c08890e31f3e04e40c186571bc2349c131829d035100ce00a847b00fe4d4c85681170222058c092862120ee12c41cb8183005e349c3218032824b0b0c856815d02c6044408b807f027200540de85ad00c2019c106866106120dfc14182871136049412b822f047a28a423280e7140e29dc7ca80b927ee264c1cf8bdc841b42b4088807f022e019c2d682c30232057400a935320ee4c6c106825905ca00bc1c588351325083600a9353215a057498d811100fe045c03381bd0b5a058c09c847b0e86169414b84b30a120832184d0ad022201fc08b80670b5a00549a9813908f60c242d28d0d09650c260de806105861984856815d002a3ffc82542c3858642b42d88163037a0a0c869801506aa018432a824783b63b320d5cb6119a1012608b811100920c04051419d8aaa06aa0c1c1bd027246042944139802a286c00a8183033a04e4044824725f648aa123c183002a067409c8089061e32140ce8e35062e0dca09cc19d20ee0edc1d881bd08f60c2424881111c4a04e41b98247062f07cc14c4309a0ee0ed40ce92fb24350c0680f8286833b0674184830f06010c260ce818306120c3e0de85ad1a0642b40039077076e0ec4088830702720dcc12c903b048e16942218f5b26d201243a14309a15a001c83b83b7023a03e49b480150296272a180c19d215a001c83b83b7023a03e49b483b51725067683b83b50602067490d9077076a001c0de8de3076e0ec423d849106e6044418790a5048d06760c1830106123214184801503b60c5c0dd819d06ae399a18bc1bd218a41dc1da80071bc60edc1b98111214a0c3e2d88259207615541c885db25f90c2683b83b5000e06f46f185b1002a052c1b982592076171417085db25fa29da180c183037a0d820c1c015037a11ec3108fa7204e190c85693ed079a060c0f981dd04fe3d6c81d4183837a41dc1d883b7000e438c00a9029204e42b401186210216190c3fe80a301f203ec52c86a50b3a1e540f1816506a20b2c0c14023804a008c05142e1805a091e2d68555048d04e62d68025010202b471a813903110afe0408188848f09640c44221800e0b9208ad237091d00ce0ee9034802b11ec00a82e105c606340198007002a181417082e3215a06342d68629037a11ec2cf85a50102095c0179077061e0e5c1d8830d00c23ae4258811d0892049c6ba808f041a3eec2d686050b3e16941268114841b14043d2411583c6112427985b5041a1afc098907f0c7e08841969085022a39b476b852d18c508861109085062e3b6a110c34109d6091a013c23d004d08362ee84648313168434285a4822b18d484287490d9e045200ac0152159049615f8d6b1625028e01791350239005631480072256005405185ad0586063418340a3837a11ec6b580a3022e049200ac47b0222005424741258b5a35ac6d38d27208e047200ac189024a18a49a58309205203e49b4848711ba12bc1fd83f90046005401483010f460b8c00392191eb20ce4106819b216e14fc321864504420f2c89d8337056e039c13a85f88443088419a832486730b8c0118393044241c2106c1250c524d2c07c830926d206240038f5900464864814848711ba12bc1fc801500520c043d1820d066f3de42fc420d8c52008c9919029024a0b8c0de8eab056e16b40308533066a4df4068875b13ca166410643358bbe429c2d143098612062400383b503c60eac04981651aba4b42184c0d1253a48aa0c4c015004600ac2438b73031108b624a848f1fba08b2180c3cd269610ec25842c18c4a4ca214ac4451ec90a2e97f8172850305940dc809284f740347c98a9884ef0f0c97283f0843b13ac56841ff800e25420e4c9dd076a0c8a0d6d00d012505168068972828711ec9f6405380a61032096d00112e5041632a81048127024c06790e3000e033c096897d02ca050c4ba814512f211748fd91b312ae13cc75592b703d2249a0a2c0cf25aa25dc4be85b712d2185432b8d2125f24fca0a1c969019e4b544bb865712fa038431c89790bfa188c4ab904d06f6249a096c00702ca00c4067865712da04b44ba83ad09de139c486897102124314493810b236104b64b6803101c225e422780cf0cae25f4273897106f220348bb896f09e6185c7bf91790b6a050c4bb4109869a0182067c0cf12de25f4084897109f60722084c14512f225f40d685b712ee0424313854d025a1d24367909908fa0b4416d900b02c907264bd812d0e8e3cfc7dc897c821325ec0848975025a1d1c79f80cf12de25f44ab808906ae3e7427d8971050207240edc00706710726705849d1d9106b60ed810912ea25ec4be860d221e07240d641db92f604b44be87471e7e033c4b7925f22ea)) (q (ReplayFast.packedGroup 6 0x3b40a6c61f0b0d03b668d81d706e203b431093b1044103962ca800b0b3619542f4843726b2039401686b902764eca082c5950b3647b4059808f0016051c8de8075020a148c6da410580ea36ca059c0910b3a1654005859b011e057c04b91ed028e02cc082815f029a148c06a8e60829b39ec73185d105ca04ec8538e72820b16542ce859b23da02cc2928e6301ab1db43c282af0f5102460478075001601fc2cd809101aa14846c540d58016165403f809101aa058440890cd06e103562cd80751b8a148c6e54091801601fc2cd815f012e024429385251e4d024673f85231d09023e047859b011e002c03b807500f216542ce80d51afa396c04880971caa47b40598e410ba22404172885f21be404c30b88c0812f167483380970caa3e8470e40d5811e1654005807700ea03540829359002e025c6bf4105820a0534833410580ee01d46bf40d5801601dc03a81051af202440b68e2f01aa05a483e849482db01dc2928e528123002c0a38655012104160478595001606440b6814701230414048416d82da179c0b941918caa051c0b6817392020b9427c90df118105b629384510fe2218403a807904c5051e03b807500f205ca047c00b00ee01d403c846d1c7e023c0a38e3b02da38f4291817390da25cc3fd88e5067e4254135416d90fa002c32a851f0121051e83384370b52071c21085a0812301dc03a807910da25cc3fd88e3067e1b94363826b1c3223943898164811f01dc03c8e3f08da002c047865520ce38ec2da807700f201fc2918e3c811f16d4236800b00ee01e42c9816d1c4e01fc2928e3c80ff01dc03a807910da23b44b987fb16020cfc30a86e50fb61b1c81c826b11c9011e03c8077065e38da022c32f1b2d002e022808f001635dc03a807b00f236746d8904311f10116047800b00ea01ec05d8d77237636c2005c07f008e023c02280bb017210fc1ad8091028e002a074c4e511bd011603f8047011e011431086230c3e0d5c9d88091028e03a2048c08f00ee01d46b9404580fe011c0478f59082e01140158091028e4d44005c00b01d301d46db8daf1ace128c45c88c709ee22ca048c08f00ee01d46b9830b1ae101fe047834d00fe06440c5817280ff011c047821108821452024c5ad027a0c1c09d802d03ea15e2023cd25011e0d34039807f08fa024409d813d01d2137420a8413008e06fc9598048808f11f403f80e909ba04242d6834d012204f405381a90926011c1378301110906a623e84dd082a16b4692834d022e02c41838259050a4f8430f8d26809316b41a681bf017a05dc08b8049060e0a5a074c5ad069a024409e813b08fa42742888289089206fc81d8177022e03a2048c1731ad2062c16f408f9a4a094c1618091061206a4047807700f20bcc71d8e4904ea09c414f937104f10bce039807700f2114c2288875115e212419f86e90ec6400c1e288930fb642941794309a0ce06c49b0424f89d62182048c2c301222394476914300e601dc03c8973067e1ba43b183c50fb610542a6824f110234ec279884d1f3a20ca127c5ad00ee01e412c824f1c724dc46b442e589ca235a129cea504a5002e0a38f590c42002c25a80450172346a161c16300e600bc2484287a77a05fc003828702c9007632b801c853b1fb414cc61920250a1e03a80790f0a1db43bf8e2d0dca1b1c70c826b05071e8407087a884c709ac960836682ff438c0bf81ad835a1f8a0bfc26325f605fa131c80102fe01d403c855311ee001c0cf8821206220fa129c8cd09ce2262110c7db042201d403c8da10b360cf2108c07b00ea370a106c4ed037b13ac3e241a989d6228a0bfc17f21c606a20d6c4ef115106a627588a882ff438c47341019ab6020a033c06709d618b4044817f029601c41a69135005e123c1d582190b5a49a44b986310e921d4439286e10dea15840f18101184a1c6c5cc410180ce155c080862d011205fc0a58071069a44d4017848f0d2e4f1c51492690c621d24392906f0a821a2c110860882ff019c06e810102fe2a845628613075a18c410c87490e8e1b8436b93fb12e505fe275806781ba24ac08085570c5a28a40a58089069a44d40178431029618b408080890aae01c41a69135005e123c1d5817f097a1a5c9e385ad1016019c2cf85a50b6a09340d6833103522f5437f8b848353052c08480890c5a06a20d6cbcd0dfe2df2017c48108fa11fc17082ff005d05fe10c8089029618b408481a91915040608080dd02fe13ac498814b011218b42d68f4f03b637b40b28e8b13a206a6065866082ff0e14080c1a9035a26944b691f50e8e1b5c3a485430c1e052c0a480dd0202001c7458af682031b8479b8ffd272e4f9c080825308e60e340bf41ad8352269406e86110c621d243a386e10dae06b454f93fb155106b6316808902960dac30886310e8e3cfc0d4814b01960c7c64541a982960374019907714360eac10c8934833b0d3413c922d0545055639d851d1f71004e0098bae828b06b40b24123828a0592041c081010602b4057913a80c34a6c2d6805102220c1c0308dd91b1d018694d85ad00a204441839309091a1ff4030923705c2137c0b1812280c340ec2d682590b4a110c030853305c243e49178173011e02f414b91d480e301c400a8888824b0e5c91b4071802a076a019c47b092201fc23d81bd0066104400a8111024a) (ReplayFast.packedGroup 6 0x8c468f830510fa41642da85d50ba60aac158809723723a0422f86310e921b3c17582ef05ae0244136841f02b600dc04586870d6e085c758822f1d3d02460f1808f0d8a1cdc031905910fa16d404b85d50556024204bc5ab074d0246118820903ee151c68f81e3011e1d7c18291b91d02117c31887490e9e1b3c38e900105d617dc16b82550d7a1adc39f85771e824174619408f9f0e1d2c07882ea800300040d24087800219a203fc001013d01ee000866680f3000494b40778002458a02bc00100ad01d600086a280e708a42e34061938613ac4d3404f96862b843538cc2809b0b1c3b5401b800e006a022c6191b4500764d8801d13b616ac022401d803a27a2023c10b009900764d8800702ca01142d68939003a263c121819f12ca4bac04986df0d9a47c2022c01d131e13bc275891f23ce275200ed2eb13d2033c000800702ca1eac16a801d12720c0c0a4804513ca011c0b88b791fea400498686d105520ab4366824d02f23cfc20c89e11362185489084eb070e193a023c7b10495011649c800702ca0abc5bc81e31b7e05c200ec303000e1ec44d884eb13aa11f4917816506f20adc00e824d04ae0a043be854b017900762d6834d08fa09943ad82b3026207cc3c884e2801f0bdc1da823d0aca158c0e1800b009e04747bd80fb001e00742328045008e0f0c2be8f670b3d011e1da820a808b0ed4020c465006b09dc018401d8ac6080c0208342801f08f43128203001e004e0209340801f0ed41058465078603d452c400b85ee0c6c11e85570386004c027876b1ef6369c07e85630aca003c9b790f503b64f040058f710a5e0da4117815906963bec279905124fa00c417c85b5059a42140e4400f809e0bdc08e831b01fa158c07d8565047a03840e180130ed6369c00e8035001e076c61c803f9df60bf4018400f801e18aa00ec04f05ee03f408e80f905ba4da40ed93c10a5e016409f400b83b64f041624001807e011c000800b0e920114318860f0fb6153430885f51f3201cc4638dbf03c607f400e8729104900fe023800100161d247cc88fb0d4e00fa023c00100161d247cc88050002002c3a480450c6218447cc8015118d011602288410002002c3a486130c61011600587491f320002005c00b0dc201dc03c80071c05002e3708e2d00020b9c02287ef008e22d4984800a808f1b847168849008a1fbc00082e70e0e01cc03d807503c636fc068800b005e0d3424783ab0432108c3ed84eb019625cc42f844f108e0ec40308490808b0b9c37086c300ea01e470c801d032a002a00ec07500f209b200dc0150035002e42c8816800305fc00580450001002e005801d0ed9002e005800109da1e72005c00b00ea0aec03c804704d64b543ed86c11e7e0f143da4047808e0a0c03a80792061011e3bd91fb0f510006000807f0002011c04780870fbd023e000807502fe1f0c00e87b700f209ac3608ff31c5a1efa043c01d00021edc005807500f2038481c87d70fb638640f485431c021b12023c001010d007600e8001008e237c27487e6808f011c274801d09de2252023c001011e1f4c0488715008d02460058657003a00043e7807700f6134c0c187ca808f1b9c023408f803a000427684e50f9d007600e808f09de22ba047c01d00021f9a043c20d0fa500fe0038824803b0074276803e80ff001c3dd403f800206f400ec001003a01fc3df401d8002007473c807700f20cfc3748763078a1f6c96a800a803b0aec3d493090b5a002c0008073007e238c00e812e807f1e742d6825f001601cc00e803e80ff13bc4244047800201dc03c833f0f7d01162778860801706b4000c7af02fe0a1c043807f00160114023835700ee01ec03a8079000220144208ffd1c8e36c437281670d8e09ac3f489008003002c022804706ae01dc03d807500f20cfc37286e91c8e36c4363876302c6057c6fb8e6f00023e74327808f0c2a09ac3ed90391075000603b8079067e1ba43b184f3000220cc2729003105e4224416400180ee01e419f86e30db6052430c82d9013a000429080ea808f01dc421887110da209c7fe86e90ec613947ce900310d213cc8448866808b001c04387b5008a13cc03b8079008e202414c8806808f002c02284f30f6a021c04780470efe01dc03c901321d2185430c81e303d21f6c2ca91a71071023e03b8079053a1fba043c087049e21b2043c00b23f6021c3bf4047808a343403b8079008e0d5c71c4045808a01e4048808f065e3aba047c07906ae3ad2022c04500ff25cc2758848808b01143ed8091001601fc20c814680ff01dc03c833f0dc21bbc03f408780ee01e419f86e10dde03541b1407f8a4213ac1b28860808b023c048807f00ea01e40438d9900ea01e40228356810f058c856407f8ade0244047800b00ea01e49d8809700fe02cc46384f511be136c0438d9b0932367a043c4f511be01e40af80e5010e148472f40e580f239742928eb2816701dc03c84f90c2a2c0442740978122025c03c8eb6812f0244047856f2762025c0b1800b2086063c83e8d1b0925025e03a80791b3615cc6c990111b31024604791bd0016166c2ca809723da051c048815f24dd024604880b3011d025e048800b011e025c059c075237a36da048c59d0016166c0eb808f012202cc08280e501da002c0a3813b05ca05343ed85b701d103b62ce859b03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc065860d18fe25cc65d88cb00022ff49028165063200c2031c0730e8e3cfc275900318e5013e01b8173069a047c94d8c1c806f0074003803700c6013c00380631686047c610801d013201cc3a48be70d9e043e16a817105d5026608f806318422e442d68037198600744e68613000e2d0c46a8be70002059c6634063823e00740b9810f139a3e643a487470dc21b5c0a386a700c62aec04c8b6311c21f2494387270066413c5d5409982e6047c00e810f028e1a9c0318abb10d6273425c8bad1f62042c17f8b7080c7007408781470d4e273404c81e500c61fd4555811b9f321d4437a87471e7e1d2437093a31f82230c7dc83630dba060414980cd086a1aea031c01d139a051c7cc874f0ce61d2437086cf00c605cc1a685ad00fa049c170814911c22f3c5f2854d044a189c01982ff20ba4b1c01882b50235052600e89cd1f321d2437086cf028e05cc1a681270ea21d1c79f807716b5051e00e89cd1f321d4437a87490dc2018c003811f02e62c440a3834d0b5a052457c871b160d05264e68007003a23840e58b40828f047c0038b11003a3e643a886f524d62a42087c9cd006e001c59f811f183e00745f180bf828e3f02031c1e300c6026600e803719fa22d45c780730e921b3c8008be280c7078c4e68007006e2cfc00e811f162218347cc910f0e9e19cc1d58b27102605cc20d8f39091e00bc5484037800e047c00e930900c630845888abb1b7e078c01b8cfd16c5018e6df801d0132018c5c880730e921b3c0038b4303c640045f340639b7e078c00e809900c627343068375003a4c249838aaa80c74c240038af9152201cc3a4874f0d8619cc0ca80628133273400e81732612001c0a4809911aa2d0c57080bf021e1bc43af82ad06ca46ac7ce817d086a01e435681950e5e401c29281a0813300743099309000e02640878a9124d645bc6df86ef0b6a078c0b74099803a4c2400382af152236fc0f18cfc8097151c2d581890096445c1b6809882c706240f5825b222d047e0bc817f030632e40b9817f02f20d1c94d8cc3023e067c5c7411f82e606cc0bc817f17c6001c59f801d139a18341a382fb0db21d243ae88e1250e0ebc3198f9d23563304109811f02c613cc2da8f611941060e0bc817f1901059e7cc87490dc21b740b38f3682ff00740b9834701120cac0bf865f239626fc1af82ce82ff007406e817f25762b6a0bfc17f003a02240bc801a82ff007400389cd1026214406e93070fee078c42b41798b5646d40b98d1f24624a3204ec6cd0d9e3cfc377809c82e7245c27789a682e31d4437a87490dc20d941b18fef067505b66df89c482cf16d416441638c2e12743274161800e2d4a0acc007060a052c06881e319fa48420a6c5070061051e30686dd1f624c1c33885bb007609840f8413f999e037457240578942015a090c3c502421d8a096c2251d42069c827412784ba230a03bc3c500ed041611e856881ff2abc5f982af176103f67908f2b09a2396207acda726c903c603987490d9e0c8480040eda002401c5af40eb8112486a074c3470bc20e241b7882a81cb001c5a440d580be26ec059c3331dfd02be05785af0caa432411c8640815f02bc21486550c7217f42d785f12072461428990c90c8208f487191fb01c2119c97483d8815f10a401840ab815602bc28b409f825a059203bd1ab1f3a10d416986f50daa19d41b1836523de3df4066817d00ed02767ce886506c9025e77e85251ced024643d91ee811f089407f8768811701cc3a486cf0576022c6df81e31c1a15149b29376811701cc3a486cf1b7e078c15d82ef021642f2039c0070122022c7cc86310c222cec0398ad9011e32c43078cb30a9a232445a81e3258e12e4068805520b902460458f99064618d2047c6310c1e3e64308808b1966232410d81fa80e7022c0398f990c62184465a86a7196200dc6df408b8c62183c7cc801520ee022c47f8af1000e2d54353839519b9022e83b83ab215a042c00a86310bea17cc7cc808f01162bb42ad872b0daa001c00a82ed152d022e0458f99011e02444e6800725da1a9c5bb4091a1022e2c91a408f9f320e944e68f9909ce26ca045c0151f32022c49d80dd13b9022e0458f99074a490a045c6310c1e3e644f140738116067c039408b8c62183c3088f9901163d4c659408b811e02440458073000e038400a90770196099c068409180e603847cc89dc811f01cc0708f99075227345bb808b00e6117494992dd0cb6032c347408b80e60384318860f1f323374318860f1f32001c94186a7002a2bc2039c63500e63e6461140738c62183c7cc89e300e63e6418e83a5108a29fa039c0150c6a18c43078f99011612f4047807315e2037466e408f93360374565408b99a60374574407388f6446c1e887a3044e01cc1488127011602bc71a8514811711ec22c90551bce4b0a029c1d300a611bc249403783c6023c362873700c6347c2e7825f01220934134826d05560ac404e80372372025c04c40378462078c047875f1d02117c31887490d9e0bac17785f705ae056c01b808a813b08c40fb8d1f03c6023c39b85d30b6a4954753809d2372221491f409d811e1cdc740845f0c621d2436790011766496c5dc408b84623a0422f86310e9e1c740fb83050ba2107c04586870d6e085c2bb82a124aa3d04619409183c6023c362873700c6) (ReplayFast.packedGroup 6 0x304c00d808881e3046c5eb80f103fd046e03b80dd21a616c406881e3182e2ea451c9307161e0d2485c84ed1819037608d80dd17b5046e06e811b025a03c6078814a825b32740658e8b1931046e06e80071665037606e82bb1f320b540b8930681bb3e643a4807717ae03746818d0b0692034458281e319f503764b98bd709da28ac0658bd525b225cc03b84ed1456212c017848e811f2f5c4708bd50a9a189c3048077069a16b404180730e8e3cfc316848b0c921224330808f1eaa037426a811b0b6a40ec40e8d3b04ae2b3208dc07724ba0a9c589827881bb422c94784e0811f153486b86270c1204ec68d908b0eae023a061c0770b5a01cc3a886f50e8e3cfc3a486e10e4a3ee41b283630dba030c279819b054e16d42ae903b03c6067406840d7869a0424477827904de095c2828d8080ef001c0b280d700ee02240398749033e16a4003865d0d9e3d340688be9028d035e06e8077023602240cf80d6823b1374000411b857601dc044800701ba01cc3a4819f023a046c096897308a204f2096c32b0dc21b3c182900d021604fc0968ae4827f139407d411d81ba23847458ab6823701dc04480730e9e19cc2e985b501ba067c2ab811b043a04fa08dc077276a022203bc0770d4e0472087d3a31f7204c427984cb01f335a4000407780ee2ae403b8007151a2a9407c80730e921b3c80680eb821603aa07dd0c5000103e603b855715362ae427380fb000101de08e893b021e03e408d807700e61d2436786e10e8e3cfc0668ab311c2072c55840cd9186049c7dc819b0c8a4dca03bc149021e047445a81e50c624e1c33887490e8e1d4406686cf0dc23cfc13d82e902a61f2436e817d086a0a3c03b8a990fd6501a03bc07702262aca0a9c1490c621d1c36b87490dc2047455b81ed154505263068613154503e603380730e8e3cfc3a486cf000e4b240a3815501f205920a3c97309d604f207cc7f901f2027a087c10f023504f655493e31609043e0a380dd26ba051c09e814900e6054c08782ba828f056401885a9233e052403981530e4a05949f18147021e2aa45fe80cb1561043e36785cf021d05660a480730ea21bd40a390b703360d920a4c5570291054e2ab874900e6052600c806700b3196c2d4864908ba0eec85b91df22f605ac8628491215a016430182330b3d051e15d86a7154a032c7458abe827b037455e411d823a046a08fc0730ea21bd436e926b0b6a4ed454a411d995a059208dc0070446052a04cc3ab0131044e08d800102261b8c3af93791ff9044e30981128237184c08986e30ebe3ff40a98fb882271d2c31840fb860a00640ac862d08fa076c6f68491021646a40b240f983ca046a07ac10b1e0e403409886cd0cee137a075d0c501d3139c00040d597ba100c018409d8e6648da032cfe703dd018e7838972806f0d5c06a401388fa4ec485084450511002e00c8065001608ec11e91131a22073c0fb8007013a03d40098203014e35b42d58547069e04a407d80370c91002e04e8065000e0064316854700c603d4101820901d60474193800b01f203a483b936901f503ae00c8065000e027407a82030b5608242a38d1f01d6431407dc5ab0a8e058a075cd9111a607440c440e98b5600c445b80e923a1018e04e806300ca02740f18007210503a67b5857d087e3a9a025c3b31a3e20a40888113027a012a04ec0191a3e02741d983b90ffa381c00c409d8032347c8f580648133139c86c800080cb36fc00c401380324c2400c80131b7d018e01884bd0d524e9200cc01906ae18b4123406182b2287200cc01901123f5200cc089003247240308747242a02245f586df22a101867d28b9e8033018403180890062197c94f89b908fa0064032834716ea48bc0d980e91f7e0bd40988099021608d40bb4099a3a63c1c36a902317ed019623e80d104ce0ca2031d2fb01d64bec044921505724bec04481ab00624bec04480631706322434e85ad0b6e32440b38bea80c73e643a78673079e13ac5cb8ccf0b5a059c4b940618032059201bc5470b5615246df8d1f237200dc31280fb215900de2d5847d1b7e00dc918879b08c100de6df85ab0a8e0c442a483a32462347c8dc847d040a220476680650cbe4472000c001006e2612000d0e3000100de01b82ba809f0b4c3684037939a00dc027892f03d2000403089c904e64a744af4061809e24bc0f489a70f26000481c91fb138e257c2a182d323e23e5c82492b70e5e1b4427586cd051e16f4066817d00fe12849014037809e24bc0008037138a05b44af80af03c609cc4e4404f82e600049de8060806f4a74000c9cd006e00740b98001009e097c0da80631f31013e000801d006e05cc0278d0b013232e451e803319410266984804f800200dc0b981b515b9000601b801d023e013c2d4860d02e6019c685919f01322aec3fa8aab152200042c78ade813302640b98037003a047c02785a900ce467c04e8af905b22c4468585cf0b1e2d048fa817124090276353801c8133007408f804f006e05cc03385a9233e196c5ad8bad160e02748f8404f809e24bc00e80dd013200740318072813300dc07b817280c71d2436780370b9e047c60f800717c6043c59f404f803a01cc3a38f3f006e05cc1a693090066013c650929b200632e2027c03702e60d3494d804f02e600cc00e80730e921c94031801d006e)) (q (ReplayFast.packedGroup 6 0x282061c08d01420384755812e817f3bec24f8e16817710043d9803080c7018c0b240b7889a00c2005c00b13b50076005801c8163002c4f040ad801612aa050c00b13950236005922a8117002c25f408980161312041c00b098502060058ad280fb002c5984077801631ea039c00b1829019e0058c9a80c3002c531405980162a2202ac00b13ed01360058c9e8097002c5ec4049801628d2017c00b1515009e0058a0e802729a4005c027002600bc005939f00c100be01380d103c601cc3a486cf000e00ba023c4df000100e67278efd09a23bc2019c47d0001009e02a800b00e6009c019847b0c520a9401c806720ee063461d93c710162eec03e4039804e01541cd800a804f001c0268027261236fc0fb804b1ad9009e040804d253601f402c8081004e00e400040278102013494d85ad0106006c9178379056e015400584b90212011c60193fd246a10c43fe932524663d5c29984e30092441c2b5802701cd01660098081009a4a6c02a800b00e61d24367816117ee01649a6900c809b020402a803100260d341c789b900fa013464a816117ee139c038876e809b01540058f530062004c4dc834d0c8a191c03987470e1a1d3c381808b009a01dc1df84a5000211f471a922f06f2436415e83ab0112112c1fb407780aa002c0238007002630ac03b8b50809b011c00380131672013456b408b80aa002c7a98031002626e4322864700e61d1c386874f0e06216c5ef8bf1094a000423e922f06f20af4044844b1fce3cba044c055001601cc3a38f3f0bda16d42e288d90ca101f6009804700aa002c039874f0ce600c402c8089011601f45d88aaf268e2fca045c00b00e61d3c3398031008e001c009895115264d1c58a407d80aa002c03b807c8113015400580730e8e3cfc3a486e10d9e011c0038013181e2cac0668bd28073015400580730e8e3cfc3a486e10d9e011c00380130072139c60780cd1655020602a800b00e60204323834d00ce36fc68f854701ee022c8da81f702521dac05b80bb091e145c15189928103020402a800b00ce01ca040c047226a18b412585ab2065019e3a38f3f0e921b8400992150112043c5f54059801601cc3a786730062011c0098ce1192a2bb49a38c2e80ab019c02c8eab00aa0d342d6801b091e124404183b102224714589808080cf01641a6856d0272004c0338beb21da16b404687ad0c661d243a886cf0dc21bd404480ed03c61c6c8a8408d80b2011c1a6913500aa12e48e24067808e004c58e4059a73e0164033939f00b20224050939f0026016410f92408113004c072405980b2004c003939f00fa0224585895102c2004c0038a93055e0d4c08f811315f902269cf8047002601f4044800108fa38d40ef90d9218a141c1d8810b0aaa02348e986cd0d9e3cfc7f986ef06c603fc08789dc811b004c03983a30e921d3c3678673201a2fc45578bf7011a2fca044d39f002601f42738bd3192602fc64a407d808e004c6078bb101d6004c0038047162a403427386cd0daa00043a88073185e1b7c5b3404780fa022405680b1068e030c03987490d9e001c0238122818702240568013000e030c03987490d9e13ac5f58b2b201a042c09f40c384620222058c0ad0112004c118921a815b067c044c00b1ac2022490c865f00fa02b40d98347020d02b6003801301a22e4c9d4861b1a810226005939f0112004c4e740a180264852047c0f5218902260098b1e80fb004c98492fb25a100ae016802b016101de03987490d9e1d1c79f86e10199019e0098bea809b004c60c8d8d17bd00e600984e717a500be31680cf2002059200cc1030061004e009801908fa03a200dc47d08fe180c2d682bf005d006603e804d00ee006c068834d0aae00640338c590b5a00e4040c2e104b20de491782b704fd01f600381650036034403b84b9009a053403987490e4a004c83785f70be6139c7f58071821603ea026c0131c6a03a200dc78f00ee07cc1008071003600e62ab91c50031006e0f18038802701dc00985ad020202242ab801a8027004c06881e3029601cc3a487250aba150445a80770b5a01f4303847f08fa06241708bf50102013203ec01301a201c60f1814b007301cc3a487251fce1582009c5570c5a01dc03880130b9e0d3401c80190b5a020c5c6802f0c623164247874f238a0eac339903b04b2443c2da81e304a2175201cc077021216b403e82db05a2181c039874f0ce6004c2e7862d0106198401c8379245e26040478bdb160a183447088b51fd62f540f1810b056e035a047c0730e921b3c061808e807301dc31680130b9e16b4041807d05b60b8c302860700e61d1c79f87490d9e0d342ab807100020bfc3d380a11812305c5878ba924be238480685b51822042c2cf8313092634f401c40a180ee01f400086070c5a0b6c03987471e7e1d2437086cf069a01c4047809318d2049c592408f81422cca03ec0730e8e3cfc316807700e2004c2e7807d11c216b4041802f011e131c17f80ad18d231da056d0f716e5023e03e80130b9e000404780c3130101f6039874900ee0d340038b33116a078c03e86cf019502869c48bda80fb0284056807d24ce09f2065cbdb005e4e22009c0dd00ee03c41a68033023616c406582b910c6305c6048c111f321d2439290b9181a19f42da903b183a004c0d181c4823701dc06e8557114a) (ReplayFast.packedGroup 6 0xda012c4910bfe03ac08f8107080d007e00f92be8043000405640138762001400d83df015a03fa000c3b1000a006c00083df0a2641cc08d80fe80030ec40028f45091a042c1db801b00720ffc028806901b602740038021000200bc0b581110026046c01b809b00d9004e002801b033613cc0c58241004a004c07881010892075430081e1049a01bc05981b915fe01f49128b5480df02cc9a44001800a03e4000818b08824c3c47880cd01e204043c886010535006608e801880d308dc00c406781ca006202ac23f0031014611e8018807300a41d8939f007217bc0718109004203e201cc029076200e40398406807300a41d8939f0bde038c084805100420384068803880a303ac080811e80530144002800700aa3da400d8067006a0a34107802880cf001400d80f9021200d202ac15d238500be00280cb011e046a014c0fd0102012c014402d81ba415a00fc4f7003d006e06e80e901ce032c017802d00361242016c00701ba03a407380cb022600bc322864302d2045c088802d01462c4c6bd402d81ba03a407380cb022e00bc7498007022602740168055238a4f1202ac05501ba02749f780ba80ab037407480e701da047a017c01900aa037407480e7019600bc08c8066805f037407480e701961914017406781ce001407f930f009a066c08584e502ca048c4b980630d9a461c2658f3f00a5013607d809501f100c62728c8e805f125424892a102be0482014cf0f1e3a1344728402781ce14ea012cff100dd006604e80d11d99005e00c8017004e00c469740199a623b9c0258ef2802f34cc0268ee8801f003c0168e0700cd003e00c812b01a602940148129002e48c4007855e802f005c00381c2802f006406980df0252005c0128029107a02a40958103014a001401683d709224f640a08069005e028407b8643020900be10380b7005e2982034c08500d200c40a841298d2e02a400c80df000a00b41eb80ba803304a401680191c0e1a5a094c005015200b41eb8128811b02340968d4500623542096c027009a3c5a095c0e301b602a4016800507ae00d4094c0dd2521022e06a848f088a181c04593be815f1114044c005200901f6044807c80a702240294037811200da00ec0af0039049e14a801c8147022405140238112008a090c01d011204aa08fc089254d04760ba801c80db022403640218112008208dd40f003904561be801c822702246f0410f8112493a084c08920d9041e04493b682074d5c00e41019f02007207fc089262103de6fe801c81eb40f400e40f19f060072076d039003903ae7d3801c81d318e400e40e78cae0072072c63700390386311801c81bb187c00e40d78caa0072068c08906ad033e044835c819b02240db40cb811206ea064c089130103160448988818702245da40b1803a409c06240ad8fe6007204ac0890129019e019811501f50166033868100b1028600e929d01123b1a04ed29d0039026e3f4801c813300149728ff6811f0224710818b00250156197801c8093012498c89d6809313ec047402b813200ac69780491dd100ae01580551a6502667718d2d00963b8204ac15d0375023e27b89b6811b3c4c791804b1a9901be0cb8012801b185c32784f309f603e2005c61904be40343668f3f0dae3fcc1e293fa800b007485680050c42002c0068143024a41da029cc291f3a2d92006d1fd0272001c002862121c6002c23d9027028640a403786430c8a0f241e6805320ee10c401183fb001a04441b981dd03b209147ad9018802b05947838092801b002c0039077075611ec002813900de40a4006816514f2486c8fb8a16800b00142148621001611ec0c940058c42438c00581c1207a151416086430c8a195c856914d0ace15a40fc80230009002e94e847b09220054088800a802b005423d8d1f07050056003929d001642b408b8111002a41dc1d8878f16950056314830d002a42b400581170c5211ec83b822b04ce12c404e83151c35022e25380d48113438c00e40819aae2664684407d800e2c5a03bc18b085901ce21b879680d700cc08e406787c201aa030c3e1011501661f0808880630fa4018405587ce00c2026c3eb0061012e1f6803080930fcc018402f88a600c2015c3e50061009e1fa80308027131c28c400f898e3e52000c4e30001002e00984ef000e01f4017800b00ee185c050847d001d004e0038027014211f4017800b0026185c007c08f0091002e007800b011a02845c5812e801f023483b847b1f7a0ecc2c180a0801702340508e3508fa002c0c68501005609249ff865b00b23ef4256400b8142436404680a10016038402680b1005e16dc23e8fbd0b12015401880ad009602041bc8061013636fc78f8dc11eb64fd40ad87d1001e37fa02ac08d0016038402680a108fa3ef401880b1005e16dc30a80cc8017012c058800b0092019c2778055000e009c0f480990ece0252033c0070096020402480b1001601f40f483bc80b3013400580a108fa00bc058808d0922123c1d580c90faa13cc22582f11ad1013602c84ef00cd012e05880a11c6a11f4061802f00960e74247800b0756013427781ef00b1013605881ef00cd00be01784ef0099012e0188049018602340658007237e01ca024c04b09de0122039c0b1019e13bc033807d024201ca067c0b10c2a018402c85b7019b113c9f940cb825e))) (q (q (ReplayFast.packedGroup 5 0x4607b8490801f040c07c80fb0262042c011400b800a090427982e713ae185c327875d0d9e01c40914009800a039c04e8007001205944b9801f01f6042c09180250d9a04c479f80f909e6014c005800d13ad002e5c4866d195d002604e80d1002200240078013000a001c32280e701ae00b407d810b24de42740b28093002a04c4165801909d63d444d9800b12b900b6068824124dd007e06880e70482139c00f8efc804b039c031401989d626ba008c009001e004c002809d23f2039c06b81b106ee0dc41fc80cf00be3bf473b805b1df5003e073848f092a00cc007811708d1003e0038011091e039c24a800f000a00cc120810b0c0e02748fc806701a2006405c92af003606640988023a4de018a00cc09d000e288c0048011081201a4247847f01ce191424a802300a208b4126810b01a200cc0028241020e49bc0b281b912e5004624a8645091e11fc00380e70046288c00780d703620dc408f8439017a0364145400f800a039c24780330482180c04e91f90012019c06b8405017601a41b8858b002200da004c0e701ae002423280248013002401e806901ae026400c8c3d008604949c8800f103100960048069000a02748fc80e700ce035c05d8b57014e02a484e80c1005a00da004c025003200bc00480d501ce035c002814f0082023401c8049247203ea020c009000a0274073911d002d002600280e700ce035c7b3814f00720024045403981ce001403580491e5100be07380d708c9009600280e701ae010200cc643000a4e7c8d385490031007615d801d004a11c493083ab23161cac36a8e14804b150c169861519da33cc36683ab0399007601280c5004a16dc00e85b510fa093405a86cd1fe63cdc0614025805e02d416986cd1f0e1b5c7be86150b7e16f4012805d0ae2085401c93430de21d7c1b283631f3a0ab40be82d30a42011c7c986cd0cd61284264807e808f055c043403985a61b6433a86db0d9e19fc3b186f123de3e4c0778f9d06ca0d8c0f3817d055a01e403d870b08ea11dc29084fe805f009416985b70b6a00e47be86db005e1bc45f9836301ae06ba01cc5bd0b7e18542b880470dc61b6c01c9342808f18542df85bd004a15c402780931e6e011c1309170808f13cc1698ffd10f604c4377867f099e11c4023404f85a60bac027872f256e4124366817d055a19ac07984a100e900e616986e30dd21b847c387210ec61bbc7c980ef1f3a0d9402b8362805f1b6436d86cf0dc21bc404840258b6e16d4012801d022a24ca012c9d9261224da009c001092217fc075801b00260084036800501f603fc24885ff01d6047c012818700ee006c04e901500d2) (ReplayFast.packedGroup 4 0x3bea000c0d1001600040068003003640ac04c801501c614c400780fb092a12441078013002e2d5c00840179dde3be42688e4a8027061497f401181061c3c34c801100963bac708889f1be9004669a8cff113e33ba007c01b013200a400b400d800203440068003004e02b40078fc7007d00360818003800a002c4db4001800a002c0688009273e03d44dd80010006040c4b98ca7171232bc63a801d008a04c4273803301f2019484e800d18ad000e00480130031000600580d10012001407485ff0922123c8c6800107fe3bec70b8d371cee0184063817b0e1e016434c80028017034400480050016007c010918d0021008600480e90bfe123c1fc8020803f0344004800501d217fc06e84910132007a010c0bf1dd9007e776918d017d006607b848e802f3f1c015400f801200149eb8dbd024d002e005800f002b006c0048537015e02b405d80210051003e00580d100360014815800f0026026402f8017213a2d5a007c01b000a123c01980ff0482022402f400d80660024076848f015e16a40068b57002d003607685f100aa02c2005c2bb020625cc06882e72616002c0078015003204cc09a8137006213ec0068ef91cea3bd43ae86cf013e048c01d810d208900667258e4d274613ec24d849d0dc63e245ce40158206002409880230216)) (q (ReplayFast.packedGroup 2 0x840858033086202ac00480f5000e051414080e901621b34367824d0c0217f402880691e7e1bbc0f0900306ca4714087400d800a49b4000400380020344001400b8002146c004800501d217fc06e849101324634005803500aa01a49c880a70152427488585cd006d002e000851b01a200147c78003812e) (ReplayFast.packedGroup 1 0x9d000a000428d800301fe4c3c28d84e50099000e000800309d60322001c0010016000c00280d10a36090407d918d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27017 : (runProg 6 (evenMask 217) (s27017,get4 s27017 0) p27017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4247,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z4940,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5589,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z7167 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4492,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,Z5042,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5726 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3359,(R Z7483 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R Z4727 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u122 122),(R Z5326 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2428,Z6757,Z2428,Z2428⟩,⟨Z3649,Z7798,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R Z5457 u102 102),Z1651,Z1651⟩,⟨Z2658,Z6934,Z2658,Z2658⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z4963,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1942 46),Z5629,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3047 121),(R Z7289 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4535 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z5790,Z2202,Z2202⟩,⟨Z3443,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,Z5361,Z1391,Z1391⟩,⟨(R u46 Z2458 46),(R (R Z6827 u52 52) u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3763,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4847 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6980 u52 52) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4367 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z4986,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2018 71),(R Z5660 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7350,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4611,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),Z5245,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5823,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3527,(R Z7723 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z647,(R (R Z4786 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),Z5392,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,Z3837⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1787,(R Z5525 u93 93),Z1787,Z1787⟩,⟨(R u117 Z2852 117),(R (R Z7020 u52 52) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5009 u102 102),Z1077,Z1077⟩,⟨Z2075,Z5691,Z2075,Z2075⟩,⟨(R Z3315 u127 127),Z7439,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4648 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5289,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5861 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3591,(R Z7769 u31 31),Z3591,Z3591⟩⟩,⟨⟨Z681,(R (R Z4806 u12 12) u76 76),Z681,Z681⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3884⟩,⟨⟨Z859,(R (R Z4896 u12 12) u76 76),Z859,Z859⟩,⟨Z1818,(R Z5559 u93 93),Z1818,Z1818⟩,⟨Z2914,(R Z7064 u108 108),Z2914,Z2914⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4259 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z4946,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5599 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7244 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z268,Z4506,Z268,Z268⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z5732 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7503 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z436,(R (R Z4735 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5333 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2434,(R (R Z6777 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3691,(R (R Z7810 u52 52) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4832 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,Z5474,Z1655,Z1655⟩,⟨(R Z2662 u116 116),(R Z6942 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z4967 u93 93),Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z5637 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),Z7296,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4547 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,(R (R Z5224 u93 93) u102 102),Z1184,Z1184⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨Z3470,(R Z7634 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4772 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5366 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2467 46),(R Z6845 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3780,(R (R Z7846 u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z787,(R (R (R Z4852 u12 12) u76 76) u102 102),Z787,Z787⟩,⟨Z1706,(R (R Z5510 u93 93) u102 102),Z1706,Z1706⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R (R Z4039 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4379 u93 93) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4991 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2023 71),Z5673,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7365 u31 31),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4620 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5256,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2296 46),Z5830,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z652,(R (R Z4791 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 Z1544 126),Z5397,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),(R (R Z6872 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R (R Z4880 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R Z5530 u93 93),Z1793,Z1793⟩,⟨(R u117 Z2863 117),(R (R (R Z7032 u52 52) u108 108) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4086⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4439,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5027,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2079 u102 102),(R Z5697 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3320,(R (R Z7449 u28 28) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z387,Z4668,Z387,Z387⟩,⟨Z1296,(R Z5297 u127 127),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6729 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3596,(R (R Z7778 u31 31) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z689,(R (R (R Z4813 u12 12) u76 76) u93 93),Z689,Z689⟩,⟨Z1633,Z5438,Z1633,Z1633⟩,⟨(R (R Z2608 u116 116) u122 122),Z6910,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z882,(R (R (R Z4903 u12 12) u76 76) u127 127),Z882,Z882⟩,⟨Z1823,(R (R Z5565 u93 93) u127 127),Z1823,Z1823⟩,⟨(R Z2926 u116 116),Z7075,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4278,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z4951 u127 127),Z915,Z915⟩,⟨(R u117 Z1909 117),(R Z5603 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3021 57),(R Z7258 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R Z4518 u102 102),Z290,Z290⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5738 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3388,(R Z7518 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4739 u12 12) u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1374,Z5344,Z1374,Z1374⟩,⟨Z2449,Z6799,Z2449,Z2449⟩,⟨Z3727,(R Z7823 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5485,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2746 117),(R (R Z6957 u52 52) u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4341,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z4973 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7303 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4590,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1198,(R Z5230 u93 93),Z1198,Z1198⟩,⟨(R Z2239 u108 108),(R Z5806 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3495,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z599,(R (R Z4777 u12 12) u76 76),Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z5371 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2489,(R Z6851 u31 31),Z2489,Z2489⟩,Z3789⟩,⟨⟨Z799,(R (R (R Z4857 u12 12) u76 76) u102 102),Z799,Z799⟩,⟨(R u106 Z1740 106),(R Z5515 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),(R Z7003 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z4996,Z1028,Z1028⟩,⟨Z2044,Z5678,Z2044,Z2044⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z7381 u52 52) u116 116),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4628,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5263 u102 102),Z1235,Z1235⟩,⟨Z2310,Z5840,Z2310,Z2310⟩,⟨Z3566,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z657,(R (R Z4796 u12 12) u76 76),Z657,Z657⟩,⟨Z1584,Z5403,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z6878 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R (R Z4884 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R (R Z5535 u93 93) u102 102),Z1799,Z1799⟩,⟨Z2888,Z7046,Z2888,Z2888⟩,Z4092⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4467 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z5033,Z1105,Z1105⟩,⟨Z2083,(R Z5707 u127 127),Z2083,Z2083⟩,⟨Z3333,(R Z7456 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5306 u127 127),Z1317,Z1317⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6741,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3616,(R (R (R Z7785 u31 31) u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1639,Z5446,Z1639,Z1639⟩,⟨Z2626,(R Z6922 u28 28),Z2626,Z2626⟩,(R (R Z3985 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),Z4928,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5572 u93 93),Z1831,Z1831⟩,⟨(R Z2930 u116 116),(R Z7134 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z4958,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1933 46),Z5619,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3031 57),Z7275,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4527 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5208 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R (R Z5746 u102 102) u127 127),Z2194,Z2194⟩,⟨Z3422,(R (R (R Z7537 u31 31) u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4744 u12 12) u76 76),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1385,Z5354,Z1385,Z1385⟩,⟨(R Z2453 u127 127),Z6807,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3752,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z754,(R (R Z4842 u12 12) u76 76),Z754,Z754⟩,⟨(R u65 Z1692 65),Z5489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2758 117),(R Z6973 u31 31),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4347,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z4980 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),(R Z5655 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7334 u31 31),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4595,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5236 u102 102),Z1210,Z1210⟩,⟨Z2248,Z5817,Z2248,Z2248⟩,⟨Z3505,(R Z7694 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z621,(R (R Z4782 u12 12) u76 76),Z621,Z621⟩,⟨(R Z1443 u76 76),Z5384,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6856,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3829⟩,⟨⟨(R Z806 u76 76),(R (R Z4870 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 Z1758 106),(R (R Z5520 u93 93) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2833,(R (R (R Z7007 u31 31) u52 52) u116 116),Z2833,Z2833⟩,Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5004 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2062,Z5684,Z2062,Z2062⟩,⟨(R u126 Z3303 126),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4642,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5284 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z5852 u127 127),Z2336,Z2336⟩,⟨Z3574,(R (R Z7763 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4800 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5420 u93 93) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2570,(R (R Z6883 u52 52) u116 116),Z2570,Z2570⟩,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z4891 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5540 u93 93) u102 102),Z1814,Z1814⟩,⟨Z2907,Z7057,Z2907,Z2907⟩,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4479,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5037,Z1114,Z1114⟩,⟨(R Z2105 u42 42),(R Z5722 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3351,(R (R Z7472 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4690 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5319,Z1331,Z1331⟩,⟨Z2407,(R (R Z6746 u52 52) u116 116),Z2407,Z2407⟩,⟨Z3632,(R (R Z7791 u31 31) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,Z5452,Z1644,Z1644⟩,⟨Z2651,Z6927,Z2651,Z2651⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z895,(R Z4936 u127 127),Z895,Z895⟩,⟨Z1845,(R Z5578 u93 93),Z1845,Z1845⟩,⟨(R u57 Z2947 57),(R (R (R Z7143 u31 31) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z4941 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1866 u108 108),Z5592,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4496,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,Z5044,Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z5727 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z4729 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u122 122),(R Z5328 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2429,(R Z6760 u108 108),Z2429,Z2429⟩,⟨Z3656,(R Z7799 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4829 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R Z5458 u102 102),Z1652,Z1652⟩,⟨Z2659,(R Z6937 u31 31),Z2659,Z2659⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4310 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z4964,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1947 u54 54),Z5632,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3048 121),(R (R Z7290 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4543 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5221 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5791,Z2207,Z2207⟩,⟨Z3445,(R (R (R Z7603 u31 31) u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4768 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R Z5362 u127 127),Z1392,Z1392⟩,⟨Z2459,Z6832,Z2459,Z2459⟩,⟨Z3775,(R Z7843 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z782,(R (R (R Z4848 u12 12) u76 76) u127 127),Z782,Z782⟩,⟨(R u65 Z1701 65),(R Z5502 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6983 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4371 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4988,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5661 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z7359 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4614,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z5249,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5825,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3528,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4787 u12 12) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1539 126),Z5394,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),(R Z6865 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3841⟩,⟨⟨Z811,(R (R Z4876 u12 12) u76 76),Z811,Z811⟩,⟨Z1788,(R Z5526 u93 93),Z1788,Z1788⟩,⟨(R u117 Z2854 117),(R (R Z7025 u52 52) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4428 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5010 u102 102),Z1079,Z1079⟩,⟨Z2076,(R Z5692 u127 127),Z2076,Z2076⟩,⟨Z3317,(R Z7440 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z369 71),Z4651,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5862 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3593,(R (R Z7772 u31 31) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z683,(R (R Z4807 u12 12) u76 76),Z683,Z683⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5435,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2596,(R Z6897 u108 108),Z2596,Z2596⟩,Z3886⟩,⟨⟨Z864,(R (R (R Z4897 u12 12) u76 76) u127 127),Z864,Z864⟩,⟨Z1819,(R Z5560 u93 93),Z1819,Z1819⟩,⟨Z2920,Z7065,Z2920,Z2920⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4266,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z4947,Z907,Z907⟩,⟨Z1873,(R Z5600 u102 102),Z1873,Z1873⟩,⟨Z3018,(R (R Z7248 u28 28) u31 31),Z3018,Z3018⟩⟩,⟨⟨Z269,Z4508,Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5056 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5733 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7508 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z440,(R (R Z4736 u12 12) u76 76),Z440,Z440⟩,⟨Z1368,(R Z5334 u93 93),Z1368,Z1368⟩,⟨Z2438,Z6786,Z2438,Z2438⟩,⟨Z3697,(R Z7812 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4833 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,Z5475,Z1656,Z1656⟩,⟨(R Z2663 u116 116),Z6945,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4334,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4968 u93 93) u102 102),Z969,Z969⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),(R Z7298 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4548 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1186,(R Z5227 u93 93),Z1186,Z1186⟩,⟨(R Z2236 u108 108),Z5799,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3471,(R Z7639 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4773 u12 12) u76 76) u102 102),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u84 Z1425 84),(R Z5367 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2469 46),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3783,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3783,Z3783⟩⟩,⟨⟨Z788,(R (R (R Z4853 u12 12) u76 76) u102 102),Z788,Z788⟩,⟨Z1712,(R Z5512 u93 93),Z1712,Z1712⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6998 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4380 u93 93) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4993,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7366 u31 31) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4621,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z5257 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2299 46),(R Z5831 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3546,(R (R Z7738 u28 28) u31 31),Z3546,Z3546⟩⟩,⟨⟨Z653,(R (R Z4792 u12 12) u76 76),Z653,Z653⟩,⟨(R u126 Z1545 126),Z5398,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),(R Z6874 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨(R u1 Z825 1),(R (R Z4881 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,(R (R Z5531 u93 93) u127 127),Z1794,Z1794⟩,⟨(R u117 Z2864 117),(R Z7033 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4087⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4440,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5029,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2080 u102 102),Z5700,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3321,(R Z7450 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R Z4670 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6731,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3613,(R Z7779 u31 31),Z3613,Z3613⟩⟩,⟨⟨Z690,(R (R (R Z4814 u12 12) u76 76) u93 93),Z690,Z690⟩,⟨Z1634,Z5441,Z1634,Z1634⟩,⟨(R Z2611 u122 122),Z6918,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z883,Z4921,Z883,Z883⟩,⟨Z1825,(R Z5566 u93 93),Z1825,Z1825⟩,⟨(R Z2927 u116 116),Z7077,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4284,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4952 u93 93),Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z5605 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3022 57),(R (R Z7261 u31 31) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,(R Z4519 u102 102),Z294,Z294⟩,⟨(R u7 Z1145 7),Z5202,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5740 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3390,(R (R Z7520 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4740 u12 12) u76 76) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨(R Z2450 u127 127),Z6800,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3732,Z7824,Z3732,Z3732⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1668 1),Z5486,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2748 117),Z6959,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4343,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z4974 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z5646 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7308,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4591,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R Z5232 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2240 u108 108),(R Z5810 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3498,(R (R Z7656 u31 31) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z609,(R (R Z4778 u12 12) u76 76),Z609,Z609⟩,⟨Z1433,(R (R Z5372 u102 102) u127 127),Z1433,Z1433⟩,⟨Z2490,(R (R Z6852 u31 31) u108 108),Z2490,Z2490⟩,Z3823⟩,⟨⟨Z800,(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),Z800,Z800⟩,⟨(R u106 Z1746 106),(R Z5516 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2816 126),(R Z7004 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4393 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z4999,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2047,(R Z5679 u127 127),Z2047,Z2047⟩,⟨(R (R Z3237 u31 31) u61 61),(R Z7388 u108 108),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4631,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5266 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u61 61),(R Z5842 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4797 u12 12) u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1585,(R Z5407 u127 127),Z1585,Z1585⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R (R Z4886 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R (R Z5536 u93 93) u102 102),Z1802,Z1802⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7050,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4095⟩⟩,⟨⟨⟨Z194,(R Z4470 u102 102),Z194,Z194⟩,⟨Z1107,Z5034,Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z5717 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7457 u31 31) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z402 1),Z4682,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,(R Z5312 u127 127),Z1322,Z1322⟩,⟨Z2401,Z6742,Z2401,Z2401⟩,⟨Z3617,(R (R Z7787 u31 31) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,Z5447,Z1640,Z1640⟩,⟨Z2632,(R Z6923 u31 31),Z2632,Z2632⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u84 Z891 84),Z4929,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R Z5574 u93 93),Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4295,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z944 84),Z4959,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u46 Z1935 46),(R Z5624 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3032 57),(R (R Z7276 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4528 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2195,(R Z5750 u102 102),Z2195,Z2195⟩,⟨Z3425,(R (R Z7550 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4745 u12 12) u76 76),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1388,Z5355,Z1388,Z1388⟩,⟨Z2454,(R Z6814 u108 108),Z2454,Z2454⟩,⟨Z3754,(R Z7829 u108 108),Z3754,Z3754⟩⟩,⟨⟨Z758,(R (R Z4843 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2761 117),Z6975,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z4983,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),(R Z5656 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7338,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4596,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5239,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2250,Z5818,Z2250,Z2250⟩,⟨Z3519,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z629,(R (R (R Z4783 u12 12) u76 76) u127 127),Z629,Z629⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5389 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6858,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3830⟩,⟨⟨(R Z807 u76 76),(R (R Z4871 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1761 u102 102),(R (R Z5521 u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2834,Z7009,Z2834,Z2834⟩,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5005 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2064,Z5685,Z2064,Z2064⟩,⟨(R u126 Z3304 126),Z7396,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),Z5285,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨Z3575,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4801 u12 12) u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z4892 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1815,Z1815⟩,⟨Z2908,(R Z7059 u31 31),Z2908,Z2908⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4482,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z5039,Z1116,Z1116⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5723 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3353,(R Z7479 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R Z4691 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),Z5320,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2413,Z6748,Z2413,Z2413⟩,⟨Z3639,(R (R (R (R Z7792 u31 31) u52 52) u108 108) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,(R Z5453 u127 127),Z1646,Z1646⟩,⟨Z2655,(R Z6928 u108 108),Z2655,Z2655⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨Z897,Z4937,Z897,Z897⟩,⟨Z1848,(R Z5579 u93 93),Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7152,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4251 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z4944,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5596,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7225 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4502,Z247,Z247⟩,⟨Z1127,(R Z5046 u127 127),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z5730 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,(R Z7485 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4731 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5329 u93 93) u102 102),Z1341,Z1341⟩,⟨Z2431,(R (R Z6762 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3663,(R (R Z7801 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4830 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,(R Z5459 u102 102),Z1653,Z1653⟩,⟨(R Z2660 u116 116),Z6939,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4311 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z4965 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5633,Z1977,Z1977⟩,⟨(R u121 Z3058 121),Z7293,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4544 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5222 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z5794,Z2210,Z2210⟩,⟨Z3446,(R (R Z7616 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z535,(R (R Z4769 u12 12) u76 76),Z535,Z535⟩,⟨Z1393,(R Z5364 u102 102),Z1393,Z1393⟩,⟨Z2461,Z6833,Z2461,Z2461⟩,⟨Z3776,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4850 u12 12) u76 76) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6988 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4374 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4989,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z5662 u102 102) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4618 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5827 u127 127),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3530,(R (R Z7734 u28 28) u31 31),Z3530,Z3530⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4788 u12 12) u76 76) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1541 126),Z5395,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6866,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R (R Z4877 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5527 u93 93),Z1791,Z1791⟩,⟨(R u117 Z2855 117),Z7030,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4434,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5011 u102 102) u127 127),Z1082,Z1082⟩,⟨(R Z2077 u102 102),Z5695,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3318,(R (R Z7442 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z370 71),Z4663,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1282 u93 93),Z5293,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5867 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3594,(R (R (R Z7774 u31 31) u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z684,(R (R Z4811 u12 12) u76 76),Z684,Z684⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5436,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2605,(R (R Z6899 u52 52) u116 116),Z2605,Z2605⟩,Z3939⟩,⟨⟨Z873,(R (R Z4901 u12 12) u76 76),Z873,Z873⟩,⟨Z1820,(R Z5561 u93 93),Z1820,Z1820⟩,⟨Z2924,Z7070,Z2924,Z2924⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4270 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z4949,Z909,Z909⟩,⟨Z1876,(R Z5601 u102 102),Z1876,Z1876⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R Z4510 u127 127),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5195,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2171 106),(R Z5736 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3385,(R (R Z7510 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1370,(R Z5338 u93 93),Z1370,Z1370⟩,⟨Z2440,(R (R Z6791 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3716,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4835 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,(R Z5480 u127 127),Z1657,Z1657⟩,⟨(R Z2664 u116 116),(R Z6950 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4006 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z4971 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7300,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4550 u102 102) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z5228 u93 93),Z1196,Z1196⟩,⟨(R Z2237 u108 108),Z5800,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3472,(R (R Z7641 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4775 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,(R Z5368 u102 102),Z1427,Z1427⟩,⟨Z2472,(R Z6848 u31 31),Z2472,Z2472⟩,⟨Z3784,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3784,Z3784⟩⟩,⟨⟨Z794,(R (R (R Z4854 u12 12) u76 76) u102 102),Z794,Z794⟩,⟨Z1724,(R Z5513 u93 93),Z1724,Z1724⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4386 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4994,Z1023,Z1023⟩,⟨Z2041,Z5675,Z2041,Z2041⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7367 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4623,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5260 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2302 46),(R Z5837 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3563,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z654,(R (R Z4793 u12 12) u76 76),Z654,Z654⟩,⟨(R u126 Z1546 126),Z5401,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6875,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3861⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1796,(R (R Z5533 u93 93) u102 102),Z1796,Z1796⟩,⟨(R Z2876 u127 127),(R (R Z7036 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4088⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4443,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5030,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2081,(R Z5701 u127 127),Z2081,Z2081⟩,⟨Z3322,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4671 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6732,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3614,(R (R (R Z7780 u31 31) u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z692,(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102),Z692,Z692⟩,⟨Z1635,(R Z5443 u102 102),Z1635,Z1635⟩,⟨(R (R Z2612 u116 116) u122 122),Z6920,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z884,Z4922,Z884,Z884⟩,⟨Z1827,(R Z5570 u93 93),Z1827,Z1827⟩,⟨Z2928,(R Z7078 u108 108),Z2928,Z2928⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4288,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4954,Z932,Z932⟩,⟨(R u117 Z1914 117),(R Z5606 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3029 57),(R Z7262 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4523 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5742 u102 102) u127 127),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3413,(R Z7528 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z483,(R (R Z4742 u12 12) u76 76),Z483,Z483⟩,⟨Z1381,Z5346,Z1381,Z1381⟩,⟨(R Z2451 u127 127),(R (R Z6804 u52 52) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3739,(R (R Z7825 u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4840 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5487 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2755 117),(R (R Z6969 u52 52) u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4344,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z4977 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R Z5652 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7309,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4592,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R Z5233 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2241,(R Z5815 u127 127),Z2241,Z2241⟩,⟨Z3500,(R Z7657 u31 31),Z3500,Z3500⟩⟩,⟨⟨Z615,(R (R Z4779 u12 12) u76 76),Z615,Z615⟩,⟨(R u84 Z1435 84),Z5382,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2500,(R Z6853 u31 31),Z2500,Z2500⟩,Z3826⟩,⟨⟨Z804,(R (R Z4868 u12 12) u76 76),Z804,Z804⟩,⟨(R u106 Z1752 106),(R Z5518 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R (R Z7005 u31 31) u108 108),Z2825,Z2825⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4395 u93 93),Z87,Z87⟩,⟨(R Z1049 u53 53),Z5000,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2052,Z5680,Z2052,Z2052⟩,⟨(R u126 Z3301 126),Z7389,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4637,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5267 u102 102) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3570,(R (R Z7759 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z663,(R (R (R Z4798 u12 12) u76 76) u127 127),Z663,Z663⟩,⟨(R Z1600 u93 93),(R Z5411 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6880 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R (R Z4887 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R (R Z5537 u93 93) u102 102),Z1805,Z1805⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7054,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4471 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5035 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R Z5718 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3339,(R Z7458 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z405 1),Z4686,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1326,Z5315,Z1326,Z1326⟩,⟨Z2402,(R Z6744 u108 108),Z2402,Z2402⟩,⟨Z3619,(R Z7788 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1641,Z5448,Z1641,Z1641⟩,⟨(R Z2634 u52 52),Z6925,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),Z4930,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R Z5575 u93 93),Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R Z7138 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z4960,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,Z5625,Z1937,Z1937⟩,⟨(R u57 Z3033 57),Z7277,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4532 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5210,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R (R Z5751 u102 102) u127 127),Z2196,Z2196⟩,⟨Z3427,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4746 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨(R u46 Z2455 46),(R (R Z6816 u52 52) u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3756,(R (R Z7830 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z774,(R (R Z4844 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5493 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2764 117),Z6976,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z4984,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z5657 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7339 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4598,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1215 84),Z5240,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,Z5821,Z2259,Z2259⟩,⟨Z3521,(R (R (R Z7703 u31 31) u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R Z4784 u12 12) u76 76),Z632,Z632⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5390,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u110 110),(R Z6859 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3833⟩,⟨⟨Z808,(R (R Z4873 u12 12) u76 76),Z808,Z808⟩,⟨Z1765,(R Z5523 u93 93),Z1765,Z1765⟩,⟨Z2842,(R Z7018 u108 108),Z2842,Z2842⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5006 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2073,(R Z5686 u127 127),Z2073,Z2073⟩,⟨(R u126 Z3305 126),(R Z7425 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4646 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5856 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3579,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z679,(R (R (R Z4802 u12 12) u76 76) u102 102),Z679,Z679⟩,⟨(R Z1604 u127 127),(R Z5424 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6889,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z5552 u93 93),Z1816,Z1816⟩,⟨Z2912,Z7061,Z2912,Z2912⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4486,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5724 u102 102) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3355,(R (R Z7481 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),Z5321,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2418,Z6753,Z2418,Z2418⟩,⟨Z3645,(R (R (R Z7794 u31 31) u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5455 u102 102),Z1649,Z1649⟩,⟨Z2656,Z6929,Z2656,Z2656⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩,⟨⟨Z899,(R Z4938 u93 93),Z899,Z899⟩,⟨Z1851,(R Z5584 u93 93),Z1851,Z1851⟩,⟨(R u121 Z2955 121),(R Z7154 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z4945,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5597 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4504,Z267,Z267⟩,⟨Z1128,(R Z5050 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R (R Z5731 u102 102) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,(R (R Z7488 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4734 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5332 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2432,Z6768,Z2432,Z2432⟩,⟨Z3672,(R Z7808 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4831 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,(R (R Z5463 u102 102) u127 127),Z1654,Z1654⟩,⟨(R Z2661 u116 116),Z6941,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4319,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z4966 u93 93),Z958,Z958⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7295,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4546 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5223 u93 93),Z1182,Z1182⟩,⟨Z2226,Z5796,Z2226,Z2226⟩,⟨Z3469,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z538,(R (R (R Z4770 u12 12) u76 76) u93 93),Z538,Z538⟩,⟨Z1421,(R Z5365 u102 102),Z1421,Z1421⟩,⟨Z2463,(R (R Z6837 u52 52) u116 116),Z2463,Z2463⟩,⟨Z3778,(R Z7845 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4851 u12 12) u76 76) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5509 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6990 u52 52) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4375 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4990 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2022 71),Z5672,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7364 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4619 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z5252,Z1223,Z1223⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,⟨Z3531,(R (R Z7736 u28 28) u31 31),Z3531,Z3531⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4790 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5396 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6867 u52 52) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),(R (R Z4878 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z5529 u93 93),Z1792,Z1792⟩,⟨Z2858,(R Z7031 u108 108),Z2858,Z2858⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4435,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨(R Z2078 u102 102),Z5696,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3319,(R (R Z7444 u28 28) u31 31),Z3319,Z3319⟩⟩,⟨⟨Z386,Z4667,Z386,Z386⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3595,(R Z7777 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z686,(R (R (R Z4812 u12 12) u76 76) u127 127),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6908 u31 31),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z881,(R (R (R Z4902 u12 12) u76 76) u127 127),Z881,Z881⟩,⟨Z1822,(R Z5563 u93 93),Z1822,Z1822⟩,⟨(R Z2925 u116 116),(R Z7073 u31 31),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4272 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z4950,Z910,Z910⟩,⟨Z1893,(R Z5602 u102 102),Z1893,Z1893⟩,⟨(R u57 Z3020 57),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4512 u127 127),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5197 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5737 u102 102) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,(R Z7513 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z472,(R (R Z4738 u12 12) u76 76),Z472,Z472⟩,⟨Z1373,(R Z5341 u102 102),Z1373,Z1373⟩,⟨(R Z2448 u127 127),Z6793,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3725,(R (R Z7821 u52 52) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4836 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,Z5482,Z1658,Z1658⟩,⟨Z2665,(R Z6955 u108 108),Z2665,Z2665⟩,(R (R (R Z4008 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4339,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R Z4972 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),(R Z5642 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7302,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4551 u102 102) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,(R Z5229 u93 93),Z1197,Z1197⟩,⟨(R Z2238 u108 108),(R Z5801 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3491,(R Z7649 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4776 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5370 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2488,(R Z6849 u31 31),Z2488,Z2488⟩,Z3787⟩,⟨⟨Z798,(R (R (R Z4856 u12 12) u76 76) u102 102),Z798,Z798⟩,⟨(R Z1734 u42 42),(R Z5514 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2809 126),(R Z7002 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4387 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z4995,Z1024,Z1024⟩,⟨Z2042,Z5677,Z2042,Z2042⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z7368 u31 31) u52 52) u116 116),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4624,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R Z5261 u102 102),Z1232,Z1232⟩,⟨Z2308,Z5838,Z2308,Z2308⟩,⟨Z3564,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4794 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1547 u93 93),(R Z5402 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2547 121),(R (R Z6876 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨(R u65 Z840 65),(R (R Z4883 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R (R Z5534 u93 93) u102 102),Z1797,Z1797⟩,⟨Z2878,Z7037,Z2878,Z2878⟩,Z4091⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4466 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R Z2082 u102 102),Z5705,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3326,(R Z7455 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),(R Z4672 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5305,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6739 u31 31),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3615,(R (R Z7783 u31 31) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1638,Z5445,Z1638,Z1638⟩,⟨Z2613,Z6921,Z2613,Z2613⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z4926 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1829,(R (R Z5571 u93 93) u127 127),Z1829,Z1829⟩,⟨(R Z2929 u116 116),Z7111,(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4955 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),(R (R Z5607 u102 102) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3030 57),(R (R (R Z7263 u31 31) u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4524 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5207 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z5745 u102 102),Z2189,Z2189⟩,⟨Z3415,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4743 u12 12) u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1384,Z5347,Z1384,Z1384⟩,⟨(R Z2452 u127 127),Z6805,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3742,(R Z7827 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4841 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2757 117),(R Z6972 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4346,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),(R Z5654 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3104,(R Z7333 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z330 71),Z4594,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2247,(R Z5816 u127 127),Z2247,Z2247⟩,⟨Z3501,(R (R (R Z7658 u31 31) u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z4781 u12 12) u76 76),Z618,Z618⟩,⟨(R u84 Z1438 84),Z5383,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R (R Z6854 u31 31) u52 52) u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3828⟩,⟨⟨(R Z805 u76 76),(R (R Z4869 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1753 106),(R Z5519 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2830,(R Z7006 u31 31),Z2830,Z2830⟩,Z4055⟩⟩,⟨⟨⟨Z88,(R Z4396 u93 93),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5001 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2061,Z5681,Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R Z7392 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4639,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z5279,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,(R Z5846 u127 127),Z2334,Z2334⟩,⟨Z3572,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,(R (R Z6881 u52 52) u116 116),Z2560,Z2560⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R (R Z5539 u93 93) u102 102),Z1813,Z1813⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7056,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4477,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,Z5036,Z1113,Z1113⟩,⟨(R u57 Z2100 57),(R Z5720 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,(R (R (R Z7459 u31 31) u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),Z4687,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5316 u102 102),Z1328,Z1328⟩,⟨Z2404,Z6745,Z2404,Z2404⟩,⟨Z3620,(R (R (R Z7789 u31 31) u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1643,Z5449,Z1643,Z1643⟩,⟨(R Z2635 u52 52),Z6926,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),Z4935,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1839 u52 52),(R (R Z5576 u93 93) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2946 57),(R Z7139 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z4961,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1939 46),Z5626,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),(R (R (R Z7288 u52 52) u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4534 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5211 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R (R Z5752 u102 102) u127 127),Z2198,Z2198⟩,⟨Z3428,(R (R Z7576 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R Z4749 u12 12) u76 76),Z493,Z493⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨(R u46 Z2456 46),Z6818,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3757,(R (R Z7832 u52 52) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4846 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5498 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6978 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4363,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z4985,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),(R Z5658 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7340,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5242,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2263 u42 42),(R Z5822 u127 127),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3522,(R (R Z7716 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5391,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6861 u52 52) u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3835⟩,⟨⟨(R Z809 u76 76),(R (R Z4874 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1773,(R Z5524 u93 93),Z1773,Z1773⟩,⟨Z2843,Z7019,Z2843,Z2843⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5007 u102 102),Z1076,Z1076⟩,⟨Z2074,Z5687,Z2074,Z2074⟩,⟨(R u126 Z3306 126),Z7433,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4647 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5860,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3589,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z680,(R (R Z4805 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5425 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6892 u31 31),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z4895 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,(R Z5553 u93 93),Z1817,Z1817⟩,⟨Z2913,Z7063,Z2913,Z2913⟩,Z4111⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4490,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,(R Z5041 u127 127),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5725 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3357,Z7482,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R Z4708 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),Z5322,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2423,(R Z6755 u31 31),Z2423,Z2423⟩,⟨Z3647,(R (R (R Z7796 u31 31) u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4826 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R Z5456 u102 102),Z1650,Z1650⟩,⟨Z2657,(R (R Z6930 u52 52) u116 116),Z2657,Z2657⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z901 84),Z4939,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,(R (R Z5586 u93 93) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R (R Z7156 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27017 ok27017)
