import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s38900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342687) (lf 8781587004781436207116) (lf 90117)) (node (lf 1008911880453062800) (lf 123154363039840) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 1116987273641558060) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 1080987063388209224) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 119856096296984) (lf 8191120063133374562326) (lf 1155211)) (node (lf 32438747504683) (lf 136347495383064) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167947789) (lf 8043744285419708792884) (lf 5167947789) (lf 5167947789)) (node (lf 132507192107185) (lf 1026940570264436826) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 1026919677798285323) (lf 936849888300892192) (lf 10134659219)) (node (lf 16174686383) (lf 8264952078723155656732) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 981884782781349942) (lf 52232641372183) (lf 52232641372183)) (node (lf 1157561459784024256) (lf 101165404733448) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888236565) (lf 1116998268757737483) (lf 936845486496284720) (lf 18143888236565)) (node (lf 12953526455) (lf 9150593952646429409308) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973726) (lf 136347898544186) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3260783) (lf 8191048004439824875540) (lf 1597573)) (node (lf 1351717) (lf 1117024658312331376) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 9150620983040286703660) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 1117010363385823308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 85765799510027) (lf 6051252716781923729434) (lf 253969)) (node (lf 1351106279510409228) (lf 136347495497752) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 9150611980239078457396) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 1035953267077333092) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 981884783653765174) (lf 7453250307880231714852) (lf 99516339626131)) (node (lf 3557187603) (lf 85767007715356) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068439) (lf 981890277923356730) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 891802890870751240) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 136348770959432) (lf 1071971072872398928) (lf 103914654638221)) (node (lf 864795044384964764) (lf 8264952087519248678956) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101206689) (lf 1116998268757835840) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 6125012663782550487052) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 6494019607249497178132) (lf 4630585349)) (node (lf 15369281669) (lf 94562832187416) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 981883680853540916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 125352782102604) (lf 1941733) (lf 1941733))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 765696606027989018) (lf 1302663)) (node (lf 8707709976289488486540) (lf 1026943867054456856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 1116992771199549494) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 891789696731021320) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 9060286522) (lf 828759099599880230) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 8855301932278463594524) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489244874) (lf 119852807847994) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 891809487940616200) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 136347495530507) (lf 1071971067906293840) (lf 6375596055)) (node (lf 11732417493144888000542) (lf 94563100737580) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1859747) (lf 8855446067257749012544) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 6272631652368769122316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 85763786211335) (lf 999880488116797460) (lf 581639)) (node (lf 15503581351) (lf 864791188308672536) (lf 15503581351) (lf 15503581351)) (node (lf 50033081294923) (lf 98961147363380) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 8486529212276024311894) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 7305649331493499338784) (lf 5436088337)) (node (lf 16040468655) (lf 774704902646890524) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 100064014434358) (lf 1761491) (lf 1761491)) (node (lf 16712130745) (lf 693636807732150280) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 136348770959418) (lf 7305703380186586021930) (lf 1269787)) (node (lf 101717107957927) (lf 1116978477548535836) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701903) (lf 1080983764853276730) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 108858631045128) (lf 3326235) (lf 3326235))) (node (node (lf 87045020344130017658339344) (lf 1008926172627337306) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620096835744) (lf 8855301941074556616748) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029942616135) (lf 131948912148552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 8781415867995595816972) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 6493929535256949604372) (lf 548871)) (node (lf 2886000675) (lf 1080989263955099748) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8265123224305089069100) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 1080989262411497544) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 125351036649483) (lf 909828289865531414) (lf 1155085)) (node (lf 11745468587) (lf 963875879145439256) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 963869284760207412) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 1117012562812010586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1116991671687872523) (lf 882793494874718240) (lf 10403111059)) (node (lf 16174686381) (lf 810733703289798684) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 9150593966940080570422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 999883785980035080) (lf 3227907) (lf 3227907))) (node (node (lf 2214830101) (lf 105562445430848) (lf 936856486981271620) (lf 2214830101)) (node (lf 136902151184565) (lf 9150611967044938924060) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1008911876090298432) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3375473) (lf 6493974571253223391252) (lf 1597575)) (node (lf 55528894275589) (lf 774704900767711256) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 1116987274044571692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960203) (lf 1035947767908483148) (lf 16040960203) (lf 16040960203))) (node (node (lf 647179) (lf 85771235721244) (lf 7231844337501482516506) (lf 647179)) (node (lf 95119232770189) (lf 125351037075480) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1035926878798266420) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 9150666050922397696102) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 1026920779659116598) (lf 7453277329477995986980) (lf 10537312389)) (node (lf 12148170899) (lf 1026906483658801180) (lf 12148170899) (lf 12148170899)) (node (lf 2040023) (lf 1116998268757737530) (lf 2040023) (lf 2040023)) (node (lf 3195149) (lf 891803990382395400) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228684) (lf 117657073008716) (lf 7674737355146901635140) (lf 846764701413228684)) (node (lf 8523358267) (lf 9150395803058917769260) (lf 8523358267) (lf 8523358267)) (node (lf 6913040483) (lf 8412679173491640680512) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7231817308207136849932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 828759098391920660) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 94566456066072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1116991671687921716) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 1117024657037197388) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 810742500255236140) (lf 891813891624452122) (lf 1695903)) (node (lf 3288719403) (lf 123153758814232) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 8043645207327418089526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130743) (lf 693635708220506120) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 9328754746) (lf 936849888703545382) (lf 819742003734659206)) (node (lf 101716973625493) (lf 963856087936204828) (lf 101716973625493) (lf 101716973625493)) (node (lf 999919527894007962) (lf 131948912148538) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 108863999754248) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 981902375839809622) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 1026915279751823404) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727339076) (lf 8855464081656258527296) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211591) (lf 6272640659568023879692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209157) (lf 98965375057944) (lf 6493974572352735019030) (lf 40133852209157)) (node (lf 11879637157) (lf 1035927976698888216) (lf 11879637157) (lf 11879637157)) (node (lf 120410416439491) (lf 1035926877187407924) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 9150621006130030886998) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 819754097556504628) (lf 8191102054232423186464) (lf 14026940557)) (node (lf 1450033) (lf 8264916049926136627228) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1035927976699068470) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 792716001010696200) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897477251082) (lf 105562444988480) (lf 909828291207708714) (lf 85232590957989897477251082)) (node (lf 135802102669463) (lf 8412679153700431380508) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 1035951066443415610) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 111057654333448) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972785569808) (lf 1117012563684425818) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 963864884029227052) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1008923970718318664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8781442889593360089100) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 8191029990041315360788) (lf 286739)) (node (lf 12013838499) (lf 125352782102539) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 8486511174787770613804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454243941) (lf 1117019159478976584) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 136348502523928) (lf 1071957876451164182) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1116998268757737496) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 981883683269722164) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 1026943868799320160) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 100064886734902) (lf 936836690403262496) (lf 14161240211)) (node (lf 16174817457) (lf 819740899189112860) (lf 16174817457) (lf 16174817457)) (node (lf 16577716439) (lf 9150620988537844842550) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 101165807435784) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 117656804573256) (lf 909835988728627270) (lf 88521223397525)) (node (lf 3959775259) (lf 9150666010240467468316) (lf 3959775259) (lf 3959775259)) (node (lf 6510223393) (lf 1116998268757803072) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 5682272791614206427148) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7674566191972782178324) (lf 1335443)) (node (lf 15369281699) (lf 85766739034136) (lf 15369281699) (lf 15369281699)) (node (lf 118211393151171) (lf 819754093328646196) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040681643) (lf 1026943867054456908) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 1026906486007955484) (lf 6493992588950267789338) (lf 1187979)) (node (lf 97318390243469) (lf 8456339480) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 100060390441014) (lf 44535523156041) (lf 44535523156041)) (node (lf 135255098540210) (lf 666609712007053320) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 30238247673875) (lf 1080963973643681803) (lf 999900283352629284) (lf 30238247673875)) (node (lf 1482805) (lf 85770363158556) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 119852807815226) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 1071947978161569800) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 123154631229516) (lf 999906876395864132) (lf 2214846491)) (node (lf 8523358239) (lf 819749695013699628) (lf 8523358239) (lf 8523358239)) (node (lf 15504023779) (lf 963875881829974080) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 693631315408535564) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 999900282278887444) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 98960878764056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 7896071253637961613364) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574799) (lf 8412697199984778100822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957193) (lf 94561892663307) (lf 101165405372442) (lf 1140957193)) (node (lf 3154468903) (lf 126452293746712) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751184) (lf 9150449851752004452406) (lf 123159329751184) (lf 123159329751184)) (node (lf 1117028512710705334) (lf 792714901499052040) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026205551422750854) (lf 123154362794042) (lf 7305793449980110340134) (lf 7896026205551422750854)) (node (lf 828761849185206420) (lf 1080949679992668188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794701) (lf 1008923970718318650) (lf 794701) (lf 794701)) (node (lf 3326231) (lf 12348882952) (lf 3326231) (lf 3326231))) (node (node (lf 999887088878043286) (lf 1035945571099918422) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557105825) (lf 94566456180780) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1035933475868033088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 747674510937079820) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 3892510731) (lf 7674566193072293806102) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 4832313368) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982089117834) (lf 963869282075770932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913489) (lf 1117010363788755030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845490254913676) (lf 98965106786356) (lf 828759099197227040) (lf 936845490254913676)) (node (lf 62125695672337) (lf 774704906270769180) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 8486466144289054965814) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 909809593067159560) (lf 8523735135) (lf 8523735135))) (node (node (lf 120407060603027) (lf 963875882433953856) (lf 891806191687614506) (lf 120407060603027)) (node (lf 1107986675685277862) (lf 8412697168098940895260) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 105785658223678075989245982) (lf 1035953265466703930) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 130849266532360) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 1026943869403299936) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570617411) (lf 1080958476085690412) (lf 5570617411) (lf 5570617411)) (node (lf 108203214755541699262988326) (lf 1117010363385823304) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 999900281742016524) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 6493947549655459119124) (lf 1106053)) (node (lf 15235080355) (lf 1117019159478976523) (lf 15235080355) (lf 15235080355)) (node (lf 125357547602052) (lf 8486529189186280128556) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243913) (lf 136347898544200) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 702640716170477700) (lf 774704907143184412) (lf 8191246163922941165590) (lf 702640716170477700)) (node (lf 26941055082509) (lf 123151745351704) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9150593965840568942644) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 1080987064327864416) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 100064618446902) (lf 6272640672762163413028) (lf 29139004465171)) (node (lf 1466419) (lf 9150404801462079504412) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 1116992771602710582) (lf 16577650839) (lf 16577650839)) (node (lf 3383707) (lf 999887084514967560) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 123154362794056) (lf 1071965575314260038) (lf 103914386186389)) (node (lf 12953559197) (lf 7084360466799689891884) (lf 12953559197) (lf 12953559197)) (node (lf 15101321377) (lf 1008911876090331200) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 828744804203675660) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3252619) (lf 6272640663966070390804) (lf 1089541)) (node (lf 11611185285) (lf 1116978477548142616) (lf 11611185285) (lf 11611185285)) (node (lf 963883583311200390) (lf 819754096684089396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857723052202) (lf 123153758814284) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695889) (lf 1035913685531148316) (lf 828755800259641370) (lf 1695889)) (node (lf 130303739076749) (lf 117656200593432) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1008906378532044854) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 738667307118723080) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 100064014286859) (lf 936838889426518052) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 8043645193033766928412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 131948912115770) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 909820588183601160) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 131950455947340) (lf 999907975907491910) (lf 2080595991)) (node (lf 8523309103) (lf 8855256905078282829868) (lf 8523309103) (lf 8523309103)) (node (lf 1892579) (lf 8855419045659984740416) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 9059893259) (lf 8191246162823429537812) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1080962874132037656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 8486367063997741006900) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13503521126143398363182) (lf 8412724221582542372950) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 8191291202118238208026) (lf 2214731785)) (node (lf 7449468967) (lf 6641602571436743295004) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430928) (lf 1008906378532159542) (lf 131956429430928) (lf 131956429430928)) (node (lf 25233924214) (lf 909808493555515400) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 126450682773515) (lf 936839988938145830) (lf 18143619751945)) (node (lf 30239992635415) (lf 1008892084881031196) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 117656200593466) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 107759119400968) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 117656804900950) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197630113) (lf 8043645201829859950636) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909249589412) (lf 119852807848008) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490121) (lf 7305676342096147333132) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 9060286488) (lf 6493992586751244533782) (lf 106507)) (node (lf 12349472934) (lf 123151745237016) (lf 12349472934) (lf 12349472934)) (node (lf 5167996941) (lf 1035926877187440692) (lf 5167996941) (lf 5167996941)) (node (lf 1657386792662138960) (lf 9150593986731289870426) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812127763) (lf 963869285364187188) (lf 8781442900588476366880) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 810733699665920028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1613973) (lf 8412697182392592056374) (lf 1613973) (lf 1613973)) (node (lf 17249018049) (lf 1071939182068416520) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590655615114) (lf 1008911876090232843) (lf 909828291610361904) (lf 981871590655615114)) (node (lf 1107986125593821334) (lf 981870489130188828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245099727) (lf 1080990361923141690) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 1080987064931844192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 1008900880974053420) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1117012562409111624) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 7674737324360576057356) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 1071933684510949388) (lf 155653)) (node (lf 1335331) (lf 123153758814219) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 94566456328236) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1117015860944044104) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 123154362794008) (lf 8191147084731138834454) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8456192024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12248998395249496195084) (lf 8265105214304626065460) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419363537) (lf 1035947769519194202) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403094675) (lf 1035926877187244043) (lf 999900283084193824) (lf 10403094675)) (node (lf 132504104607919) (lf 8412526031313100505116) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907479) (lf 8412724203990356328502) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162371) (lf 891797393312530440) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 8781587024572645507120) (lf 18143888236557)) (node (lf 136902151184567) (lf 1008892086894460956) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708908190) (lf 105558217130048) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3285391) (lf 693635713455046676) (lf 1138823)) (node (lf 55528894275619) (lf 131949851967499) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 1035922480751755308) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 117656200593484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385041) (lf 85771235573788) (lf 6272613645666841002010) (lf 385041)) (node (lf 97318390292645) (lf 8456306712) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1026919679543509044) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 9150666049822886068324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312403) (lf 1008906381149601846) (lf 765702103586127908) (lf 10537312403)) (node (lf 3959873587) (lf 963856087936090140) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1008911876090232890) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 90166933094408) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 9060728904) (lf 122058139566174) (lf 103914386137229)) (node (lf 4362559543) (lf 8412526040109193527340) (lf 4362559543) (lf 4362559543)) (node (lf 17248821409) (lf 105561572606016) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 6272586616372495335436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 7305676346494193844244) (lf 1409392645)) (node (lf 99517413499013) (lf 94563100622872) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 1008905279020417076) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941677) (lf 1080990361923141708) (lf 1941677) (lf 1941677))) (node (node (lf 1433735) (lf 85770362912779) (lf 7674638252865355120666) (lf 1433735)) (node (lf 8707709974640019669132) (lf 1035951066443415576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 864791188845625398) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 999876089398525960) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 4832313355) (lf 882806693175001126) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 9150449837458353291292) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 123151745384506) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 999895880608120840) (lf 3227925) (lf 3227925))) (node (node (lf 778271) (lf 136348770959436) (lf 1071978764487688286) (lf 778271)) (node (lf 11732696719620319854622) (lf 963864884029112364) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 1876069) (lf 9150593972437638709312) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7305649320498383061004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 85770966892568) (lf 5903651740395191353366) (lf 1237127)) (node (lf 15503646887) (lf 100060390408216) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 963869282075738164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 8855464093750886432854) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 94566456066055) (lf 828753601639006240) (lf 5436219409)) (node (lf 11745452199) (lf 774704902915325980) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 981884780365316150) (lf 1794259) (lf 1794259)) (node (lf 17249018041) (lf 720658405899026440) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738724379) (lf 8456192011) (lf 7453277332776530870314) (lf 50031738724379)) (node (lf 101717107957911) (lf 85770363306012) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701855) (lf 1117012562409111610) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 1071965570347876360) (lf 3391773) (lf 3391773))) (node (node (lf 87046200935750735069642768) (lf 1026940571136852058) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027619828400288) (lf 9150449846254446313516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029942616103) (lf 136347495530568) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 7305703363693911605260) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 828744804740546580) (lf 155659)) (node (lf 3422871587) (lf 1117018060974129252) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181763) (lf 8412697176895033917484) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108012517094375590) (lf 1117018059967332424) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 125353654517784) (lf 936849887629803542) (lf 42334217805837)) (node (lf 11611234467) (lf 1008911876090232856) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 8265123228703135580212) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 8486529217773582450784) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 1116991672963498036) (lf 7674737335355692335136) (lf 12013723795)) (node (lf 132504104607917) (lf 819740897981153308) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134471) (lf 1008906380545622070) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 84669374873608) (lf 3252619) (lf 3252619))) (node (node (lf 2214830093) (lf 9060319304) (lf 999906881764573252) (lf 2214830093)) (node (lf 16711622837) (lf 1026906485403975708) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1026926274868215872) (lf 6510338129) (lf 6510338129)) (node (lf 3457325) (lf 8191020978444014092300) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3408241) (lf 828750302298767380) (lf 1204363)) (node (lf 10773348927598900822020) (lf 810733698323546136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 819754092120686644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906463915) (lf 1080983764853276748) (lf 15906463915) (lf 15906463915))) (node (node (lf 385055) (lf 981870490002604060) (lf 7305631313796454940698) (lf 385055)) (node (lf 130303739125925) (lf 126450682920984) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 9150666023434607001652) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1080990362862747750) (lf 1859795) (lf 1859795))) (node (node (lf 12147990677) (lf 1035927978913873974) (lf 792723701350400036) (lf 12147990677)) (node (lf 12282388643) (lf 1035913683047759900) (lf 12282388643) (lf 12282388643)) (node (lf 16711950551) (lf 105561572507706) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 936839987327189000) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 119852807847947) (lf 8191246189211708604484) (lf 846763051944411276)) (node (lf 4362526767) (lf 810742499382820908) (lf 4362526767) (lf 4362526767)) (node (lf 6778806339) (lf 8486466149786613104704) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 7305604284502109274124) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 882806691967041556) (lf 4630683653)) (node (lf 1368103) (lf 819754091852234776) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 98964502691892) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 131949851967564) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 819749693805658123) (lf 909828290133966874) (lf 1695919)) (node (lf 3288719399) (lf 1080989262411497496) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 8265006136212335362102) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781975) (lf 720657306387382280) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191810515078) (lf 117653516009483) (lf 999900283486847014) (lf 963857191810515078)) (node (lf 103915996881045) (lf 981870486714122268) (lf 103915996881045) (lf 103915996881045)) (node (lf 794715) (lf 136347495530554) (lf 794715) (lf 794715)) (node (lf 3227927) (lf 111063023042568) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1008923973604081750) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 1035922479140782124) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603338648727339044) (lf 9150611986836148224064) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 100064618266648) (lf 828750302432985110) (lf 40133852274697)) (node (lf 12416508069) (lf 1116992771199516696) (lf 12416508069) (lf 12416508069)) (node (lf 13893198019) (lf 1080962874132201524) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 1035945570495938646) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879587985) (lf 98959939239947) (lf 8781397864592202580000) (lf 11879587985)) (node (lf 62125695688749) (lf 8412490002516081475612) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 1080963973643862070) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 101165136265224) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 105558217064455) (lf 999900283755282474) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8486466129995403804700) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 1080987063388209210) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 999913472794427400) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 119855223881735) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 1008900880974020652) (lf 5033730115) (lf 5033730115)) (node (lf 65427854647335) (lf 1026938369496236104) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 891813890684928012) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 675621314945531924) (lf 548883)) (node (lf 15235063971) (lf 125353654730852) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 8855446056262632734764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 126452293746760) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 9060728856) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 26941055131685) (lf 105561572507672) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8412724202890844700724) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107209818288) (lf 9150621011627589025888) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 8781587015776552484896) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8043600157037493141532) (lf 16174686353) (lf 16174686353)) (node (lf 14967038103) (lf 1035927978309894198) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 882793492458504200) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 117653516124171) (lf 936857586492899398) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 1080949680932519964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 105561572573248) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 6051207673089068548108) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3506545) (lf 720657311219318804) (lf 1597587)) (node (lf 99517413499043) (lf 963856087935844376) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 8043600170231632674868) (lf 127007486173379) (lf 127007486173379)) (node (lf 15235375275) (lf 1035951066443415628) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187975) (lf 1026906486276390940) (lf 6272640667264605274138) (lf 1187975)) (node (lf 103915728511117) (lf 981902372551442456) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 100060658876470) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 675616911396012040) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 1116992772206690358) (lf 101166076461092) (lf 47830433718291)) (node (lf 29140480991253) (lf 864776895194464284) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586587) (lf 123151745351738) (lf 6107586587) (lf 6107586587)) (node (lf 3162383) (lf 792726996127137800) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 125351037075467) (lf 8191291226307494019142) (lf 2214846487)) (node (lf 3959873583) (lf 819749695282135084) (lf 3959873583) (lf 3959873583)) (node (lf 1876195) (lf 8265123235300205346880) (lf 1876195) (lf 1876195)) (node (lf 3277119) (lf 8781343810401557757964) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 101165002719252) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 98961147199512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 8043645206227906461748) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 8486484176279750525014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731789) (lf 94567328596012) (lf 7305793443383040573466) (lf 2214731789)) (node (lf 385067) (lf 1117024657037197336) (lf 385067) (lf 385067)) (node (lf 131955422773392) (lf 864791192469504054) (lf 131955422773392) (lf 131955422773392)) (node (lf 2039929) (lf 101165002031112) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 123154631229498) (lf 7674737338654227218470) (lf 18143619768341)) (node (lf 846776247694688404) (lf 1116978477548503068) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794653) (lf 1026938369496236090) (lf 794653) (lf 794653)) (node (lf 3408153) (lf 891820483057057800) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 1080981567373705302) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 864785691287486508) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 9150666030031676768320) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408201) (lf 8781397853597086302220) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205143286557491204) (lf 9328607256) (lf 8191075027137100775446) (lf 9740205143286557491204)) (node (lf 101166882275492) (lf 5100748824) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 981883680853688372) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 8412724223781565628506) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 98965375221812) (lf 7305703374689027883040) (lf 1204243)) (node (lf 62126769446929) (lf 6715425576528734748700) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728709) (lf 8855401025763917086774) (lf 1728709) (lf 1728709)) (node (lf 1720444884563640414) (lf 936831191234035720) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407194820755) (lf 963875879145439243) (lf 7674755355251759988778) (lf 120407194820755)) (node (lf 1107986675685277846) (lf 8486484144393913319452) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025195735) (lf 1080989262411497530) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 1026943867054456843) (lf 123705863938193) (lf 123705863938193)) (node (lf 6644359235) (lf 94566456295468) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118569510) (lf 117656200593480) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178845) (lf 101164465848332) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 7231817312605183361044) (lf 1138821)) (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8855464070661142249516) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1008923970718318668) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 774698310208405636) (lf 810733704162213916) (lf 891795196571336726) (lf 774698310208405636)) (node (lf 1351106279510458404) (lf 125351037042712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1008905281033994292) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 1117015861346893920) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 100060658843659) (lf 828753601907441700) (lf 29139004497941)) (node (lf 3691421747) (lf 819740902544556060) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 105557948629050) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 87967909806088) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 125353654517832) (lf 936859785516154954) (lf 103914386186381)) (node (lf 12685058221) (lf 810742495758942252) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1026926274868248640) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 675616916899020812) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3375481) (lf 828753600833699860) (lf 872488965)) (node (lf 15369347237) (lf 85770362912792) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 864790088797077556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129757540335786) (lf 1035953265466703948) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302667) (lf 1080949681536499740) (lf 7231889373497756303386) (lf 1302667)) (node (lf 6936768500368374268044) (lf 1008926169741606936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1026920777309962294) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 765688905285599240) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 100064887291958) (lf 6494019617145101828134) (lf 47832446984211)) (node (lf 169328347742228) (lf 8265006121918684200988) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 136347495497786) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 936842186350477320) (lf 3293455) (lf 3293455))) (node (node (lf 253979) (lf 131948912148491) (lf 8781650087062056714310) (lf 253979)) (node (lf 8523309087) (lf 819749698637578284) (lf 8523309087) (lf 8523309087)) (node (lf 15504007363) (lf 9150566950839874437184) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7305631306099873546252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 100064618266635) (lf 891794097059708948) (lf 73735)) (node (lf 12282290339) (lf 1116991671687872536) (lf 12282290339) (lf 12282290339)) (node (lf 12101532526851584983048) (lf 8855301945472603127860) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503584177088541343790) (lf 8486511197877514797142) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3288473609) (lf 1008900883859898412) (lf 936833391868379162) (lf 3288473609)) (node (lf 909359) (lf 6715389547731715719196) (lf 909359) (lf 909359)) (node (lf 1728595) (lf 1026920777310076982) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 936830091722391560) (lf 25233924200) (lf 25233924200))) (node (node (lf 1261025489527685140) (lf 131948912001035) (lf 8781587019075087368230) (lf 1261025489527685140)) (node (lf 3691307031) (lf 1026906483658948636) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034775) (lf 1008926169741606970) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 909835981346619400) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 117656200593419) (lf 53330676293661) (lf 53330676293661)) (node (lf 869298094524989600) (lf 8265006130714777223212) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1062975421309026468) (lf 123151745384520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162443) (lf 7453250294686092181516) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 4832034827) (lf 738672809240461334) (lf 221195)) (node (lf 12349472932) (lf 125351036928024) (lf 12349472932) (lf 12349472932)) (node (lf 5436448837) (lf 1080962874132234292) (lf 5436448837) (lf 5436448837)) (node (lf 1657386792662138928) (lf 1008926171754922074) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422740499) (lf 981883684142137396) (lf 882806692772347936) (lf 3422740499)) (node (lf 11879702701) (lf 810733699934355484) (lf 11879702701) (lf 11879702701)) (node (lf 14094467220) (lf 8486484158687564480566) (lf 14094467220) (lf 14094467220)) (node (lf 17248952545) (lf 720660604922314760) (lf 17248952545) (lf 17248952545))) (node (node (lf 981870491076804746) (lf 1035933474257108999) (lf 101166881767472) (lf 981870491076804746)) (node (lf 106115288719541) (lf 8412724189696705167388) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245099679) (lf 1117019159478976570) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 1008894837821505680) (lf 1117015861950873696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 1026915279751970860) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 119855223881800) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 891789699013197836) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 5682272796012252938260) (lf 286725)) (node (lf 2617548835) (lf 123154631475296) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 8486466138791496826924) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 123153758814280) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 123154631229464) (lf 882806692101259286) (lf 1400971)) (node (lf 10994466657705893576714) (lf 105557948629016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 8486466143189543338036) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 9150666044325327929434) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 1080962875944468532) (lf 101165808025632) (lf 12013707411)) (node (lf 12953460909) (lf 8486313007608072929308) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 8486511180285328752694) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 909811792090447880) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 105561572507655) (lf 891820490707484740) (lf 15944730714125)) (node (lf 16711622839) (lf 8486529180390187106332) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926440472734) (lf 963875879145504832) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3309935) (lf 6051252713483388846100) (lf 1204359)) (node (lf 29140078338053) (lf 136347898544139) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687883331) (lf 9150666019036560490540) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196226605860044872) (lf 1008926169741606988) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647185) (lf 864776894657298443) (lf 6493974574551758274586) (lf 647185)) (node (lf 97318390292621) (lf 119852807847960) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8855473082258443518004) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 1080989263351119972) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1008906378532012043) (lf 8781415881189735350308) (lf 12147925139)) (node (lf 12282405043) (lf 981870486714007580) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1026926274868150330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 101166210138120) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 9329164360) (lf 1071978769453793374) (lf 720662262378037388)) (node (lf 4362559535) (lf 8486313016404165951532) (lf 4362559535) (lf 4362559535)) (node (lf 1153045214564843680) (lf 8043744292016778559552) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 6493947545257412608012) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 7453250299084138692628) (lf 2483134469)) (node (lf 125906229502117) (lf 1008900880973791256) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1035926877187293236) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177957) (lf 1117019159478976588) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 85771236130844) (lf 8191147086930162090010) (lf 1695879)) (node (lf 8707709976289488437388) (lf 1080987063388209176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 864791189114060854) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 76972793364488) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 9328721978) (lf 891813892429758502) (lf 118209782145171)) (node (lf 103916265447589) (lf 864776898818342940) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060489179290) (lf 125351037075514) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277077) (lf 96764002959368) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 8456339463) (lf 10805829787) (lf 10805829787)) (node (lf 11732696716321784971294) (lf 981879282807029804) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 55531981545509) (lf 1008911878103760960) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342661) (lf 7453223273088327909388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 94567060045848) (lf 6272586621870053474326) (lf 1368199)) (node (lf 127005875298467) (lf 1008906378532012056) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 1008905279020531764) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194287) (lf 9150611998930776129622) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 94566456066059) (lf 7305658338692754096160) (lf 10805715085)) (node (lf 16040452267) (lf 7895981168451274506268) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1008906378532192310) (lf 1728707) (lf 1728707)) (node (lf 140754200477880) (lf 738672804676943880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85231410240267290920763402) (lf 9329164346) (lf 792726999885283370) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 8043744272225569259548) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 119855223881786) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 936859778536783880) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 1080983764853276683) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 864785694911365164) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 8456339528) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7674638245168773726220) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 7305586274501646270484) (lf 286731)) (node (lf 11208532131) (lf 1117018059967332363) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 981879285223211052) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720617126) (lf 125352782102600) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 999900282413105174) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1026926274868150296) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 8412697181293080428596) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837136) (lf 8855464099248444571744) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 98964502642699) (lf 8191246169420499304480) (lf 14161207443)) (node (lf 132503030833297) (lf 7084369465202851627036) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134423) (lf 8855464076158700388406) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 747685501624123400) (lf 3260675) (lf 3260675))) (node (node (lf 1946329101) (lf 9328754760) (lf 107764488405060) (lf 1946329101)) (node (lf 16711688377) (lf 9150620974244193681436) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 1035933474257174592) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 666609717644263436) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3441009) (lf 7231844334202947633172) (lf 1335435)) (node (lf 11611185315) (lf 819740897712504856) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 7084369478396991160372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878283) (lf 1117012562409111628) (lf 16040878283) (lf 16040878283))) (node (node (lf 647199) (lf 1008892084880637959) (lf 7674566195271317061658) (lf 647199)) (node (lf 130303739125901) (lf 131948912148504) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1080962875072053300) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1117019159881777254) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 1035927976698888203) (lf 891813892295540772) (lf 12147925125)) (node (lf 12282388627) (lf 1080949679992553500) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 5100863546) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 999890383049900040) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413179532) (lf 119856096297036) (lf 891820485338775620) (lf 846764701413179532)) (node (lf 8523358263) (lf 819749694074175532) (lf 8523358263) (lf 8523358263)) (node (lf 6778806307) (lf 8855401031261475225664) (lf 6778806307) (lf 6778806307)) (node (lf 3162431) (lf 7674539165976971395084) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 891813891221798932) (lf 10000375941)) (node (lf 30239724199971) (lf 98959939239960) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 864790089333997620) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 136347898544204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 936849887898239002) (lf 7600842271574581133446)) (node (lf 401455) (lf 125352782102552) (lf 401455) (lf 401455)) (node (lf 132506252353681) (lf 8412580088802280210486) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 747678904554258440) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 119852807700491) (lf 101166210678822) (lf 963870385950048390)) (node (lf 846777897163571364) (lf 1008892084880998428) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 745549) (lf 8456339514) (lf 745549) (lf 745549)) (node (lf 3277079) (lf 114361557975048) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1026938371845161046) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 1080958476085575724) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 1026926276613275712) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 100064886702104) (lf 7231844335302459260950) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 100064014286872) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 1116991671688036404) (lf 14698537163) (lf 14698537163)) (node (lf 1080995317645164718) (lf 9150666042126304673878) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14027071633) (lf 98965375107124) (lf 7674611234566125731872) (lf 14027071633)) (node (lf 62126769446959) (lf 8486276978811053899804) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 1116992771199696950) (lf 14430134419) (lf 14430134419)) (node (lf 17181802684) (lf 882787994900283400) (lf 17181802684) (lf 17181802684))) (node (node (lf 87421711769747) (lf 105558217064459) (lf 101166479114282) (lf 87421711769747)) (node (lf 135801968320663) (lf 9150548916650155622428) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 1117015860944044090) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326241) (lf 114356189265928) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 119855223881739) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570601027) (lf 1026915279751938092) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798918) (lf 1035945568885194824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 909828289194442764) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 6051225691885624573972) (lf 548899)) (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 9150593961442522431532) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498697) (lf 1117024657037197384) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 8455913483) (lf 882787997316579350) (lf 95118293049477)) (node (lf 26941055131661) (lf 5100863512) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8486511179185817124916) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731607728) (lf 1035951068054077536) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220629) (lf 864791193341919286) (lf 999887085186564128) (lf 1220629)) (node (lf 132504104607889) (lf 8264961085922410414108) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577650887) (lf 9150666024534118629430) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 891800691847462920) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 117657073008712) (lf 999907981276201030) (lf 103914654638235)) (node (lf 12953559221) (lf 1116978477951549468) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 963875879145537600) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 6272568601973985820684) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3359091) (lf 6272631656766815633428) (lf 1597603)) (node (lf 125906229436579) (lf 981870486713761816) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 8264961099116549947444) (lf 127008023044291) (lf 127008023044291)) (node (lf 130857723248842) (lf 1080987063388209228) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302673) (lf 1035913685262712860) (lf 828753601236353050) (lf 1302673)) (node (lf 130304007577741) (lf 1008923970718318616) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 963870381587251254) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 693631310173929480) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1116992771199516683) (lf 7674737337554715590692) (lf 30238650343447)) (node (lf 169328347856932) (lf 864776895462899740) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 125351037042746) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 882798990016725000) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 125353654517836) (lf 936857581124190278) (lf 270367)) (node (lf 3959873567) (lf 8043600165833586163756) (lf 3959873567) (lf 3959873567)) (node (lf 15369789635) (lf 8412697187890150195264) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 6272613637970259607564) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 7453376399873705295892) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 1008905279020367896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291535) (lf 8855419057754612645974) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473613) (lf 94563100622859) (lf 7674737332057157451802) (lf 3288473613)) (node (lf 7449468971) (lf 131949851967512) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 100060658991158) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161192) (lf 882786895388639240) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13745439023113) (lf 125351036928011) (lf 8191246172719034187814) (lf 13745439023113)) (node (lf 846777897163456660) (lf 85770363273244) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 630813) (lf 1035945568885194810) (lf 630813) (lf 630813)) (node (lf 3490073) (lf 936856480001851400) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732825) (lf 1080981565829988363) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695665) (lf 864785691555921964) (lf 141300197695665) (lf 141300197695665)) (node (lf 129757741859012) (lf 1116998269160849472) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424585) (lf 6494019602851450667020) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205143287027277830) (lf 105562176487448) (lf 720658410730946582) (lf 9740205143287027277830)) (node (lf 11812520100) (lf 117653516009496) (lf 11812520100) (lf 11812520100)) (node (lf 44535388921869) (lf 1008905279020564532) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 8486511200076538052698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 98961147199499) (lf 7674638256163890004000) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 810733698726395932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728661) (lf 963870384271835190) (lf 1728661) (lf 1728661)) (node (lf 17249018097) (lf 999881586956746760) (lf 17249018097) (lf 17249018097))) (node (node (lf 711654513434574986) (lf 981890281211904064) (lf 8191291210914331230250) (lf 711654513434574986)) (node (lf 9076626847213796245654) (lf 8855419025868775440412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 1117018059967332410) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 1035951068658057312) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 963864884029259820) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1008926169741606984) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195229) (lf 882782499758440460) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 7305604288900155785236) (lf 1204357)) (node (lf 15235113123) (lf 126452293746699) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 9150611975841031946284) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642341) (lf 1026938369496236108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774704907479523466) (lf 819740903148535836) (lf 936831192845123606) (lf 774704907479523466)) (node (lf 1351106279510458380) (lf 126450682888216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 8486529193584326639668) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8855473108646722584676) (lf 811091) (lf 811091))) (node (node (lf 29138736029701) (lf 100064886882358) (lf 6494019616045590200356) (lf 29138736029701)) (node (lf 3959857203) (lf 864776894657544220) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 105558217064506) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 765702099425329160) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 131950455947336) (lf 999913478834339920) (lf 88521223348365)) (node (lf 12685058205) (lf 810742496027377708) (lf 12685058205) (lf 12685058205)) (node (lf 123710025113761) (lf 1035933474257207360) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 5903651734897633214476) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 7305658332095684329492) (lf 1409359877)) (node (lf 12148056197) (lf 810742494416699416) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 98960878813236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857051963562) (lf 1080989262411497548) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 7674611231267590848538) (lf 1433739)) (node (lf 8707709976289488486564) (lf 1117012562409111576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 1035927976698921014) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 792710503452475400) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 105557411708939) (lf 828755801064947750) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 8412580074508629049372) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610245001371) (lf 8456306746) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 999892582073188360) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 131950724382796) (lf 936859780147445834) (lf 6375596059)) (node (lf 8523276335) (lf 864785690750566444) (lf 8523276335) (lf 8523276335)) (node (lf 15504007331) (lf 981890280339488832) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7674566187574735667212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 117656804573195) (lf 909808495569223700) (lf 188423)) (node (lf 15503515811) (lf 98964502642712) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077006856) (lf 9150449850652492824628) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 110621361578709332299202606) (lf 8855446079352376918102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 8781587012478017601562) (lf 5435957257)) (node (lf 11879702699) (lf 774704901707366428) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1080963973643829302) (lf 6107619411) (lf 6107619411)) (node (lf 17249018103) (lf 999880487445102600) (lf 17249018103) (lf 17249018103))) (node (node (lf 1261021641035644936) (lf 131950724382778) (lf 999890383721447462) (lf 1261021641035644936)) (node (lf 65424633159703) (lf 1035913683047907356) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 1026940568519524410) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 936857579513495560) (lf 3277083) (lf 3277083))) (node (node (lf 35736342700049) (lf 117657073336406) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620096901296) (lf 8412580083304722071596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 129757741613220) (lf 125351037075528) (lf 129757741613220) (lf 129757741613220)) (node (lf 3195211) (lf 8191120057635816423436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 9060319256) (lf 828753600967917590) (lf 352267)) (node (lf 1400875) (lf 126450682773528) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1116991671688069172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 8855464095949909688410) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5570224147) (lf 1008905279020367883) (lf 891813892027105312) (lf 5570224147)) (node (lf 132503030849709) (lf 7896017197248293535772) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 8855419040162426601526) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 747682203089190920) (lf 17248952513) (lf 17248952513))) (node (node (lf 981871590588432522) (lf 1035933474257109003) (lf 7674737344151785357360) (lf 981871590588432522)) (node (lf 12416639157) (lf 8486511165991677591580) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708973774) (lf 126452293746746) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079196) (lf 1117015860944044043) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 1035922479140929580) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1026943867054456904) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 8781541968785162420236) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 6272568606372032331796) (lf 548869)) (node (lf 2885984291) (lf 1035953267681312868) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 963864886713696300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 1035953265466703944) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 125353386082328) (lf 891813891356016662) (lf 1663115)) (node (lf 10994520702000933650442) (lf 105558217064472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 9150548929844295155764) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 1080983765792981082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1116991672695062580) (lf 7305793446681575456800) (lf 14161191059)) (node (lf 11879686289) (lf 8855247889082935050268) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 8855446061760190873654) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 936833390257324040) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 105561572507659) (lf 909834889216999492) (lf 18143888187405)) (node (lf 12953526453) (lf 8855464061865049227292) (lf 12953526453) (lf 12953526453)) (node (lf 1004422578034032798) (lf 981890277923422272) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3342703) (lf 6272613642368306118676) (lf 1335431)) (node (lf 55528894341157) (lf 136348771008632) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1080958477025542188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960227) (lf 1026940568519524428) (lf 16040960227) (lf 16040960227))) (node (node (lf 385035) (lf 85770967253020) (lf 828750302701420570) (lf 385035)) (node (lf 103915460059301) (lf 123151745384472) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 9150620987438333214772) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1117018060370149476) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 1008906381418037302) (lf 7305703376888051138596) (lf 99516339626117)) (node (lf 12148170915) (lf 1008892084880883740) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 1035933474257109050) (lf 1843415) (lf 1843415)) (node (lf 3178765) (lf 882796790993436680) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 117656804573260) (lf 130854232637544) (lf 846764701413228692)) (node (lf 4362559519) (lf 8855247897879028072492) (lf 4362559519) (lf 4362559519)) (node (lf 1859683) (lf 8265105220901695832128) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 828747003226963980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7674611227969055965204) (lf 4630618117)) (node (lf 125906229436549) (lf 1080958476085461016) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1080962874132086836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 126452293746764) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 810742494416699403) (lf 882806692369694746) (lf 1433759)) (node (lf 1433647) (lf 1117015860944044056) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 7896071254737473241142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 675621309442588680) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782210711) (lf 5100748811) (lf 909828290939273254) (lf 118209782210711)) (node (lf 103916265447573) (lf 85767007830044) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410617757850) (lf 126450682921018) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162391) (lf 107764488110088) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 8456339467) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1008900880973905964) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 8486529200181396406336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 738667311682322444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 94567328481304) (lf 828747003898052630) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1026920777309929496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1026919677798449204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058031) (lf 1026938371241181270) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 819754091852234763) (lf 7674593220167616217120) (lf 11879456909)) (node (lf 16040452263) (lf 8043555121041219354652) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 1026920777310109750) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 747680004065902600) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 105562176553024) (lf 8781442906086034505770) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 1026943867054456890) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 999910174259494920) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 1080983766665396314) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 94563100852268) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 981902372551442504) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 792710507210866700) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 7674521155976508391444) (lf 548875)) (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 8412724198492798189612) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1080990361923141704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 131950455947288) (lf 101165136936982) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 1035933474257109016) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8855419039062914973748) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837104) (lf 9150612004428334268512) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 100059450884107) (lf 891800694129475616) (lf 12013756563)) (node (lf 12953460881) (lf 819740898920677404) (lf 12953460881) (lf 12953460881)) (node (lf 14967038151) (lf 1026920779055136822) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 792721498568917000) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 117653516124167) (lf 1071964475802632260) (lf 10477894764999764770828)) (node (lf 1116998273120780468) (lf 1035913684658733084) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332689952801) (lf 1080969471201968192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3457393) (lf 7305631310497920057364) (lf 1597579)) (node (lf 12148056227) (lf 85765799510040) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 819754093060210740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878251) (lf 119855223881804) (lf 16040878251) (lf 16040878251))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 6272631660065350516762) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 136347495530520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1116991672091082804) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1117024657439916144) (lf 1728691) (lf 1728691))) (node (node (lf 810733704834072708) (lf 1080963975187660854) (lf 936849888569327652) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 1116978477548388380) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16644833494) (lf 117653516124218) (lf 16644833494) (lf 16644833494)) (node (lf 3293453) (lf 91266444738568) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 123151745384459) (lf 936856481612562500) (lf 1302559)) (node (lf 8523358255) (lf 7084369473998944649260) (lf 8523358255) (lf 8523358255)) (node (lf 6913024067) (lf 9150548936441364922432) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 8191048000041778364428) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 936849887495585812) (lf 11074117765)) (node (lf 56628540137507) (lf 864790088797028376) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874309) (lf 864790089602433076) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897071) (lf 8265123247394833252438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 94561892663303) (lf 999900282681540634) (lf 1187857)) (node (lf 7449485359) (lf 1117019159478976536) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430990) (lf 8486367065097252634678) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577650871) (lf 765693303332175880) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851398) (lf 119856096297018) (lf 1071957877524906022) (lf 963870386419851398)) (node (lf 846777897163571348) (lf 1026906483658915868) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 745501) (lf 981902372551442490) (lf 745501) (lf 745501)) (node (lf 3293463) (lf 122058139484168) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 1026938372113596502) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 1116987273641410604) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603338648727093284) (lf 9150620994035402981440) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293511) (lf 7453232280287582666764) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 9060171800) (lf 7305631311597431685142) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 105557411708952) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 98964502806580) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 1080981566769725526) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 864790088797028363) (lf 8191120068630932701216) (lf 14027202705)) (node (lf 62126769446957) (lf 8855211860285916020764) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 100064014467126) (lf 14698569923) (lf 14698569923)) (node (lf 8523800671) (lf 891795194289242120) (lf 8523800671) (lf 8523800671))) (node (node (lf 120407194837147) (lf 105562445021248) (lf 7674737340853250474026) (lf 120407194837147)) (node (lf 828762948696850582) (lf 8265123215508996046876) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105785658228184424395685918) (lf 123153758814266) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195173) (lf 122052770775048) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 119856096591962) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 1035922479140896812) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 1080981565829988424) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408215) (lf 936849886958714892) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 6272586620770541846548) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1008900882987483180) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 131949851967560) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 9329164312) (lf 7674737329858134196246) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 119852807815192) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8855446060660679245876) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597390000) (lf 9150666047623862812768) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 29138736029715) (lf 100064618414134) (lf 1071944679627227168) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 8412535038512355262492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430036119) (lf 1080963974583681078) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 936836688792256520) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 119856096297032) (lf 108864000032838) (lf 86322065875085)) (node (lf 12953559213) (lf 810742494819418156) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 981890277923455040) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 6493929530858903093260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 6493992585651732906004) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1026906483658555416) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 8855256909476329340980) (lf 127008023109831) (lf 127008023109831)) (node (lf 130857723248810) (lf 1117015860944044108) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 6494019610548032061466) (lf 1433745)) (node (lf 103915460010125) (lf 1035945568885194776) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 981884780365168694) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 720652908340805640) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 1116992772475125814) (lf 891802893152731172) (lf 47830836387863)) (node (lf 169328347856916) (lf 7896071240443822080028) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 126450682888250) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 891806189405683720) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 126450682920971) (lf 8781587036667273412678) (lf 6375612447)) (node (lf 8523309111) (lf 8264961094718503436332) (lf 8523309111) (lf 8523309111)) (node (lf 15369789603) (lf 8486484164185122619456) (lf 15369789603) (lf 15369789603)) (node (lf 3326271) (lf 828750301761896460) (lf 3326271) (lf 3326271)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 7674737328758622568468) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 1026919677798285336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077023300) (lf 8412580087702768582708) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438291503) (lf 981902374967394390) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 963864887317676076) (lf 7674755346455666966554) (lf 5435957261)) (node (lf 385063) (lf 136347898544152) (lf 385063) (lf 385063)) (node (lf 1080987069898670224) (lf 963870381587365942) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161192) (lf 891794094777597960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768329) (lf 125353654517818) (lf 891803992664358950) (lf 18143619768329)) (node (lf 1499191) (lf 981870486714155036) (lf 1499191) (lf 1499191)) (node (lf 1567305452923486236) (lf 1117010363385823290) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3162395) (lf 999906875724562440) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777241) (lf 1117010364392734806) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 7896071249239915102252) (lf 141300197695649) (lf 141300197695649)) (node (lf 129757741858980) (lf 117653516157000) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457353) (lf 828755799320117260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 4832034823) (lf 6272631657866327261206) (lf 1138699)) (node (lf 12349391012) (lf 119852807700504) (lf 12349391012) (lf 12349391012)) (node (lf 42336231399437) (lf 1026919677798481972) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 8855446081551400173658) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 98965375254580) (lf 792721502327144480) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 7084360458003596869660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14161584277) (lf 8265123229802647207990) (lf 14161584277) (lf 14161584277)) (node (lf 17249018081) (lf 82470351585288) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 1008911878707740736) (lf 891813893100847152) (lf 8043492070650799079562)) (node (lf 1107986675685179542) (lf 9150566931048665137180) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025195679) (lf 125352782102586) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 1035951066443415563) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 981879282807177260) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1080983764853276744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162463) (lf 7453376395475658784780) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 7674539170375017906196) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1117024658043895920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1026915281496997932) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 1035945568885194828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774704907278172292) (lf 819740903416971292) (lf 999881587628425238) (lf 774704907278172292)) (node (lf 1351104630041640972) (lf 131948912115736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 8855464075059188760628) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059))) (node (node (lf 10182728842672787832836) (lf 963870384875814966) (lf 7305676355290286866468) (lf 10182728842672787832836)) (node (lf 3557187619) (lf 85766739279900) (lf 3557187619) (lf 3557187619)) (node (lf 122609976533143) (lf 963875879145439290) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 792723697592205320) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 136348502523976) (lf 114361558171728) (lf 103914654638229)) (node (lf 12684992669) (lf 8043591158634331406380) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 1080969471202000960) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 6051225687487578062860) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 8191102047635353419796) (lf 2483101701)) (node (lf 15369412773) (lf 94561892663320) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575865442438) (lf 98961147248692) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974509) (lf 1117018059967332428) (lf 1974509) (lf 1974509))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 8191120065332397817882) (lf 1695883)) (node (lf 8707655931444491223180) (lf 119855223881752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1080963973643714614) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 882782497342062600) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 105562444922938) (lf 765703203097755686) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 8486367050803601473564) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 117653516156986) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 93465468026888) (lf 3178773) (lf 3178773))) (node (node (lf 253975) (lf 136348502523980) (lf 999913473465630800) (lf 253975)) (node (lf 8523276319) (lf 94562832302124) (lf 8523276319) (lf 8523276319)) (node (lf 1859779) (lf 8412724209487914467392) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 8781370831999322030092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 936830093333495828) (lf 319495)) (node (lf 12282355879) (lf 100059450884120) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 864790092957876276) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 1008923972731666518) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 8781650062872800903194) (lf 3288604689)) (node (lf 11879702695) (lf 7084324429206577840156) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1116992771199664182) (lf 5839151171) (lf 5839151171)) (node (lf 141303956299961) (lf 81370839941128) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261025489527668744) (lf 136347495383051) (lf 8781650069469870669862) (lf 1261025489527668744)) (node (lf 11437512780695877238806) (lf 1080949679992700956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 1035947767908483130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 999907975236206600) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 1008926169741606923) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620096901280) (lf 8486367059599694495788) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1892455) (lf 126450682921032) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 765688909446594572) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 117656804573208) (lf 6494019608349008805910) (lf 614411)) (node (lf 25841543503907) (lf 131948912001048) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436448781) (lf 98964502839348) (lf 5436448781) (lf 5436448781)) (node (lf 132507192107217) (lf 9150612001129799385178) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422773267) (lf 1008905281906409524) (lf 909828290536620064) (lf 3422773267)) (node (lf 12953460911) (lf 8043591149838238384156) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 9150566945342316298294) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248821441) (lf 765696601867108360) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 1080969471201902603) (lf 891809490222497840) (lf 1286173)) (node (lf 136901614297269) (lf 8855446047466539712540) (lf 136901614297269) (lf 136901614297269)) (node (lf 8265145767599913156766) (lf 1117024657037197370) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 1117015862219309152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 1080958476085723180) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 1035951066443415624) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 909804097522712588) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d12996c675098d4cae1e481e0a65301f494f53278f8e1c6a992c05b00fe1c44982532389fa161a40ac83710294c861f78466a4ef49dc057531f85a2492a98ec7c90fbb212c3ee531b810a0b74066473380b602bc39988490e3601c4002924c861b0c34066527981d607ea2b8c6f10ae11f2e0579279027d1cde05787330e6e212441c871b0f9601bc0038426a62b02bc3998737109220e438d87cb262a109a98cc06505be033298bc45109894c3e0dd807b261d4c560038070a62713f494f531186b6495a987c0f9261b0d6c94f530b80760242984c0db091e4bca982c48700b60fbc982530780b64c162258428a607036c24a85e525e54c063f284c6a54f0b4495352ff8b42134239ec73d015d4bf637883c4a5f702bc39988490e3601c297cc05b02ae04fa97bc58f23f54bd638f87e8a5e71134385c05b0e154b0e0ab92c2a5e31ccc0575247a48e0be2977c6f1079214dc6de524da49a094a96bd2d7015d4bb609584fa906f213441b86a2a5d70edc69052e380b64b8a974c39107814b9e38f8790a5cb036403ac05b00e94b8e01f806ca5c3055c06c82cb24ad4b7e02d9244a5bb016c020845300dd4b6e1e482f8a5b3163c264525780b64a043ff877904a200440029256a503016c391874f250149de93b82569a0334041d48cb6a5af1ce43d9c8230f654b563a5875aa4bf005c057925f0e0d1e163ff8784a5a7032c26b52d180c6073c289814a8ebf06ec03d875ea59f083c16047d18f721f423afc3c102ca1ed43ff875e8ee31dc405747358e6a02ba930c391015e49840b251fb815e13248fd8732a59b0b8434652bda57a0f2a965d2a303c14b2602d80d1011a01bc963c71f0e554b1607c813c85070e4414147a9909a1ea2961c05b01b206cc0f0813d0e961da2960c8230f054afe3f587b90e611cbe3c287ff0e5d4af641f87bca5771ffc387525ba4b6079242bc6b50dad20fe420883e8e771cec05747f18fe2201442b5217863a0cda3bec77d242e0bd295cd23906694ade18e8334a56b1e843e0884723a54ace3d087c1108e1b62958c61323c549b6072926ca55f128406652ad895a160a913c0b50176489a3bfc0af24be1dfa955c8490ef94aa610485e904b14a9e057927724954a9641c8774a5471da438fc8390e3d4a6602f9298a543055c0f0529f80ba02bc93c8142a53b1e3417c529ba4721b5a3c7c77f0f1e0bda94cc03d00d94a5e18e923ba4761b5a394c84b0e51026e040809aa52b1dcc949c84b0efd49de93b8774a52307d41f252898102013c04dc0e9013549ce02f92888ee31ccc42487268e272bb4582822717091c463e880af0e261cf2382c7710ef21c14388871b0f9e49ca947c737015d1c2e05787330e6e1c14385871b0f9649ce9398070a51b20e43e5528b8ef21ffc3e752898412094a943c3ef0a0210ba942c0ed0b4207fa941c0f924e94a060368003027949fe04682f50e521e3e425878ea4fb021c93dc49b019949d693a80ae8e9720e43a552798e9649de41c8736a4eb1ce4906813c8f2b1c443ca5273800e10a2938c04f24df020404d526d81020674913474790921d1a922c06d015e491438d526b90461d72934c0810131494e9298770a4cf06e409e526590921dc23acc84b0eb11f1e42487c6a4c702bc930c75924bf212c39a525d8eca078a92dc0af248a1d920bcc08302f1496608081488e9b1d344118776a4af04f403692558e8e494e424871aa4a31d9c4258740a49f1c443bc524d8ef202bc388873a82fb020c0be524b841209420bec10902f9492617a80af248f1e34922c8490e65490e1fb85d4a44f013404b482f870a1b9238ac715105d47668ec86d4a43b08fc90e47a7810605f210cd2270f4d085e10b82190d61213e20d85a70c1d1c6638c884ea4831adc30d86d4a47f0c7491ec6d924770cdc91cc83d0f3321343cc47ed8fda1c6638c883b0db148de36084230a0d48d6192834ea46713e40d2523181961612917c115066d48b637a86e4a4571ad436c5229a41200da3d1c8510f45489e4288796a44b0c6c19b47558222043c35847178e2e1d523cdc8510fd90c56420879a86070c5418180cca44704e4284482985e607741e544d98de619e442788511051133e26780b909b1488610782a7051d146e28f851b0225487e1a18105025d47de1fe91f6a43b0e1c90dc3950699390e90d8e430c2218747224e439c92184c721521b9c7e38f430b8e3aa43335146a5861d1a91485e424878c8f5b21243d65215872e1bb2909c0b9019207ea908c06708761b2c21c520f8f9a4836411874ca41702fc0628036a413084410986b0a40f019c2518438a40b1b1c2be52038d1a1a5c17084ad01991fde0e4857e840321243fb41fd840202d40fe5201893e135a8ffc0eb062d47f626287c723f721243f251f985c219b28fbc087094611c22cdc59b0dd947d611f85dca3df021c1fb91eea3e712742c0c06707ea10ea2bec581019215f28f8c1c90b3a127c2c151ef893611c28f6c49d087147ae1238235006d47a61cf86eca3cf0e6437651e5842a0a3a8f1c6d70b96478641e8809909a20228efc6af0d4e072c1b951dd8c0247328edc1070222069a8ecc83b23af214442751d58d721b628e9c6bb0db1474627284e7006d473e177867ca39b08541718266a39712ec8e251c985de0a6a8e3c4bd098238da8e2c42308ad) (ReplayFast.packedGroup 6 0x111c21493e9a64e01ba2bcc57927cf13a42a053e5839604240ba53e38ce2178432c53e1821e05d29efc3c9036a4b2a9eec1bf06b604f22b9c4e90ae615029bdc3f50a3e4dea9edc0d7008e11f404853858c824e123c7c293040e1e3a9ecc05124dd4f3628b814d279a47b29ebd3810cd94d362e0934c8bef17dc2fe86b0a7ab138c2a353d384120b441c882870f024a941ad931ea5b74b6c93953d1a78e1dca9e7c30524dd4f361b18369080310041ff86b0a7971f44213526180fa0b4c93053c9873a0d323bfc07d05a60e443bf53c7a5260a1a9e2d25304a54b161ad92c50e9a09429e1c3d907a21bb29e0c49d08754efe28b814ca77b494c12853bb8d4a1b929dcc32506994ede2548440a76b122c40253b387ea145c8f653b1879a1bb29d7c3b715254eb601d845108fa01bc9d5d2c7011d4ea60e78148a74f006493453a58b6617529c4d2a52711491e03192468d17031c0fc46898d161a2437645cd8b5217329d1c0d1007601b29d0c2d5251d4e7e06584d0a73b0e44169875725564e640088286a737039c02782b124dd4e661c881bb02c94e5e1cf864705854e5633693938b7218ea9c8c3e9084d4e3e33180cca71b1ee43bd538b829600cc21c538986ae4c7a9c3c2cb0bc619cc32c53858b6618ea9c1c7430e554e062dc860aa6ff18fc31d537da546078a9bdc4a908714cce06f818700864cca7ffc47d011d3fde7fb85e51ffd4cce14a9332a6f316cc3585377830a047a9bac49d09a10ae615c82b70dd94dce01a8418a6e314040a1525d900a4972980c80526014dbe0188248a5ab04fc96a8166a6db144c0a7536b87ea11029b4c54b02cd4d9e9048248a6cb1c7c03845818956160294cd299007a1d021f6c3ed0b914d8e1f48428a6c316a48f142bf8956033215dc2bf0dd60aea9afc64305791e3e164878f05094d76072926ea6b700c4085834f04914d6698f874d24cd4d5e38f806ca6ab06c40c0803d25954d4e026809ea68300f43a0806ca673190c1605333811a1cbc142477d80fa0a4c103877ca64b4954036532187f60fe43585317837a2012987c04f057249ba985c06d24aa499a93fc0d5008a0a6493f530981da1342983d2f102954c0e2a6808ea5f3055c9334099809a0262978c6cf06e14b8628b8438a5b71dcc9498391050d0dde952825086df0dbc3548376a5174a2c214477d85921df293fc07924fd4b6603c9332a49b017c926527780be49da964c07f26114aa61659302a50f123c992470580c21c123aec2d30eb91dd602f8774850701f4141485181ba4c5a426c48b25b1212e16692da909301fc9904571893215c2420c2d7261d20e603092a8906b1244943483180f24b22413c1b3268120960339338904706cc97c481d83664b8240dc489260d206603c930a80e3016c038406d80b601b2039c05b00e501be02d806e82cb01ec0b2425180be0942048c07901210a1603e828482cf01ec0b3416b80f605aa215c061085510a60308428811b01e4046446580fe1192213c061084d10be030842e885b0184216416980f605a212ac05f04a9096602f825884af017c12b414380ba050a09fc05d027d050602e8140827b017409e446380fe118a047c079011d0a1e03e828688cf01fc23348179082205a3eac8410fa9202e420880a8fc721343f14787909a1e1a3b1c84d0ec51c2641c87088e8720e43a1480590924bc2381c8490e051f6e424881c8f8321243ed47bf8f821efa3d0c7c10f41200e40288028fb320143ec4813906220623ebc8310fad2036418880c8d472144351480190a2204a3dcc7b9104d1ffe3dc88008fd71ee43f547c58f721f123fec7ff10491fd63ff881a8fe7208c3fe476b90461daa387c84b0e1d1c1e42587068f87212c3e1476f90961dba351c8350d45155e3f985568e1f1fd42ab40178e1e005a386c70d002d1c2638480168e0f1c1c00b47038e06005a965c0d900b64b2a9a8c39103760b4c1e0531f80be4c7a933c0f900ba499a9a7c1b1269d487e029921ea443021491051ed80ce47b2238c08708e1027e040809ea3bb01948ee426780ca099a147c085051d479604291e48877019c21d414980c605220a7c063029d05460318150812f020404b409d810202720a6c0630299052e031814a82ef020c0bb4175810605d20bdc08302f510f6033843c887f019c21f443980ce10e2903c3fd240d473603291cc8133067404c477d8efa0a123a0c71d10961d0408f52cba59601b292cc06324b14d3e03d80f7030205929a6c5bf006d4d2e14f879d0f1720c43c55349809a49a294cc0db25314d1e03181c702914d1616680df07920bd23aec07d03760e443ae8164a58b06ec02f835b2589026604080e501314b5e2b3856525ae0f129a1c5a109ad4ba60e4859903f54b062d081fca57716640fe444180ce11023aec75d050d1bbe37786d8a497160c2c287b589d2151a3aed2c10eb91ec63ff87b487c70b5c02f81bb25d20f8c925477585ae06ec1c8924b078a0f8e3ba88390f610f6e1f186e907b51f863dc87e08eaf21243ab4779802e4aec3bc534181ea054c09e533f8106073499b5247838e03323bfc77f050d02be0578675248d4cf606a924884a7017c129533b8b4207ea39cc739015d4ce6077849d01994cde0779335893e0332999c77101212c2e58583ad16394cc617f80cca65f0c0406647459046)) (q (ReplayFast.packedGroup 6 0x154c47493d51192152c45548c9a7aa0204041839903560454095854b13c623ea44dc63b0c7a18fc33648998cc21a3a434c83d0f32485a433c38d297e21a44698fd5119a4f5446c88671f3a152c46d4867870e23244338323113622627eac3051fa93f6e2aa854f13593f561cb8f9f8102021499c495d8b9623b6406879c91a721a41c694bf0102021448888d30d763f044ae88ed107a1b5c30e830512ae08ec15d48ed90d2234c1c694bf12223e7c451879911d93f061cb8081010a0c2ca6048ed870e21cc4768fb58636046c19b4f9fa98e08847cf8115069223b418d92b506713e7e1cb886d8102020c0d54869871a52fc434886d12213e761cc808101065322436c38710e623b418d886d1146226e08d92b5066d21b6476831b0102020c1cc91d3107a1e64803833690d30e34a5f94b701020214041838710d20e64a5783d303ea21b47c8889b1f3d3e4649388e9a7aa152c490489b870e0e64a5783d310da02f4043808100ee0214016889b11d23e4414c8f9506b63f227c8d07f06b644ea474c2670bbe06ec1d983b711d23f6c7ca8fd51fbe3aec02e92c901b63f643008fe10ce62312474c5df0532011483f8f3322ca458c02e80d127fa458430091672816231438d862300e12316249865d0ffa1cea44dc387073252bc1e9886d078e02f40438081010a00b444d911920ee3f04890911d03760ecc133805d01aa448c2ef8f1d2592447c30091250ce6502c94e489b810e0214148801b005a2312436c3911f3921a61c38291296e021c00d8085005a21a41e9889b10da0e447c8486d87a600ac00d812f010202147da88e910da046c7be891d811624727dac02b003604bc040808501063e7c0b194cb200a3df414c8fb4a00b4f54440811b11f53ed6802903506b609ac81c4f9f9f46419485b835b053242cc13590ae9137226c44f4f9d8522021c00d8085005a3e4681390b1118b4e14124489b876e2312434c387071a52fc043808510d2227c44d93851166089c95a92b693c74ad490b48698056006c1c3812f052252dc0438081010a00b40418fb513c6405480c8f911f3a054c43493850492222c1138f9e93c70e1c0b193d511f6058c015801b025e0a440438081010a00b44409385023609244f18227204a060c7bc5019852a0a5c0c390a504de428280ac08101063dd414a8297203209bc80a54cb810202147ea8185208152f641e8799256d409e0408083052e0a4c7d24fb5810a52f47da8183030a409a7dad4bd010202147be81811f6953260fa81a8a23341dc1ad9118a00f04540d55005a00e0e4480254bfa97e25829eac08701064f52858c081010a020c7cf90af052a42c2a5fd4bf126d531e1cc8081010a020c15d83d30351531618282baa9730e6ca5c54c38e2a19e2a60c647058152fe1db8a26a97b020404280831f46428c0c39016a97752ec49d83a9122952ee1d18989876e26229fec48f27f952e611b82c2a96f02ec0158148a96b021c04187b4a96700ec03792c7103152c64ba854d12dd52be0408083035152b60c381811f5951161cb9444a95715744a747118e22109aa54d2550279529e10d821d0d61529603e82c90e75528e04d839f24d14c7698e8466a94316642c2549f81f21f2aa4ec07f09222012a4dc2d703864a3aa4cc04d292f039c152926ea92b150c8f7549381d652460e480cca91f12ac21f548d85ba0a8ca45c20f051d52268e894629c1f188430e8e0ea90f185c30d86131c1152163268e14a90718742e791e1a3c21b5aa40c47508e63e0aa3fc67b28fb1c5442153e9a7d2109aa3dc4710c7951e607680e51f1151de244844b27f210b2a3ac03b08ea023aa39c53708c551c63008266a8df06e407c8164a8db4d5c395546b81ea03e47ba5469821e1e9aa33c7070e391f2e02e87caa8cb015c01b54638b761b3435854618592081c1498284a8bf125c2f08428a8bb143ca2dc4a9087d50e62519438a8b34044287900ca8af0c941ce834ea8ab0ad4a29c0e724dd51462cc8542a89f0c543de544d895a47e2a25c5a90b9551262f794479002201aa22c30507c9510e11b834ca8831be4376543f89d2150a50cc10302e922de1729220861b0c3445b852d143150f631f86eca87703a426a543987fa10eaa09c6f50dd92876322869693ef1e8419a49b78d5a176a4acc83d245522de45b89b69207138c27d48b7943a20f4a0989f70f52155445b890312b150de3678524a86b1b3c1b954338dfa0c44347543186220f6aa17c395047e0d52a16c6fb0dd928769158a1ca8570c941a8497d872a0d3a496c5b30c69240e50e807b00fa0e4c1db831d125a0ea4481897d06f60e7437f942983ea0f7aa13c6eb0dd21a32a12c83d0db1508e37e86eca84316dc2da8036a83f138c2a0430da82627da17ec2fd061950762d281ed83e607b4066541b82560d4a14ec2ef0539506611f834ca82f16cc2eb5415863a0e4aa09c551136d504618283dca81f127c26680cca81b017c3e7928d249e4a3c0068252a81701fc2498804a813020407280cca80f0fd421c4815902a17baa02c0e928070144934540187220f129ffc7290f914ff61f7844d27f710a49fcd32700e1460e1669182a66b07240769334a7ef01742808835241e050a9fac18701194fce16683c907814fc602080db08a601c29f7c5b90c694fb616683c90e761ec41e053eb8082) (q (ReplayFast.packedGroup 6 0x46baa9cd51f29f6508aa97c4f90c1b26e406280b30c1a1134268905eaa571e6419d460d9372031405980672a55182630686a50c1154ae2689056aa3f030405981fea10b42140ab90faa30b46142298447232d46168c2844d23195476007842eaa33068c04b53a78d1209e24dcc0672a5626e47a495192a3a54ac03389b91e92018c84381552a3d4e0e05993a6a157061c9c14fab9f5642ac0c28fba9f57061c0c08faaa2a31a8434d8506937326e4869c8750a5d26e6a9784512a5612d425d84c30982019c03184fd2a3e54e44dc84f92126055c88349b9818202cc033806500c600a400c81fb29f607fc0c883d71372106484991511082434a4dcc6ed0c8a26e2a9cd51f2a5e1154a95806700c654e40aa909aaa7354aca9784552a6f019c82d545982b2055ca2c553580ce018c8378155205d54ce36594deaa631ad4379552f80ce54ac0328f2900c63bbc25a84c310ea0304059852f09fa164478a81fb037e0d6c16b88411e06064c0c88ec11dae01e407a929eaa5b0814a6b552b898254ac25d89b8aa57112422584431eb213e476f9525018202cca9686fd03fe54aaa96c4490896110c7ac95292a4a13e476f86ed29f654aea8681532a4154a601480190c8a1062a4fc1b9293d549e1a38399071d54263cc83349df716a42e4486990d21b6a765ceb71d963ac40c18ec89d6f542475b81851df554260c381811d6953c611385cea707023c9c1811e90eb14a443a54e980ce3d242248f50a22b019c839cedf08923b5a43ac875222a41cca748139122e0e14a7654e9a22a2642839d115018253c405981ff29d2031406080630b0a41ca9fdc015000a4fea88ac0c1222a03142c29508aa4b019c0318ef708923bbaa86c0671e36112478a54f1871a543437c94f110f1548e32285d4aa43220ca8fc4bb10f954160319504aa3b13e4826551b883213ea098c1350262497aa8cc44b08a24612a8bc71b0f8e109aa8ad3ff011d5436a8683838d920e0c466550d8df254341c694f0aa13019ca8991b908aa3d7aa78d1150dca5424a789513889611247b7550f88964652a86c9172a1a543aa88c6490dd9543e0319025071a5424846550d827226443639024a7d70fa49f549f793ee512aa85d2e705ed542606280c10d8e161288ac0c5018253bc88a5505aa06541476980632a0f054c775550580c63c44a81d50302ae05648055503a05605548354ecf80c63b1c0328ecd018603040128027078e0e5c1cc828f02ea3b3c764835b07c5540612c874d028553fe77981531db553d60aa908aa22b030405994ff29e621d4a7f8529222a53e47b55115a22a0e34a7a511580ce055c88a910d089a264409c8385122d53fea7c919ca9fb055c88154fb818202cc0ff839903f553e606294f781661342a7ac06700c6427c84c9073089a53a28e1c0631dea470c78c54f3871a07fa8e1c1531db946ee7a7908d02aa41428afd1bb22ba45542f0915ea377470c8dc85e32375470e2f285e9238553c6033919490eb224c43a94ed10d621be1db886ea9df14a42c254ed80ca018c1b7487591261b84812838510ea0eb443554eb8aa221f2a74c99910f2077c4b354e782ae056480754e5a9be221aa71c06700c6421c7a4815721f953864468879084621fa4dbc649048a26dc1a654df80ce0194a6ec5b10c15536e39087cd0896109c003806ea9b318c43198604a7e706d49f954d785964932382c70504a553560878105034d534e0e594d18a2e052aa67c2d904a5533626294cba6ca1fa2a64d20b0875531e255843aa98b19a42dc8604a78b0fdc238539381ee06140b35339859e0354947453b8a761e9a97ec53702d54b560e182db25f94ad60dc80f902854a7602e81c10e75485620286b08d2b0b4412c46918d221b9c34a451d821a14740a85167832e28628b1c1bf028544ee0dc80f90302054c96a5125882e014c2ed511d8332286288cc063029600ac06650b3907a20242e450a58d6e1b52850c4e121031b3c35850658dfe485219cc69f067140e6274854128721492813c40f0c421722812c38d119922de2d99385116e18d280cc5b10ba94056194812506a5401e028809ea00b021c04293929fc30f747eac2e90cf53e467929143088e4512405c80b105927fe36288cc93ef27dc40849e381020214a624927924e058a4e5c081010a192412282c2924f02040428305046e0aea451c23706a9058e0b189cb12a63e74451854f124d27769e280709397152c493d3d5129d23068b68ff3052a45ea44bc79b0a11058e44b852d02c522ae05f80bd010e021435286c51135058e44b8f9d1156219c47088c10102020c4e1808b27aa058c4f448979156225c469416382c63e9a469c9ff27aa152c4f4489790ce225c05f80bb010a020c9ea85290afe433c1c8916a912f021c04185590a8a219c37c889711a61b92490c4bd0cf1234e36389c9139615744ee4897912e156446988c9810e020c2a24897919213f443394b7017e02ec2c28896923b1b143724897810a020c86783b70722225c09c908091a7234c4f0855f13dd234e2ad85671409233637c86e491933e4443388d31f3a227c0b188c91199234e9ea892091930204041891d1f4d22ae46488d3115623a69ea8fda91574f54454c8ab0a9a22a2469cf9d11a6249a46dc6450dd9234e35d8f9d0732020404181ab022a04ac91f88fe9193) (ReplayFast.packedGroup 6 0x5fc0cc9527051e3c0c1ab8f3701f20b4410482510ee61ca4383840b011d03f631f951881f70fcc09d80fd03a63b3c2c4855900ce01940d186e70b4a14b429380fb056e179428089d113ae1824311867f20b103ee07e81a30ab2074c37385a501f6077637380c5016646ac26940fb827603ec76241a381fa0fcc09d8ecf03461bb42cf88d70a02077246bc0631dda110c779424f889253920eec52707e604ec07e8ecf03461bb437d86ff0dc627644eb89710d6a1b64421871513a6188c42e80fd092a06dc02c89a7097a21fc33c81dd06b103ee29683f302763d64069807901fa0fcc09d8ecf036e0adc280849500b20fa402388d704de3d14165873d01f61f4412748d78886068c06280b300ca3db4aa68274856f018c77684451ded068e24a81b700c6068c15b8ef6834717942228ed5068e558c79a81a3073214b403e82d11d7e0e3c0699550856f1404061802711f20adc76f8ec504de552c2938f45051e235c14a8f3e856f0adc4f88ede91f314043758edf1e4617741a3954b0a4e3c9c47c822713993c9e29388d69d9f04ec1f9806700ca3ca479384451e5d04ee03380651d9e424c2299157212601042298ecf01fa03040338063027654dca7b85890b42167caae80d9036e558482690870dda557cab1839b223a27c43b790c903063faaab1c025003204baaafc06300ce421c06c955eaac303642cf858900ce018c012801920b6426c3768347025e557e0bf876eaabb019c88754f7818a53dca9b553f8332150aa9bd09308a61144767953ea35b0d6c40e476f82ae0d269be806c855750b4a9c413ba126114c767876f2a6e04ec104820500ce00640139171226e0aac1a4864104911dbe1f98067230908ae38d806c8277424c020845308a23b3c07e806700c601640128019213646d40e094f9220e162488780d902ae2164036871d0e421dbc3b581e302fe04bc293833106920df443f913710d604ec115840d0e0d46a614c8090a20f1684a7c50939d9e0fcc033909313f727ec8d45093a9f2019c1f98ecf00c6424c2d0910702ae46b4443888d8a5a2242443c61b0c461884446888f110e556e3229018a35b0fcc76780672359556642186daaaaf15ac3ff8750aaa30d5c93b51158a4e1342767c44d0896111c07e83f3018a02cc03191af212a134428085a12212055c766c52710fd0fce07e80c50166018caa883f309f23b34225844d2026417c28084d10a4e168443f815720653b36014801909f2106406280b300ca018c7638ecd222a3b7c2808edb0bca54cc26885270a5a167c4e886ed29be16c476786cd0bae08fc1c7555580c606dc0e08ee2849f10bc008824f253d4ec61ea93b0a0b327e429389d287e7019c1f984f920ae019c82c8ed6a71308141285043832649a281ec64d0bd90fceaa880fd29f213e403395330b3e1bb42d08589018202cc031802500323b5c806902f0382055ca51852d07e605d40338ed700c640340ab80d900ca40f4061802702fe0e7c1cc839d03c60a3c1c787692712410aaa9c5e708ad554603384f91da641342269052aa9f3b4c826844b209d553634484d2aa97009400c839b073e04baaa4c2092499551e113833b2a8b23b42e7527385a249caaa0d53b22ad54ce06280b32a52134aa8cc0b3018a134a988c1bf262146e60ba8f02a35702cc00c94a30136434e32386ec88430b2c1028299084127c605980192a31108696c809108421cac952825287e30e5c16241318d764a6c91240fd82620fc403389f101fa16547af8f6f088a13e47ab40fd87e227c486991ab01fa110c8dc4f358186009400c8027068e04bc27c839f051e3cd28dcc4f91eb103f61f889f101fa434a8d5c449088a13e47aa50d393e20fc40338f5d21a6113c27c8f52a1a727c40338f6093e304c4033806500c627c42288453088e434c8d99153212e166488580d902ae06cca9d50d380ce16548dc49f187e204c44f8859509f2019c86991a9089a46ba869c067089627ee22a91ac93eb440422590fc93e3019c4f884f9235527c622684f9236104c609883f113ea434c43a89fb09f214bc4f88f5908865502a97cf51088a3d1a869c44b2a5d27d61f889f521a61154a9750d393ea434ca99553f80ce46d2a99c067235a1144a9f49f5826221d403389fb0a5e3d844f8c61b0c4227d4a9989f0a1a713e41f8460d907a1e6491243f180ce0fc476b860d20ae416622a905a87e7019c80e902f034a0fcc7c2460d82620fc40339059018a030482d859510ea27ec30d862113ea27c4a99858487e3031405983f10896113482f90610b2a13421f9c18310c50fc61f9852729f20fc21f9cedd21a616541f8d1151db50d7629e93c486b317a416c928f251a10bc00983f307e24a7c1ae83590daa1a8c41d4131818a02cc2c489b90c1a04c42688eda8263162430689b90262019c2c49543a9f23d72a72c4451ea9490644886d924821b6c359888d0c425392aa0d4f91ed917ae2d885d682630314059860d09a204c22f3c7d9108904c64dc80fd89f23d542228f6c81f70b2c02c87350e76535c383924f0bd6179c07d80fd04a21a8c098883b0daa2242a9ec7dd0ee554ee16b9310aa5f54bc27c953d088e54eaa9fd4f9236954be229844d2a7d183630689b92a5e54f4229953f80ce13e4a7c91a8aa7b0314059806709a246d2a97c9b9088e1134a97953ba9f2)))) (q (q (ReplayFast.packedGroup 6 0x314059844b089a066406c919f25fe44120ccc0fb007a01b409d844d089603140598067230a467c97f81988347140443f4199834603ec03188590e361d1c38e813b089600f403280592202422c8a48827036603d409f841d083e066438341a3818a02cca9984d10e421dac07d80630b12167c2ca86ed034641ac84681b703c6061c0c08f9910ba419a0d1c0fb10b21c6c3a3813b01ea068c881824d8382140409f41a381f603d438d87470e3a00f409d806500b2208c41381b3083a140420f87072296066612688048277068c09d80fb00c6019c843815501ea0664883919301ba1dbc2cc885a8edf04ec0d1806701f60664031908702aa441c8c980dd01ea1dbc42dd1950382122c0318067210e01948a2805906de0b5c1ad885b24e91dbe09d80fb00c6019c0d1908702aa066488391930ab226e444141a381f604ec0cc910703461dbc0aa876f00ce01944329157236a45fc16580dd26212196033806508aa454c8be82cb01b64c423b7c06700c61dba33fc2ef0795068e0d183d300ce441c33f874193f6114422991b48cff030c0598029003254a418b86490831068e0d183d300ce030c06080b300c6009ca8f81f90b42168c376839f051e09bc3a08455212e44d47fc867f22dd1d060338063213644dc8b88ffb0cff055414b8864896b0304059951f03f2168c159c1a10dd9068e059801924d25154937839f07a61bb42d1951e833304ec07d80670cfe43f40d190f3096a1d04159910f00ce031405984552216066426847418166006493744b580ce018c83780f5022a54d401e8fbb01a212d413790e10e824b8a25ac06702fe12d47d548f9837e54ea25ac025018205d20d1c0fb00ce19fc09d80c1004a23e40bf84b501f604ec33f81a311f3019c031906f01ea0454a9a8065253243923b7d09708aa426a33fc67f096e04ec22a88f901f6036401e876f13b112de2c484b693b3019c031909a92e306cc965467f91f219fc09d80fb00c6019c84b80f502b203649a048f98cfe03ec0608067004a05fc0c088f902ea435247cc0fb02fe04ec22a818700ce4e0c7fd476f83661dba3f6c6b90fda141a446c7290119217e0d980d90edd21760608025033605d233fc67f0366018c03381b721321654a7c467f818a02cc268813b01f6056406c803d0cfe1bbe9ab87688cff162409d80fb02b203640608067004a078c0bf81a3096b05d47d5440b8b3e1bb20d1c17f270504ee03380fb016600647a4813b03463c5425a840b1eba19fc0698ec12946066233fc58900ce018c77781530ddd102e2c4806700c63bbc0d980f502a604fc3a5876901660064070840a896b019c0318eef01f63d2409d81a31e2a06cc07a8153027e1d2c3b494f91eba038425b81e302fe061c25a8ec0896f163c4dc44b581c2019c0318eef036603d40a9813f0e9e1e5490680651e5202cc02c8019012e12d479b885d054a130425b8f4110be0b2c39c44b581c2019c0318eef036603d40a9813f0e961da40328f290182009403e82d10f9612d433f81e290bb02cc00c8097052201940338f29054a3d0416580df05ed0aae0c380d3011d068e03380631dde03d40d195432a3e019c0318eef037e019479483d31e820b2c1ad888d01c60aac94f884100f23c0c0c98ec0855753ec25a84b713f218fc15541a380ce018c77780f50b1216842cc8f5d1ebe14b4293885d13ae068c47c8f411ec2188430d8623139a274482c826f0b6254a42eb48f980ce018c77781c10916019479482cb01c64c320d1c5a10345223603280671e52018c77780c10166009497481f903f63d7c1e985a11e823d74071848b108246e2281c04326ed116608f83f38e861d6a09dc06708b23d7409d80fb00c63bbc7a4802900320fcc09c8153026e3c542d185991ebe122c28186ed111a192420c81a2911b122c03280671e52223416b88f900ca019c79480c300b2009c94792a5263e0a3c79b48f980ce01f403f8f370c563d6a446c0b300ce006406b926f1d81140e03280671e52030c06080b300b2009c1e781f903420e7c760828f00f2035c9538f3687e7019c22c813b00c63bbc44685a30b323d7c281852d00ca019c79480631dde3d2406180c10166009c44883f30dda0f3c0fc839d073e06541c7828f1e060d5c9ac8f3687e7019c47c8f5307e654a444748f98812068a46bc4091205223607d80670276162478a84591eba0384377c06700c63bbc0d980f500ca3ca437781e30ed21d2c9ee46ef8182019c012817f0cff06048dc44598276019c0318eef01f6168478a815300ce16547af84af111a019c7b08887081211643eb889310861bba2f3c04301a642aa205c1e302fe061c9348ec08277019c07d813b1e910fce31186d50bce116a09dc4fd00ce018c77780c1016614bc43a94f91eba04eca798f148277054c2c7888281f7031405980fb09a204ea0eec4e109f504ee1f9813b0347019c07e81dd1ea503f612780fd1eb103ee09d83f300ce03ec0d18f531e2a16840eecf5d089e3d820d1c1a31e2616841278f58834711140d185a11e35068e22280fd88863db207dc13b07e6019c07d952f1e9103ee767813b07e6019c07d8f531dae03f47b041998b3e077437640fd80ce113c7ae859f01fa3b040ee86ed2a9627c207ec067089e3d742cf80631dde030c02c802700f2034c02380fd0dda0d1caa595630a5a) (q (ReplayFast.packedGroup 6 0x3f630980fca07b1af481e50e581ba536a870c079267142ce02f949aa1570374a3b509f83824fda849c2d32801416624b93e29fff0b5c9624ff985924cca7fac0dd250d221e25788868a0703dc2814fbb808a46a2127c44d049d22de37588b69f3706f497e4e0f8c26383a7b7c0d71ffd3da60e494a09eaf035c9d64f4582b24d52141c2d305052136070884c9097037c4254f41891e21222b8c1c30ae120e616a8838906b018441a4831807620c229fc4870a7d12de0e684b69e7f073442e42ab80860aaa79ac1c702953cae08494d29e4f1844a254f2385ce51c2786c0e929453b9e32294169dcb0e1ca17481981a22062496c641125914ee0e6853a93970e6c4e54ee385c647924d5c54b0aa226aa76ac04f04913b3e76289549d9b17a43824ec580f601f4a0a4ec1895a0b940664ebf8952143ca034eb7844e0a7a47ec115067523d647e855111e91cde39b8001001e4fa275ac6ad0c153ace2d986410bad381e0ab953a93f719f4a3e86da93f3036c38249d38d5e0dd24e8d25500dd2736074809c936f0a4c9a24705a7f61c1234ac2090d29269e36086b90d7e3ab2449c6cf0d9a10f2447c61f0c32188c74f488788961d02441c5b10c0921fe308861f0c3a384243ace0b290e381a29dc1110a7521be10282d704a121ae271854290b3073450c48278b7a00da3b7c6b523b21bca38cc3f523d914fe1f5847308c51416088853f0f4d12de252853d0b0512d61cd89b6883b0e7c1acc6fb21a50d26043806306da0dac10b86b1080a00da15bc20d04cd068e2d4944b0c9a51220ccc2cd01c619dc8fd413b83f641940fc40fd8d6e16a485986d681f717a4a67405980b2018c07e813b018a02cc07d819909a23bca0ccc0fd2a4903ee031844b089a53e484e405981fa04ec07d81a300b2111c22681990b3e018c37695332129066622685950b42018c0cc82b7036e427a15bc06320e9066622685a100c641d422681990166018c00c94a31f3506660ac80d9007a16240c3834880b3068c03180fd02760adc205882710b23acc03180fd034604ec15b840b0b42165477a95551dc6162407d80c1004a010c06981871dee1114776805905220e7c9fa81750e4e13cc7708757292a4e4c29b8ef080b303f403180651dce04ec2f284950332030c05980591dca0814a96924d1dd20b649d883170d0e3be202cc0fd00c60194773813b092a066402c826f1dd20b2c39c876b0792079215bd533056d068e03180fd0346549477941a3827603f4031844b089a427207ec13b01fa111c225844d06b246bc88380fb01fa055409d8359022a10740ee81a2883b03ec07e815502761134223803d06b203d42c485952212036420e876e81fb03ec09d8359096a054c07e84af220e21ac2228f12896b0d6409d80fb096a068c08a81dc8347068c29744b586b204ec25a88910a5603f443f85950a023d5c2228f6e896b0d6409d80fb022a019c03288870a4e21fca7085010a0a13ec36a86a70d5620ec30791d70c961bcc449435986b2066409d80fb022a03140598065096e12d40aa886b0e3221bc43a8f0d1e2e179426885270b2a274428091c290eb01948838f2b0bca285c3118a152a5254e4293859913a214047b5486f82aa019c032860910de108443a486f818a02cc43789fb1e2e1a0c26b487582aa1c6406080b300ca00a401280190dda10642d894df0bae1b341a2838f079e0e64786926902ea0d6c75b889c90df167c2d18f168e331b84032852d0a5221d42808719139a21ac30f89d32a5254e41c28f0d06b6247a435cf6d220e3c6a38cc0c501660194a6f84d113a23db42f28f2a896b04ec25a852d0a52068e0d18874896b12dc1ac806700c613cc25a88830a5e490442288030b26156429286cf10d621bc44944b7896e03ec0a994ea896f03ec0a9888301f6054c25ac13b00ce0194293852d1d9a538444885010a0a1824325889306ef1c643794359833204ec07d8029003212bc1ac8153096e220c20c852710fa14b4a7084bd0b62223ca9486fb0d2e537c2eb93b10dda1b341a2838e86b304ec224844b03320d641bb950d016600a400c94fb13f61064376864924de3b121bbc359027627e409d8449089600a400c84191d8a02cc00c938324de07d432484b486b304ec22580fb0332010c1ac83770a4e54342cc844908963da4a8984750a02269a1bbc029003227e4a8f94fb13f60f4c37695210832035c224844b00ca01642e98f2f1ed23d14791847506ed27e6225950c86b310841ac813b0332112c4fc86ed2a1a27ee1eb951e93f3112ca7d950c884300a400c864108310d6609d80d700f21124244844b018a019402c80290b12149c296950d1e5e1664a8981c10a02275c1ac8f7108e214c4318856b1e7e1fcc168873886ef081416591a908421cac09a8376831306240f149f1a49e094a4ecc595137314c42bf48658cc2182242ec53d02ed216e0d980df0f95216603d807900fa030c0608025004e209c75a8ebb051e0e7c0ba482781660064a51476f836603d43b7874b0ed2078c0c38ff4883b036420e93250edf09348d8419981f604540cc95050276018c3b78eeb0896441ca7a476f833203ec0aa81152a0a441c413419983321dbc413d4e91e991dbe06280b309a2149c03181991dd604ec43f85010b2a3d3a20ed533018a02cc00c84d109a6528ca1641998276) (ReplayFast.packedGroup 6 0x59260959646ac4f589cad04cd19a520edc6685647a02a0d4c1938036ac8b04ac1aa56438d9e13b419686b0a46f13742b39236ac831abc1b84cb587520eb465a563f897a4712b1ec3a315052ace5598abb0ace2ad2b1dcabf2c73156c55c473780c21cdab1bc3ad07523302b1ac147286d58ce70b84bb1c9558c6364962aac5f041408386b0ac5b02e406481feac570cb41b8562983921612b13c1c9034d589618e831b1971588e0ff81a4ac4316cc8c2c6432309587ea5e88568eff08243bf561d89e2150ab0dc6b71cd556d636b88572b6930b661683b7187558663219064aa87089caa156178d96181aaa2d5450669585635a86b91cdd584e35a86bb1a2d5846309861d194954261139508ac1f03a49ec4abd957a1534557560d9842089c653560b87ea10f2636ccab0c3e31b2754c6151d51488e2b39222ac1356bc36a5579844e55e2aacc22726674ccc34f9558ac0f57e41a6522389ba488ab02c40901f9580e6128227195558063ee87e6abff02e42c3475f81ee1d7aafec6cb0d62209e2dd8826ab8716f4ae15559aab2172aa72c6fd29c9225e44b883aabf70bbc8e7859107954d2e18d934aabf308bc11e8036abef1e1c3dd55f58a9a38fa95fd2bf098957ce3e08726aab32034aac55f18e721fcc2b555ef8a9a386aaf6c5671c35203e3ec880eabd70e344ff55e982560d3aaf3c55117ed57962ae855f1ca94d2e113934a956715742af8ab28ea71e643a955e3825606b2af0c4a50afd0afe03382beabbf15446ee55dd88021102aedc0b90b09576606484d0abaf13ac8f555d5821a0532ae9c0c909a950661c59418aba313ac35855cfa6ba573602881aaab971af46f655c985de19eaae3c64d0cf557162749584a6ab561ca3e9354ab87097430555c18b621762adfc6450bd556f632585592a61177632285dcab77077c1e555b9a4d61c329aec1a726ba06aaadbc2410bb94d2e9a58334ab6b1adc65455b3894a161243cc05910f156c621c8608ab5f1ad435d86b71a2556b60a5836e933301644c58551133156ae25f84c118c156a62a88c7e99033204648855b191132062af855d190156961b786d0aadb5694ab655a78c4631a2ad2c5510a9631caa57c0b1017607fca5755a38d761ae466355a1834e06ac07281feab3f15442a58ce2ab3b101c01b559b823e49440f155998aa23932acbc5511c91565635a923cab2714a42be559184d61b92ac7c6230db54a0e02e9282a45f074c1ed46a18d9a098c2d8860689b7136c350922eab1b1914a0954c3908612f431194c2ab17159ca985589a8fe215aac3c64d0c2e19e2ac2c60b0c0e560e2558438a45f48bc27d55818c4627eaabfd4f11016473aabec4c10d7a193430c855f09b155ee113861d2af31ad4a84557782720e348465575a4720ceaa84c85723c620f434f9508a75b15749d655738aa2152c7134e798aa62faa71bce790a9a152c71b4e799cf2154471655718d9a16f4358556f809a039c04b556d98ea15346455569aad2152cab5c5511c5d55a671c854d1cf5559eab38d990a9a36caab3c54b0aa2365aab2ce310a9a39caab1cb390a962cea72cc5671cb155861fb955f80aa1062aaec5b70462175aaaac6b50d6e391a5c4cb890aaa38faaa6c6cb0d61552e34d9332aa87257419d5539aa722d842a88b80aa7315542a98e36aa6754cc2a8855316b554dea9a8d990aaa2ceaa9ac5510aa62cd2a99ce310aaa2deaa97d52f1c7215545c1552f8aa2154c5b1552d9d2254a62a88e40aa4b5494a93cc750aaa2c02a92c5510aa62bea581cc770aaa2c0aa90c4e32a3f015ca8cc05309f554363228404a9f70e341888272a9ef2eec6038139149153d60728096a9e7108c30d94f30db12006400883aa9e7210c40985eca9d7089c958c5a90d6e4ac2a74c3130d2d539618883dca9c323b419d52cda59a1a5aa38c6cd28e1537e11392b9a572474aa6dc3130199534e37a882ea65f0c4c997482f8d9220baa67c04f013d533611394a386360cd290ac4032429528637a868ca937089c19d54878dca09b4347540186365002a3bc2630c1d429630990a4a8e3098c305544f804249a2a24c0e924d150be35c8db0a803088419a53f784760af295cc31b25713fa68008fe90cee400a560c1db03aa2b029fac30504e947661cb91d8a58b4b1436c5239a4721b6a9f1c61d0c4231aa5a8c61d0c422d428abd15716794eb62af8e50a7070e041b75377872e51024d1c0591345267e02c899e92cf01644b3535b85520a9413853598dee1bb295ed2bd0db14d5e18482c4a48703b40d451c3a42e48e442b4405880a490a42ac6172622470c42a53558c2e42929a0c6230da94ce60e5810902ed4cce95c86daa64b187433d53018b624c028b8c30522e14c4635e864d0de50a8e13c82a304ed4c063628604a5fb31341d68c2ea58b54ac41e52a789da1ac294cc5671cb54a1e2768145286d4986912944f079549060719300a3f71bec2d251e5818e07fa10cd41504324ada6bac3a91ae9476618282c48c1b18348e951c3907e215a1c9c393189546e60e280cca363016447851ab847617728d4cb530c3a2d428c2c23b0bad45fe41e86d4a2fb0c141ed517184760b128abc1d71519454e02c88a6a26f130433e51358d6a1aec61c49f78c2227da884c0dd2999441e0dd92608eff06ec3bf50f382024d6a0d1c6110345))) (q (ReplayFast.packedGroup 6 0x2dec59d970b107a1e64a0b8221047e5c52457c395047e5c0a456cb3b2e3a2e0435a970b1076475c4218715107a202445788ad2e1a2dfcb8b8ae92a122c041c383952e4e19e4a9893250916070c17482eb05e20f6c39a8729164e0edc58a97032e0a088493685cb2896520c2d68b7d249a3dbc1318fcaae5311bc2a0572797021ad4b8e970d16fe2ba4a848b01070e192c3268b7d0b7218dc5938ee3076e2c54b92c3252e431b341b8571796765c345bf971d17025c2c41e879905220c14b8b8b27167622bc45683b707720eec58a83812e4219345be972384c609cab90c83b23ae210c38a86792a625c049925717844208dcb8b570d86221bf4b8e8b810d6a5c84574950916020e1cb86572186221bf41cb83dd07025c42b8ecb812e3a2dec309861d16fa2dfcb8fc6fd06222262b8ed70b107a1e64a0b8221047e5c5ab8dc7a1256d5c66574822716025c361ca83dcae175c345bf970b2e27534cb88570dae1a2df4b87971317015c5e5939715a56e2c02b89c3832e232c541db8b26ae1f185c42b570dabd65c2e9158b80ae131be41ee5707a39a09ca112c225256d5c161bd9234ae070dec9dc570181c6122c92456ff80ae5a02b7ec5e90bc6465a4fcc2cb13f149ee0e2808301da49eab7dd3c303f15be60e28174a65b038c99652fb80b64beab7bc03d01ee060406c96f582ce5ad403756f3891e0fbc21356f181ee06c40b3421d851e087431a537183824dc2b77c5952c9d5bb6074849b24d20084238500982b2055c80456eb8b6618dab74c24904e95b9e06d8070adcb1ae491f56e3822a240ab70c39929d95b7e03380650c11108621084faa9fb4234a7e8f4ea517125c102928aa9db1bf4a1e52a386365b220f0c0d903c24a8c037547d888e46ba500d47d0dad25de8a28501229525460aa81531e351a8e18e86a289b71e6418e84db0d45248e49196df1401248e4918a0129da0e044bb83a912a1519ea338070adbf0edc4a856dd80ce019403186cd2d5a1ab41bc56db85d20f72437c6470dd21a141624779840a1de44375171872e45c20d1c6bd0345439624490e4a12706ec84956d782a65b5ab4dc63f2d3546ae32491aa9f7703547dd56d982023cd2a44c0352911231603f88c4a4eb017493a53ed836a4fb2945c5e9251603eab6bc1b32cf95b56228804100dd5b4e3bb872100da001412953e982ae4394225920d1046004c00193e8a93f01eca4f56d1861208dc13d54438736510ab67c39b0dd95b3632285d6ad970c74b64c11b24795b1e1709492ad8b18dc771860ead871ba434b56c1828a0dd2b5fc37304d60de2b2ed6512cb9588e0418081016202ecb1156b78d4e1aa408943018602199434849a38c8a268c11d9416acb716c4a86c6cd04c65612a7cc5b5082a1752a11c3a91879268e32289a327493ba60ac81531dd1268eadb94f92d6e191437d869701361334265868f284655742d996590cca268ca8654f9ab6e5adc322955d2cb61ba434786972ca616ccb2c8f0d29f203b42ea91ef2d0213e40b881a4acb71914a1194af2cb556de32284172b6d596e32285b30baa175c20a8417046259ec4b3803709f2596ab5ec26d06f15aee35686a506e55ae612d821e93d315344f456b786020c4c18886450b6617542eb841727b208c4b3d967508da268eb5b896792ce01644d183a912815ade9ea9681019a13e4b0e817103920692b5ac7590e3917fe2ff86b0ad670e640fa81acad630ea452f54238732508ab57c5410a8e15e40e680ccad5b1b3430556aba362267c02c92b9122d592620b9648ad53138c27387a6a3cb02dc8f256a7838a1e9ab3bc32d0f4d59b6b3b8dd4ac3713ac20345db8b66176aae8c6cf2ba1269e4d3961aa253091cb364121873a06b40d4812122515a961929462aa0f44cc7f9829722d9540ea818f112a0e3b4a928d251023d5a8e2118e70ad43105427284faad3f5a7c6ad854d1a855a7e2a585511a815a765e08551178d5a6e3308636acf759d4b3d950d041e59fab4ccbd50aa22f6a953c6cb254d44a60418036a2433b8cb0b4fc59f8a44a414a9120ad03021cb4056978dd21a3a5d6c3ad07522eb2b4ad65121011ed63da85452d27127c2c25691874630e2ae2c6a72b89585e3049617240d58760b8961ca10313a484055b1ac2e56c2b47c2dd05c218dab46c5b30c8a17ac330968ba91a18dab44c2dd051d576605a95d8ad0f072c0a5568580ae17527b7c0471edd5a0e0e5810902915a061fb8036acff032c14747b78cb61ee43db567d81ea04fab3dc5b30c8a18dc31d86632a1b54342385679880611c2b39c4fb0d4e1abc8e8820d06e1575eb39965d2bad57fe05a95fe8ebf0b4c3af566d873a59b2ad9d5b30a8d1d7e1c8875e82db05b40d381c7022559de6c083a31a3159d62d98645125a18ec1079658ace70c94840567188de24b2983d30706dd27d64fa8f10a7834f04a638690acdf05bc2a156538d2e594c347566da3d65954b3656378d9a59443584cd1ac6e3342b36c121069d59ae1d48cb0acd300f4037566787ea5952b32c6452cb224b2b31c3752cc30434358565f889211547a4565d8d9e4a9ab2dc17126b9596631d8665051d595e0908036acab0c9c1948036ac930e7420a9648aca30cacb28565389421342b28c32d006d593e24f84d0ac9b1bcc35e8d7b1b9f0ea46e743778d6a0ddab25c2e704cd) (q (ReplayFast.packedGroup 6 0x16247848f031e023c140db806107de07943b487670eca1ca4a4e808d058e0a4422e8709040609fc1478efe88bb03cc08b814d06f62bd41dc8b0883d3034c0c580892d6605940218589078e494420f81d30a4e1bfc0f487690ece1d0c394811f0a06023c079845d0b4a1c64258814b029a5d741c0943089630f1c06981e90eca080443080791dea3b8477781b7092a20140bd85310ada0ee4517445d8b2a4b447798ee108ea3cfc778441f8b120f1c06981650086062c0ac86ef03d105960e980d30a4e062c37f83c70b12107c2d28ebf08ba217c01d883503ca1d9c394808f0dfe074c2d28ebf007620d406983c70b1207943b38729011a3b1cbad8ee902ca12c41c0904e906b06c40d997552d0e5d648074165852200ec02d86ff03a6169475f80d300f20f1c2c481e50ece1d943ac8805058e3b1cbad968725a25d5401880f302ca0a3c0b38281208a14c441a4ec7878e4b2a519d05f0896416a42fc18b0a4e074c20f86ff08ba169475f90731db5117637f81d30b4a0224b5983c70b1228c45a4845d1db6217c763975302720e04587485f9d7e3b5c24480d32d0e4b4476480f3036207943b3876d0eb21fac0b384c50a6211d476c8835894a4f1222ec0d30b1200ec0da8834883f149c2ca841f036206dc80896872041107e069818b01125acc20f845d00760f1c2c4883583ca4d943b4445d8b2a149c76e84f30e322d2476b85011d8e5a1c764886b292a41845a5441f895e034c04496b30a4e062c1e384090b12107cb43852d0b2a217c80881e514661da43b28ec71dba4a3410084950a0215bc5b6856b0d6a14c436c91ef10863b643eb88350c361172519c85f089a5a1c8068a332027055c809500d889a5a1c38c97672025217eb4387191dae403401d885e883f149c38c80d303160f1c2c49023036207943b38729083e3b5c01d808f0b2a21ac8f7847920a9107e03083c701a6062c2c48527204606c40f287670eb21d9404496b300f2165443591ef20ba2d940b4841f100a0ee45bc505da0ba113476e90618a6e3b6282ed0610a6e4172811c7191d9240742269022a02306dc0d99010aecf4184280905aaecb0fec20c5763a5ce0bd21e6c3cd0d1203bc26957618bca1c12bafc03b00dd5d7605a80c909a55d6e0ab94e72eb3112c806575782ea5d3600e974caeab407480f844b1d9140260e681749dd3073c0a74ed1a0123ba4768575383a6540aba8c057006e1054b934fa380fa01ec7d1574f8ba25c9a057c2cf015d1df67bf8f790efa3df2928c0f524a14116823847520895d360198418ae971064ba4c03500665d22928c1b302a6061c021925103cd5d261979320ae8f2c4c2a68b10ae8b01f4164829324911cc63e28730ae8756840e381a6ad0f0424b43574189460ff4220573fa81a10a4b9ec00f2e7700549264a898abe2a240ef81db14652a2654481d7166d5ce6b9c8dc51526075c5a25739ae722e0c0ea8ac8ae73077c0ed8a3aae6f1914a1956eb8c825baab9ac4990cbd17c630985f0ae6719442b086f2ae6304040a6570381b6542c0385419a8322e74b818c0117ce188c5ff862117f6268c5718c030d6a290cb658bc0ae5f088495c572d890e131ab93c05704915c0eb819727070a2ecab93d703071a5caab81cc032e061b94364971197660edc5e0570398061b9c37a86f917fe2f545f3861f0c322fec5fe90192e0614a45fa570397fe2f9c30f8bfb0c322ff42d884fd075a2ecc20a950ca833506460093bb17f65c0c37a972717fd5c0ea0c8c0127762fec1c586e50d8a2ff430a8be6a7770e2c11f9703069a1bac37493bb0bad5c0e35486ad0dca1b9c2eb5419ae0650645d9971117f618745ff971d2e572f541d68c02ae3b0e541c394e4ae2308fcadf8bff0c462f9aa0cd71d18020dfc36486e50dd25c445ff832528322fecb93c61f17cd5c76b8c9703ae062ff2b8cc37d2e2f0c94b8ac6cd04c60dc2b89c5b90d615c461bf922cae1b16ec21a860aae07186c5f355098256515a3fcc56b02ce1d643fc4fe18c9a512c404882b1fc1478e25e840f101719e440585c88beb359c1db8d0289032cec2fa86eb2a1212045c096db23c62dfab6dc38d29c9478e5ac86e70dd62df48f182e90c9a19045bd85a90c2219ec41588090b92103c5a651e3871a0f72240c5f50c822cec2fa848116f618fc5bf86d323c554262fa86eb167657ac5c095090c8e19145748b7b2db65392a84cb3b0bea2dfcaf58b810d6a5c341c38b010c822dec30e95092e055c365bf95eb17022d645a684cf0c465c2e25e919ea3c72e0430e91e32e07190c57451e397021ad4a848b01115a5c42240cb3b044219045bd91e316fa57ac5c086b50c7e2dfca41861d0c862ba45ac950916020e1c11e809f09023fcab6dc381070e2c54a6f8b00a3c71bac37391e30c7e2dfa8f1c5a90d7a193479386111012478c4158b810cf60e34b6d555384c61b34a7dc5b90c0d15a62b48738a82f092c1b85401aaa61b52456c3952e0517d659d970b107a210c404879910261c5445695eb071a1be45be86bd28022dec2d494170bea2dfc308864d1e4e19ec17483dd072e5c622fad5eb16fa1be41c6831129f61a3c466824b0c961b1c2fa8b4d08462d9aa0bd70b107a1e64a008b7b2bd62df440482211e4e5c4c5bf5401871a0e0c4668b150d521a9490e85d728022c02456cb27115a) (ReplayFast.packedGroup 6 0xf484b854721aa03d4318818122de047c9ce873e91d308c475948b99ed611348d948b38a5a2662454c4e12a99227e4d283a9128914ae043808526fd0fc629583f10045048604080852971008e0118081005e006c01693d51fb623dc09088a887e326344cb852b07e2186c310889f022a4f543de8527116615344a796e5139122ce4a496e51351227e040802f0106069447488b9116616c4adf82212572227ca8694b51151265e1f889ad0c4626369ea898d0a9a265a4d6d3d513ce15344de452b8a564f541f889ad13ce188c4cb49ad8a560fc42a689bd0c4626324c4d3d50f79234e32491708a574f5429587bd8f7a26c42a589ac8f7b15342a889e08a574f540e983f1141e14ac17494b107961ef441f88d291ef23ec2a688f68a6b020404293968a5702ec0588a0f03f24e4c295801b005a14d4124839f131114d650793930a564f5404280810576021c75d89ef0a9a26d447b82270a6927be4ba894f075227ba507cfc102c60c4400d852b272600b47e08249070209ea469c52711a615348ea89a891a747544e4452b817602c429581f9115f0e74095886c8a57249c1928927072a5c1405d80b10a5604ac0fd452b924e22b41bd88d3115e14aa469c0bb005609a4983452b83ea4f5413c82631fb60fc445c861311650fc629583f111a527a637494ae87e302fc01783f10a5210e249fc297052a40da295c3f1017e00bc49f852b087124fe4e18937a7aa27a2488c3090d1d0fc648883f1126e4e4c488969b143524ee01d93271d9124de05f80bd010e0214bac43f187e2249cbaa83f1124e244449b893b130524de48883f1078e24ec1d18936927702f4016826701620e2c13b8279046e0c5c37a88ab0dc924461f8891107165b1a48ac6a90d5a1812488c3f11f8a02040429381073608dc32182c287e302fc05e8911127e24544c183f112761b341318f630c120c449eb493b92220fc449f891513060e0400d802d141e0c4449d827a941f244450d90b114410fc649f8911122a260c1c08081060a3f041f882791442283c1318611143524564888914a16318449c98a0e9ec7006c01686cd04c65374b74498981020214a60493f922252fa48ac9610752289a488d0b1122242c47b1891492774e4c1244911922224ec1d1896492230ea41d68910922b24544c4893e9f5711343a04f638706504278fc5e51ec53af635685d890bf3eac42f4ebba832153446c4eb99d763c7c75c82931d793c7e14a82971e3d5d6e27986b0a823219ca085381926e25840b183a313053ad63548eb4a163534c05f80bd010e021441786e72cb93f163668263270114d685885351f895d66a69866d105e1b9c31c5755927e24441d68964913702fc05e8087010a226aba9c18303c55b56017801b0831492e2968087017e02ec041924aad8f1b14b634f1d8d9a3c72a08c081010a058c1cb83051e661b9c1604f33872e504278ec2630c161ab41b848678702219a75dcebb1e3a0a6479956c78dca1b9c802569b941e18544d0565da72a18e2b1dc03500660cbab08c263061209d2acdc647282540262a390090a81558eab185530a9e36caa4acc3f1a964ae465954318aa215545935393810a021c9c251e38c3e478a08cc32102320cda64ed611193a185c64f537381ea070409f47f78a7a1fda105c20504160cd29b2c20504a94a6e35d929b29454c0e34f8334a59701cc92dd3272de549462408b82a183035cb7984752a2942a61338270a14f03ac162507381ba5b52830c475221141762fa8e90a0ab3e9c346504581ce06b2559cab32c762b22057c0e3015d408e3668378a043190c2dc8636a03b45341ad908ea023024c162500f8a1e481a806c54710b215027dcc01f26e50fc611d864907e13ea6b2e80369f4f12b4b634f6780b601740308eee83cb163c0f24f5b81ba036487a4f3faec64b8a77ec0f50366566a41ac5b92d351bbe77e86ef10693ce6026809a820f040c08385429e1b0df49dc4f098cc24fba782c1a51e1a069a77ec18710693be616b82569de31a9cb204ee180fa01ec8604ed98d96570cb868036999f374469383b7199d3b3624b8ecc9d9303440384ec7893a10fa500c3812e45238620785c890c321840c281811f7121867d481872151217e7c2902f0306407241acfb703023e9a377c185214d12c6500867c88c3283c47082271215059627c816488bb00c4097441f8a9a2b9a1e6c0f9027d0d762d9864106b90da6b17812e86bb5a3c99b427f873206a20f4d4a7051d05960b280d30316010c2c483c724a2107c293807903d2165475f827f2d0e3ba41ae81b103ca1d9c3ac872926065bc21aecf031e023c1c030848906ca3bf40da82d724b509fe1e385891de606d413f4281894a0d7213fc04301a607943b387590e52023c23a8ef1094a4f14298853d27263b820f4c16503d2034c0c58589078e494420f81d30a4e01e437f85a50e3209fc77a8eef2a0606dc030849503ca1d9440282db059a3be476884a1079909fe29386ff03a6169438c84f302ca034c0c580430b120f1c20f80792d0e525413f81b103ca1d9c3b287590e525bc49a7808f011a0da422e8061100a0a047a585371e9d11767af85371eb50da62308f67092a3d6a140c291058e0a041b48f3d0a6e3ce21b4c28f0062529c1b4814c84ff034c293968702ca07a420f804301125acc0c58079078e))))) (q (q (q (ReplayFast.packedGroup 6 0x7247ba8f8b09325ac401f8f7904d2572c06d8f7ead6307247c5849905b601740d7924501b64fceb638f7ea68b3e343bed6c72dd23e3c75880d9035e03240638f7f059a0f2479f835725021ec43ca93f3268a0be4148866f1dc619b47be860107223e143be8f752d6207347c54f3f9d620f2416680d921aa3de401f8f3f05263df48ee91cd1f0a177c31893fd1f0d5ba675880d92d8e3dfc339884b0f22435438f92e31ef15b1e1368f80ad6303640d7844d0a02125439b82cd04d23dfab4dc26d1efe0f24b36c67305f1572e03d81af2b964b7ab35c2d9090a12a424e84a30cba3e2c7c48f8708aa037489d85630991598606e92faac7b12ac22055cb807e5302ac9c0eb248d553624383eb08c9552622992e188760fd47c146599f1e19d424680e30bbe0b1c06584fd25c23dcc02e81bf04b23dec1718f7d294a1ff432c4259837e01741ad9501251e4a7c952801104b15406005800d2a014b8621a92e0aa830b1c16f8f7b04120d6c95ac2590e9a4ad2920c675248154d67c7849709323e14a7dc50f1f1553be0859660a4a7494c03854e982ae536e0a48f72a72f13f42809396a99711347c652f789164bdaa60cf8104d63de2a5fc01104a552e622585951f1152d60bf8174a96706d41668804a96301f4169928ea8cb02940568489090e122c2468f851f0e3e2c7c780872e823e9c8b88f7ea8bf0ff48f65321a6425192a0ccf8106ca3dcaa08c1cf02954f5e2f28f8ca73b00fc9fe539782a23dca9c6c0dd00e14e06071867709914c9e2258eb0a5430d947c05261838a3dda925c05f0e7a49343f0801508cd480e03e9548a3ab038c16c844b1d9927862f189dd13c146ce7c485df059627743998489091a122c7c28f8f1f1645c47bb91ad1ee6147c90349dd800200344ee51718bbe019c3008f7b1f1a0b2c1f8866b266a3e247588455227645be8078f86a27701fc2438732a12f4e3412950598cea0b3c0718449091241643ed87e5212d42c67bf82cf01c6112c7668f7b216243561358f80a1633dfc22586750912038c7bc803f00e21c943f59097a65a1544264507981f63e12824c39f012606b281bc31304f53f6e2a78e269f2f2e2c2a78e808be3429440085f09aeb35d46e54ccf999e344e6be83a31a253e4e6878dcd074635da7b1cf63199a0edc6924f63875a32ee1d48cba997b333c1d683a91979142e28a850b0d612f965d68baf177a0edc5f24bad975a2eec1d18bd09eb350fc8fb4f37935a58f45494f21856e09ea4d6c9ad14d93346668966c9997332c1db8d228be316a42f84f0b81b24a82781cf03052e0a4c7cb4f039f260a5483c4ef38a461ac2377cef30dde40aa779c3c90dde412275dd0851e8d35661ff84fa94430374a6589e69437055c0a04a0f87d2517a4f7c0d12965279e239972c93c30b6439949c98d8a26d633094fa9363004c21349adad6229824d4c3a9075a32e24cbc59501da0f3c0e481fe931b0eb4b35473f9ab233d41d18db081f303e424f852d2bb21cfa429c63f2d1e1994347433d893e57642c240f98a5a18fc19e80f90dea1a34330864b0ab214a42be84e309f6214c459ce050aa23792429c1150e821bcc42987991166376c2aa8b4d0256319490b8d32916704542a98551168e04ac63092171a591d0635f95ca867b18fc37a868d0cc64b3434b88b324960cf40e694da867b14b4ac988b30c7e1bd43468663259a1a5c925949301f21d04316853909f21cfc05a81cf067a2516a8188f7952a154454c433d89f218fca0982e90dc24ec4358833d29a60c249ec81a5128a23dc1d6894999aa155458749459b265ce45aa8ce118de2a8c08d926091ef54d46c440f9916618fc37a868d0cc64b3434b866128ba03e44a2924b292623dc4c6844d08923c5c4a481cd1e0e14a429684f909e615f42a38edb0a6218c40a9913b1e76108c1c88a7c92931bd431f868d0d2e492c33192cd1166536a47bc8f70dea18fc346866128ba03e44a4844d08923bca4a4c8f70dea18fc346866128ba03e44a4844b1ded23de37a863f0d1a492c33192cd1166073c28988f70199263637a863f0d1a1984a2e80f91292112c34b898d06b63cbc1368f50931b18fc37a868d0cc2517407c894908963d44459863f0dea1a3433192cd0d2e1984a2e80f92496524c4a4844b1e3606cc0708489062609b49018f2f039a3c2c16b807b1082108c93b4949916618fc37a868d0cc64b3434b924b29263db488880d9233e252490181cf039a427486d8157131a09bc89c803f2615263634b835b04da45624a4c6f50c7e53a247bd5ff11ee16124a2c6f50c7e1a34330945d01f2093c3ae91af088e3db23aec44b08863d6207cc8b30c7e1bd43468663259a1a5c92580f929b51cfe29694ee81f303e48da8f6101ba18fc37a8697035e073c0e4909b221e055c8cb826d2a8103e61f8873f1eba113c7a980f90a5a564a07cc63f0dea1a5c34692cd0cc622cca498f150a6223dc3ae8f2904d23c8429484f90b0a3b5c0d781cf039a01247778f0301f2054c0c0845988b2059a47bc63f0dea1a5c459857711ed1d7631f86f50d2e1a3496686631166524c78a875d039a23de18992028ebb3c0c3a086311e6e082427c8ed701ee06043ae474189e6151a39fc8b30c7e1bd43468663259a1a5c1f8949308aa442c3a0852d0a5213e427985850afa415c0e781cd02b2) (q (ReplayFast.packedGroup 6 0x1fcc0b3856d02fe16240ec92131eed4ede7c781091eea06ec9578f7b00be01ec95a93dd28d61ce494787f3251a4edc27e94cb1f0a17a4b9d842ea99713f40848f750a3e3e2c2b885310a6e47dc7c353b782123dd403d92b503764abc7bd805f28d61cec3fe93b71f16532c2f18f8ca9971bc495a9734a76f51ac01993b71f0a3ba49578f7b0bd204247ba807b256a06ecaa8546b8216042424c849709263e2c7c28f870a365d029eec19927ba1b2c366814ea7bb04340859712a55f4a84957470b892e3ac4225870b263b17847c652af821a042c0188267255e3e142fdc5fb0c061ac2957c10d021600c413385f91f1e177c0848f75256a106c9ee8eb1263a51ac0de8f8b094a127c7c38f89255e42c298ec497279a3e2424d849f1f0e3e2c7c683ef0a6e113498e8428a8d717e47588f8f092e177c03d946aa7bb3ac4015802503320334067810d021600c413385f91f1e125c2ef81091eea01ec95a93dd28d7532c38553dd805600940cc80cd037a06c47c58f7728f2524c858539d83324dc409e81431f1613f42c285992b963dda97bd4791eee3ac40ab844d00e94ad697b96c7059a3dfa957cf8504ce09a42ef8f791d624e747c645ff8286483cb7945f98bf217fa3dcc5e305b2094c3bd87eb0f7259aa28ec5bd0c9600d40188199255e3dcc0a8851d086e1b2c10b95b0a55f177c957825d1ef54abe0df93cd040600b4013819905b24abc03e807f1efa3e1c16e820f09463de40668eb101d63ddc129815724ca1c6c97152af85b212349e6820324993ffe16c85010bd24ad24f0c5df0c02206c7c249d1891a0b6c947473385c24aba17ad24f0d290666758819905ea3e240d7c4551f19066617a8f890332121c7c3848b1f1627848078f8483333ac4a358f7705ea3e249e681991ef606bc03d800100163dd40e58f7302ae27449ee41af85ea3e249e68fff03323dec0d78732a8d70bd47c493cd1ffe06647bd81af038a3ac47ba807b0e670b5c39953cd81ba3ac27ffcfff1d614c4e3188f7ca61713143f387dd08c93ffe2ef89e11f0a06bc064930b087650e41fa8f871f0601fc7ff530b83324bde16b8f7aa4c301f403f8f7d0c623e1a7ffc04125f527860cc8f7b13c23dcc16b82f51f12071c7bb80e11d62112c24487050bd23e3c17a8f8913c23dcc0e38f7701c2072c7ba807b035e06647bd805f05ae073c7c58eb108964bdc33780c9018e177c3364e0788864e424f0c2f51f1212240cc8f7b035e27847bb80e11c0e14047c581cd1eea51ac16b835b00f6572c93a4e0785ea3e244f08f77091203840cc8f7b05ae4f5c12c49e185ea3e2424481991ef607140e48eb11eea3e2c06e850110810bd67588f8d03323dec17a80d91eee071c0e28f731eea0d6c4f092611ffe1d3c9068005249e1c8498585df1df1278617a80d91eee036c7bf80c9016a27847c785a10efb1a1c26b42f59c0e06647bd81af05ea3e142f2844d05ae5cfa17ac1991ef60bd47c58e07035e1df47c3807f29ae27847c790b3254a4c4c7b985172b0600cc9e68f80a6270b5c1ad927704a2177c0089313291d535e3be8f8700fe06647bd82f51f16381c0d7969b25ba4b8c0368f831ef200148f985df249a535c1688f7f2dd352347be569b80fe06647bd871f21654d162dc86310c0d381e05282f51f1612547c284911f0e1df690385272bb10bd60cc8f7b035e073c0e482f51ee515961ad8f7285eb381c7bb4199835e0bd40cc8f77038a07247588f751f16278403d8f8f1f0209b41358f8d1efe3de406d82cd007e15947c4877d25f612542488f851f0e1804a1c477d88a611347c18f850c0247ca2b2c4552dd1066675882f5035e055c4f080d91ee63e3c7c081cb039e09ac1368f751f163e347bc8f7f059a01ec01f856503323e243be8f85089a125497d477d8c02145c763419980b6115424581988acb0bd40ab8f73039e3e2c2c4858f2bb23e2217ad3f305ea0d9606d8eb085eb5d540d78f8104d63ac47c68f7900b65cb4b4d87231f161e54166949d1f0e0bd47b981c71eee0f244db966d1efa18c47c742f59f020b34758972d0e461e547c6969b1f161c7c02d836504d63de4baa87570e8e4d143be8f8f1eee07142b2946b05ea09341498f8523ba3df22b2c1af038e07149308f731eea51ac1d583a3027e01ec0b58565251d5d5638d972d1d6159b6167966cae5b3e349f983650192031c06d93f100ea4b8c7c1844d1ef23e1415b8601280e3e3c28b93451ee50d9686a8364a61701b403980dd08a611347c48f8323e63e121b2cf7906ca4fca930c1c7038a3dcc9338f7486cb3ac401f835701b63e041b28f8d1ee64c2c3be92611ee95ba624592faad37073c0e48f730efa3dda4f0d16f1f1a06bc06480b52d363dec16c85e313c23dcc0ab8f77038a07247ba8f8b00f61bc41ad825724ee1dec06e87b91f1219742d0866f09ad278616c81af038e3ddc06c96e913c15a6e02d81af268a0b6c7b981cb038e3dd47bb807b01b220147c0878d2d3545be24b849909263e148b78f8aadd3113422984551f0a3e0c9d98f88ad63140421655cb82ae3ac29a2ceb12b9601ec7ba81c51eee055c9a255cb9d620b6c0d795cb02ae3e047bb826d04d607247bf8f8d1ef23e2c06d8673007e1264378929d25f61ff4226845308aa19747c28f831f12177c8f955cb9d620b6c9a28f77038a) (ReplayFast.packedGroup 6 0x1e4e2b28f8503b23dcc07980250056066406793cd019a3e2424f849b1f16427c7c344ed8aca3e140ec8f7301e60094015803103321e4c27680cf279a0d947c48f7f05be4c64399933704ce126c7c78f8b06ae3e1c7c685e1213d13b60b0879309da07647b981b900f615947c292b51e463e3c7c68eb10bc24bca791c07b03b23dcc0dc92b500ba05843c984ed0e7248342b28f8501e600c4173826706ae4dc47c584ad273913b62b28f8503b2009401580310332121424b84951f1e3e2c1738267019a0cb408984f109da57fa3c9c7931f193bce2b28f8503b23dcc03d81b901e64ad494f85011f16017439d87b10e6a1d649cc839126a205fc9f683c725763dda3c9c1610aca3e140ec8f73004a00ac0cc879305ce20847798485091203347c4947925ee03bc7bb871b1efe3ac43a392f902ae0d5c79f4ef383b215940b0879305ce20842ef81d91ee606e403d85651f0a4ad49798eb08f275adc48a86050d56044a2b2c1d91ee6017495a87931f36177c77985651ef618047c78f8d1e463dd403d81b924ae1cec3ca87fd2d8e3dfc339966d075a197292bcf9b0aca3dec13080250056066406793cd019a12747c44f23821e04442fd45658f2607642b24ef38f260d5c0ec8f73006245bc7c78f231de5492e0ec8f73005606649254f9b80663e6c21d4073a41a1c84039524b81de4c647795079a56a47347be807d25f53e6e3c9835703b23dcc01880cb04ce3bce1ad8f7a8f2707647b992b501e600cc3c984850952128c24e8f8b1f0e3e240e0807f279a4a7c27e843d0f2612a47c581d91ee612140e0849d1f124f3407992b509463e1c03f929f00ba1cf43f5873b0ffa12ac7c785df1d623e3422a86710992157c32e47939d621e4c7bf8ef31f1200cc21c84ed09fa10ec0ec8f7301e6143c7c581c1028648347cd81571eee51e497f4f9b86ca177c0ec8f73256a5b4c7bd85fb0c02043c7c78f750932527a3c9cef31f1200cc21c8025005606643c980ef0e6654d2779c033087253ec9e680330876177c21c84ed09fa07647b992b501e60704245929f00f654047ba8f7b021e17ea6bed6e7000a09424eec9dd24ed1e4e0ec8f7301e600cc3c982df05ba3dec7be8439087613f42ef91630e9b1d3434a479383b23dcc95a80f3004a00ac0cc80cd104a033c0758f891d623ddc0ab81b3027a49d490680010e4206bc037477fad8e3dea3adc0eb1eee055c92b451b8eb64a94104825386b609420ecd2b501e600cc084810b021a3dd403d81d90efe146c7c782e105ca0b9c7bf8f7d1ef60d941c8805f27ba094c7c293131f163bcc7c38f9b0922498a129c1d90a363e3c1738f7b0f260b947be8209256a4f5c129479383b2146c7c782e71ef604247ba82e51efa0e4410492b527a1146e0ec87931efe0b7416f8f7d1ef6492c3b9851b0bbe49ca28dd24b0ee607643c98f7f05be3dec16e8f7d041241e40ec87931efe0b7c7bd81091eea0b747be83910216032c01984410a363e2c7c686f10bc635f2925c1091eea07643c98f7f05ba3df41c882df1ef6082495a93c68f27492c7c287931ef60764065803304c2145c220524b8f263dec758805b02123dd40ec82e31efa0d943bf80b700f64ad40798199092e1cec883879502fe492c1e383c903f23dda925c3652cda3e323c9c3650f263e2c24c877f00be04247ba807b256a4a3c946873b249e06649258f850bd203ec93b801506ae10bc27e814ea497076406581990a2e4e2a3c9c793091a125c2498f891f0a3e1c28f945e8f270d943c94849909619cc7c647938efe04247ba807b256a0764065803303321e4c7c285e924ee0d5c9b647938a3e10e23bfc10903763dd2291d3271d9a3ac2290c485095612b42538f851f16148c7c341d9a55e3dec02f81091eea01ec95a81bb03b220842908485095612b4253873d1f0a3e2c7c387e10a4714dc424452183b220840848f7503764abc7bd807b021a042c95a81990a46177c2fb8f850efe3df429086311f163e1c24a853724951dfe95a820925b5148631786310d62151c2904523805600940cc80cd03b220840848f75255e3dec086810b00664edc291946b1f0d148e01981d90a464c4c7c2882102123dd403d92b503764abc7bd805f021604340158025033203349db873d0fc20fbc02f819908ce14c429086b10c5e1dfa290c5210b0d148e0ec882102123dd403d92b503764abc7bd805f0066042c086802b004a066406693b70e7a1f843c9926b01e63e2ca658f870a6e3e6c1c88f7d0c5e1ac423383ef1f0a148cb1e54cb9eea51ae02f86310eff1dfc7be53b7a76e3e2c24a84911f0a3e1c779d63d0c5a3bca9dbc19926263e142448f89276e123c7c353b78cda133431686b10a421612989c51f2c791e4e0ec882102123dd40dd92af1ef6017c03d810d02164ad4019873928d63e2c3c98489090e3e147c3851f0bee5d023c9c033021604340ec81091eea06ec03d92b5255e3dec02f88210e7200ac0128199090a0334a358f8b0f261ddc7c49479266e3ddc7bf83c905f219bc9db8f85091e3e1c33685df24e64c4aa35c4951f0a4ede2fb94c6904300940158199019e4f3406684a11f1107660848f7503764abc7bd92b501e6009401581991f1e4edc06793cd019a3e2424e849f1f0a3e2c2f486f103b22084b9a41d9a79a3e2424f8f8b09363e1c29b80a524d6))) (q (ReplayFast.packedGroup 6 0x148e1e992848a43190c162451b8f4e3dd217ac1b7293904d60778732814b3ddc7588157026a0294056806504af54ec7bd413583b2066409a82e1266d07661f88f8c826b3ddc7588f7f235a3dec0ec859506ae3ddc1e48eb1015a12140cc85850b0604d427e8f7514361d3c3d893511efa18bc84083611f01076675881571e7e3e3209ac4850332161425b8f87091e143c7c240fb85ce46b47bd4015806615947c280151eea03ec2428495091e15fc7c540fb802a3dd40ec8f73256a03cc012802b033203ec7c5825705ea148c7c79261095a033409a8f8928f24cfc7bb8f7f1d62055c42d413585ea03ec7c5851b04ae14847bd85651f0a07647b992b5026a3ddc0d98695a7ae13b209ac2f50a463e3c93080fb1f16146c12b85211ef615947c281d91ee6017495a802500563e9c9938eb11efe4c5434a87cf0fa2493c3928d7d026a01d234ac5651f0a4c9c2918f8f01f63e2c12b84ad002a3dd401996f30aff1d347c3452385ea03ec7c58025002a3dd42bf8f7f267e3e242b28f850a423dec28d92b50a4515fe2b28f850a423dec2f480fb1f160bd428d825703b23dcc95a8025005613b40d98f77266a3ac48ea8f8885eb095c2908f7b0aca3e140ec8f73256a0bd42bf8f8f0bd2096217ac0cb04ae14847bd85651f0a07647b980f301424f341b28f891efe492c17082dd02863e3c7be874f0bd20bd22bfc2570a423dec0ec8f73256a03cc1728f7d037e0d6c99442578a423dec07d8f8b0aca3e140cc84fd04ae4f341b2851b1f123dfc065859524960b8416e857f1f1e3df42f486952a7a1cda12bc1d91ee606fc2b28f8503b23dcc27e85211ef60d6c12b8f8f24c24f5c95a852124ee3dea12bc2570a423dec2b28f85256a17a493b80fb1f1600547ba80250056066403f8f87094a14f4aff80cc84af03ec7c580151eea0664065825700fe3e1c385c53d0b0d095e2908f7b03b23dcc02e92b5251e4a9412b8f8f05ca4c7c7be42578aca3e1495a85e904ad148607d8f8b0a420b8c7be807d256a0b7c7bf836503b23dcc02e81bf0e7a1f8439b928f0e96032c07981990e163ddc99188231d611cde00a8f750aca3e14298853d1e823e1a385ceb10a420b7c1738f8f016e03ec7c580151eea15947c292e9216205c48f88f888a4303ec7c580151eea044408781d91ee64ad407980310a361c2c2908f8f0bf249841338357037e4a7a290c5211d6215947c296c721611c2e29080fb1f16146c00a8f750aca3e140ec8f73256a13f439b81370e723e3c75881571eee16643fb8f8700fe1c2a39cc1d91ee61cdc09b813901f63e2c28d85651f0a017495a80f324c212b439c920d27391cde75885651f0a07647b9852101f63e2c28d92b501e600c440d81bf0e6d1fde25287f6903703ec7c580151eea00cc03f8f870f2712943a6c53d08e11cde02e92750e7a4b7c1ab87d1000e099c2ef881a8a4303ec7c5851b002a3dd42b28f8503b23dcc02e92b5004a00ac0cc8f89266a127c7bb80cd03663ac40ab852109fa16542bf853d1f0e01fc402871b25ee3e32290c0fb1f1600547ba85651f0a07647b992b501e61f2c39b807f088e3e1c7c1853d23dd146e012802b0332033c9e680cd093e3e2207dc0fb1ef615947c2802500560664290851b019e4f341b28f891efe1ccc16f8f8f263a1e4a28dc51b0aca3e1407981d91ee614849b887510fa21d2c07d8f7b0382140400a8f75021e017495a8031253e52c40078f7d085e0b8c2ef926104ce3e3ca1a86f113b5146e29085651f0a03cc0ec8f7326e21d443e880fb1ef6070428092b504da146c7bf842706ca003c94f452181f63dec0ec8f73038215947c28501256a0d5cb638f7f1f020d94135851b1d623de401f80710e4a41e497d87d10bbe547228dcf8d089a3ac207dc5211efe15947c288211f1e17a43a681d91ee603ec28d474d8aca3e140ec8f7301e60b747be835b0e9a4dc2410c5211efe07647b981c10aca3e1428092b501e60b844109261261920e62f484ec8a430d9428dc1d91ee607042b28f850a024ad427685e91f1e49840ec8f73256a07042b28f850a0203cc98644eda81a5cf42174015802a3dfc2768f7b03b23dcc1ad851a802b00547c784ed1ef607647b981b900f615947c292b501e60094015819905c2208429080cd01d603bc7588f771f12055c244835b24e9148600a8f8f03b23dcc0dc807b0aca3e1402e92b5090a129c25684a10e7a3e1c7c58f890fa20fbc2809327084d146e28d8365002a3e3c2768f7b03b23dcc0dc807b0aca3e1402e92b5004a00ac0cc88390e6a210477987dd09fa14047be8f8b0a4203343188f8707de119c29895fe907315947c281d91ee600940158199090a122406694791d6246b47bb451b86ca00547c784ed1ef607647b981b90aca3e1495a80f303320b947be835b0722146c779816b092a12242988f8b1f121654956401589da3dec0ec8f73002a3dfc1b2835b1e45005600a80cb0aca3e142768f7b0bd207647b981b901e6066416e8f7d041255041c8835b1ffe13f441c8f231f161dcc9e687591f1227640b540158aca3e142768f7b0bd207647b9801501f70d6c3c940158aca3e1424b84ed1ef617a40ec8f73037201ec02e92b50e761cf492787d11e4603ec7588015000a10bc09c92449e4715947c2849703b23dcc0dc92b500f613b47bd85e924ed) (q (ReplayFast.packedGroup 6 0x13f49eb851302a23e2a1b2c015033205247bf82051ef603ec27e835706ca144c7c5436585963ac40028495045606dc7bb9479264e14746be800727961dea115c005019e1a52102c01503324a840a44151892a1f1c00280cf1d62016c216842f0896003ca3c877510090016002822b037e3dca07dc0150332052a057c5171f0900162158f8901f608140a88f7b05963ac41b28015033200147c1804108a210dc97d871b001a499428f8250800b00147c283f5015e3df4042842b1f1200147c28067040a0664291843b019a10e417286588a4700147c284a31f0e01fc2b2843d0bbe148a2b2c4fd040a05447bd82cb06ca3ac402d80fb000a3e142518f8700fe1cf43ff84a91f1652743c6842b1f1212ac7c7867505f20f1c378884b0ade3ddc2c4962c815f10ac7c480fb000a3e1410281511ef60b2c758836500b601f41049203294a4a3c2ef87850ffa1c7c21b8f8307ea531c7c78675015e0a1c1d4865a886f0104228938c885703ec0028f8500ce08140a88f7b05963ac41b2805b033212742158f8d07e203341728f7d00fa10dc94792030e3e177c9f891f31f0510de00284371f0910ae2158f8c8a4703ec10281511ef60b2c1b28015033249dc28fc35706b6536a215c42b1f0e01fc7c780051f0a03ec10281511ef60b2c758836500b619cc2f18437118a502c93b83ad0f1a59b221bc49d033206fc0e181b51ee63e2c7bb851f0b3a1612215c0051f0a50e42ef8151000a3e1410280fb1ef60b2c1b2920709fa096428b8f7281f708ac7b98485000a3e1403382051d6206648b78f8f08563e2c24584911f123e1c93e943901f6199c9a18f76885745bc7c7822b1ee602b40028f85040a0d9475f850f1f0610ac7c480a522e2523a215ceb1015a00147c2820502a23dec24384511f0e1cccba0422b800a3e1400a819929a1001600a8199085602b4002822b09fa052a215ceb1040a0d940a88f7b05964f5c40d8f8c85c7127c7b4422b800a018c171848f092a3e1c1158f8a85c708140a88f7b05960d9434a422b85c63e2424f8eb1033249f411594b909a108ae10281511ef60b2c75883651d9a3e3c7c682e50bca3df4939877b24ca1f4438d842b000e5b9a002c2e31f1208140a88f7b05963ac41b28f731f0200142ef822b1f1e3e34226881b259212547c38f8b014a10dc1ad8ef90eee4994906871b22c6000cb73443785c63e242ce84fd0fee265c0d592e8845708140a88f7b1ee60b8c7c482cb06ca066424b883909fa14047c585952d2500167b9820502a23dec1658eb106ca016c21b8f8f0bd2125c41c830d249a49dc4028005027208aa21bcf7305c63e2410281511ef63ac47c684a10bca113418689f925523e2c052859d09a10b8e10281511ef60b2c7588365089612249eb870483b3016c402928f25f64c5438d92a5000a01d409c825082a305441718f7d05ce3e3c10283651f1a19cc86a878f1ef10546032819902a23e2493e8f8703b210dc7c241d982a23e240328199093a076221bc1511f1201940cc84371f16127c0ecc1d9019910de0a88f8900ca3e341028eb103320fc406684a11f1e178416781c325910546032820505d23ac40cc8f8d07e2115406681510e9a3e1482c8f8f0e9e12b425382671f163e1c1ab81c3283214042ff96f300061f44392851c82a33ac47c6820506ca00540cc85651f0a180425484a3086e3e3c7c58f8704c609740a885230e71159610290590cd23e3a291c1c11ee508161028f7e8a3b112c9c64205840a3e3228dc71b0f82119215fd4e91eed08163bf820507e206642f185e51f1e3e1417082be840b081403180651ee63dec28d851d06b624aa28ec2051d62019c7c2844d00ca3dec2b283570a3a3de41378f808a3b4d9401f92528a37081475880651ef6019c7c280630aca3dcc00a81992dba0b5c0df881b2a761224a748f811f12148c7bb42058f9e3e3c75881990f7214747bd860905b2081498d8f7d0ae201f49398777254a1fcc312851b1ee606fc1ad916f13b9189675884531f063afc8b790b31f1514763dc87cf1f1e0fc47588199263214747c282691ef21594410451d890a0b7c1f880150332209421984371f12189401c920b04ca1472312ceb105be0fc40cc88251f12115433893cd271a1c8c39287f50fd6189426486d30b1214ba3dcc7b90efd2086758844d007e121400a819927fa01c47c3871b094a1f1c7c5842d2d6250649cb47b98f9e3e3c758819905b2081498d8f7d0ae249cc932871b0f723e1424b881a8f733ac4aa48eb100e20104970420585b20fc47588199019612142b8881b1f0a20947c486710f7208247be948d040a3de240dc44d0e091f3e1f88eb1033204d41708f89019a4f3425584a71f0a3e1c98287cf249e4ff401f8f7904d23dec93996e88f63122422193628eeb06dc7bb474f9f1e129c7c384ad1f1601fc03093cd090a083410a8f791efa0b240e1873b0f0a51823a6cf7f0cee0d943a6820d042a3de43c78f7c8e9b128c7c384a91f1612ac7c78365002a070c758873988aa016c03f82cf090a490497d948100720fd490547379d7e06bc2878f832e8201047c38f8d2d8e3dfc33b8a208e6712bc16583650bbe44ec8d98f868aff01fc7c345718aca3ac228dc0150332052c0a484fd0a3e0d5c7c586f10ae21dd4298851a8acb03647bb83651efe4f347c481991f02) (ReplayFast.packedGroup 6 0x2260448f0320ee0a6483f48c5880210e2345c0b70d15223e072809c90eb0e8c1db8d9290b7126c2384849892251ca420c51d0912545a41cc1a9009a069a411c053009e06aa410c64326ed20761cb90d2848b0e6c12296469037040c0bb480b809a51223fec103038a05da3a9c11b02b61d4c91247f786fe48d23fad4d31a151fce37d943c8fc332d466347cf8c7e190c18b400f801e223c3e786210c363a723e7c88f0f9e3a8a3edc5772cdd1f3e2e1888f1d51090e121862123c10ce640487990672172a3dcc64704724d5a3c7c4e109ca54323bfc665271d1dde75e921c8eeb0e5445680532e091d861cf81a68e9b1ad43a6475b8db6056c38b88448e9f16ec21a86048e9b39ec39cc6b50d72149c72b4737873608dc7864733897a3892396cb6f0aaa3892382c033004204ba34ac087094a5242056c0ad1fce3f1c1498fde8ccf2e4408d8caa8cbb1b9c37583dc8cb7422c82781551e9919662ad8e6e8c4b394c2af8e748c0339dcaf28e868bff2b1c2a88aae8aff0734af04571839a1e9a2b7ca970a962a622b2d2130b090dce35386af06e5148e37f83992851147e1ee86ff0a5d0c2e18583dc8927191c269442b8c2216a440543678c7e24b4bb2863486cb192cb7542bf873a506a12cc64320420af43258fd484af1b14365852e84a712947b442438c42173a115c243025a0d4a102c0e9012d076635686a506e106be324823b0bd5066624581c31009054683381831f3105064d68f37075a0edc53740af87320f82003c48b01ae11d429b81670ec249ac3f0872d08c6001c04740ad815a459414b912a815b0a6414a912280d30b843438316807303849da4015872a5c12007c8751c1e21fc70a400b80a25a02002c66d094e18ea001d2b5000a02cc00580151f0a000ca3c9465091653ea001c00b00720014078800f1f0e3ddc00a8f85015e3dcc75880ad1ef6000c38d874724ca481ca1c84fd0bbe52fc411400f815e3dcc2498491001d000e7bb80ad1ef602bc7b98eb102ae00e400280f100d2002c00a8f85019e01b40a880031f0647cc38c85df09fa5b4c9068822815b53040578f731d62055c01c8f7f000a033c97187230f2a02b44db8f7c815b1c8c3ca80391efe01a400580151f0a47744248f8e8073002c05680af1ee600140678eb101de03ac7c48f770072055c12b4069801602b40578f73000a033c758835700d23dec3ad800b06ae01a47bd814109163e2c25780151f0a001405980f10a1e51920a0c0af1ee600147588f8928f203bc7bb881d1efd01a61ab80151f0a02b40578f73000a033c75890d51ef200e4a3c8f7702ae4b8c940871b0f2a1d1c0a084fd1f1a01a47c780a58c02523a034c00500723e240778f7f28f23ddc339884a807300547c28eb1091612347c58f8f0c021cda00ac0af1ee600142448497092a3e24a3c800f9f1e02947c5400b815e3dcc00280cf1d6206fc0058f7f01d63ddc0ab825727e6002e00280cf1d62016c0578f73037e003c94792a50e9620143b2871b001602e40a88f83002a3dec1ad953b24ee35f412982050bbe01a4008851d22c63e1427e936a802b002c0578f73037e3ac402d8005019e003c402871b02a23e0c0cc8039007e3de41068005016e02cc0588eb1002a099c2ef80372d020fd47c38f8525923e320ccc00b015e3dcc0df8eb100b60014067800f100a1c6c00a8199248a53a47bb81af28f10546758804102a1003e00580af1ee60014059801500fa01fc000800d1efa3e1c0078f79041e5bfc7c181510e36499412990d51ef5054600280cf1d6200540cc843700da51e415f400f85d2088413a8005001605447bb947901da3ac403e8f7d001e000417480cf239a177c7c6867708aa01c438d87230f8e1f6c3ca89e105f23e3c348865d075a24c20a8ceb100f63dd400080af1ee600540cc8157296a4f7a005c0af1ee606fc00280cf01663ac400a835702a23dec0ec807d00fe002c7be8f87042a08ac7c196ff1ef20d94a3c8f7702ae09621b2c07f1f0e001403d8f75001600041ab80af1ee602e425796c701e206bc38d874722c613f4a038f8526e23e2c17bc5990fed06be7588005019e06bc0384259827a4954971422b83b2002c0008357015e3dcc0df8005019e3ac41158f7f01de03ac7c48f7708a2055ca54806e8457076403d8f7500fa3df40058357015e3dcc0028eb1002a066411594791eee0f24a5a92c284570014067822b0e461e547c6867705ee0a44771422b886e3ac20ecc357015e3dcc0df8005019e3ac402d8805251e1c6c3b2874b040a076421b8f82840b02bc7b981bf000a3ac400a81991f1251e40778f771efe4be41e48f75296a3c2a0ecc0af1ee606fc7588005019e02cc05880151f020d841b381d91ef200fc0d792fa83b308349904151815e3dcc0df8005019e3ac4a9d8357015e3dcc0df8005019e02e475881571eee51e40758f7f02a208147c194071f0a112c0ec8001001a4ef4b734205808210dc22892fb0e360034932825082a33ac400280af1ee6055c7bb824b037e033c00a819909fa1b3c420825906f23dd42ef86af0f4e0544287903882a33ac40029479015e3dcc0678f85286e112c0ec853d0afd03ee2c7856e815f02bc3bf8005015e03ac7bb80ef1f1203ec27e85170a263e147c58489036e0b5c11540af81f602bc1b2871b1efe08147bd82cb01f6)))) (q (q (ReplayFast.packedGroup 6 0x281e11f8967062228545048a07142b184c30e8a149413259c188823f14114d469a8896700ca09d413c822107025aaa9b1c7991f694d5e37e8a1ca6a3259c032838704f14a4637f839925210afe09582bea687190c31b533f8a6211c215fc2bf266f1abc27d53358c9247a250bc23f1d65281e30b8a06923318743088a1690fb0284037486390fa1554431489d913a155448c5327836e078a991c6fb2645454e2a9915292834c9c08a80590a4e2644b728940a65b04ac1ce932989f61abc1a7532780c6540c43c53238c8e5b3a80ec06500c6407298ec5a90c22172298cc0552b99247e35c86bb123d4c5e13c860b0622003a3aec75d1eda51f48da48878c6a18ec17281e88ebb221c3ae8f60a62b155459453138aa234b227bd62f09ee3e1a2dbc5b7041a175a986c47510314bfe54585209f7b3ef40c2818320613ef600181811f792d9e5b78b670ace2e0a956cd7f0c3e34ea8dcc0832371322e64092ad19154a0e03d92828a7314e42529678a3bf020c8ef92ff10354c1624b842ca2e31ae48b85303a3a213ea7d4d5d11f51424e0dd909307221ebc3ac8168a5ff1ac497cc4f109de00da201c4032d49223644687c8a5ef123433a84c8a5e716cc83a8f22a5d315442aa9250a5c735fc6e983a91d5d0b4610482d105094b8684f96b525094b6e2cb80b9016a14442c252d98c8617041458636a0c706fc0dd81b520c54b268e68636a587165426748a38736228a71ad30f03592dfe5bf8b5f0aa638d295dce0727fe4f6a760c0851d814ad603d9316a55f036ca8593f0961b02d4ae94b0b96162c3459852ad9936159c6414e599cb23a42954c55d0ab637ca950d4bd0da937766ee8555169d30968d396fd2299308623692a0927f24fc0014c1d984230943088c1ca54315d42a2529f95b62b741d18adea50b00f406c815900d94a0603e82c9251d49de07784d6a4eb01f403c8fd8a4e70df4a2b52638d5e139427395f9057d498635486ad0c0d244637486eb1221495e11092b6a4970e7c597839724962d0a92ac6150b522382927c28b0b825ae2925c3a91729365e2a68b76843f170410f41118222365a901c553249d46b62a7924a82f3263469e411182f6044401986cf235a05e499c80c9039a58d4901843aa4a7594401b85c121412cee06b8b3aa49f152c2a88b56a49b15445ae524b8a9a2d62922cb1f023629c2920d1ef0c69488e2538470a1f3020415d4d978d5a1aac0a281129673365c59c854d1669365e2a785551b2d41d633593ee96172c345854c4b845a08e401b4b0da0ea2c345a245fb842e17ec131832e961b0edc5864b3b88ea121c96c4a8b8a4e2a2a569d69118952a2e87c8ad30d6a0e5c1cf8b3b0aa6155492092231a460c74b648a8aa4830e5c1cd8f92a4470ea46a14b3ba4462c9c1d48b3aa44715449118b34a4530ea457a52238aa248761d48b208be31adc2f85113a862350c2a98b20a1f314a41cf953895a70e7ca9746678cce2b4a5bfc5510aaa2dfa636d3e318d941d61d483a3163540ce819895120e943d687c90f50ce6444a87cc6770ce243e2901c5fb06f147ce6e48d7307523a928f8c3a91a914776ba684faa3ab31f408d8b60a3970b5c169913ca367473413382e72dd53e4e6218c550752326a7b1cf631f252d465a88b86a35b043c0bd51718d761ad467a516f8a9a376a8b2c05109f5458e0f4863ca277188ca00473389821cca069c1b101a51dde11f877693c306c44f0512b892a5ac23aec4490eb9448e246932c9fff1aac7ff477d81de1df240ec6fd1039381e2448e068e9f1b2c3a7422b873608aa034c0ef00d143ce0e39284a1ab084cba74f5b81b63d6a869c0d12ebd3b2601d8ec8a1631b2cb8650a5893650ea84fc1812de1269e36989a68ffb06443fe507f8c824e92784c63f1e113e8e03c8fa2a0f3072c0be5077805e5222833d5312c99416627496aea0ab0cb4b3150438c7e5962810c6b929e53ffe27795c49fab1afc9114fc781b64ff27cdc01d21e5269e35a89a69f2b0cacab84f8f87ea35626fac49d1de5379e6f38dfb0abe37d27c6d5572cf93c8679082789f170394a014f8981ca410a2bfc53d0afd3e1e029922881a7034cba943cd83720f327c2c05107ee1062507c445141d274e35389d29f0704a409188269f030fd420c4f7f8c961a82407c80f23953df632391e88acb07242b24f7b873e566a44bc8970da93de6a3f86d688bf117c2414f7784c64e0a09bc6c50b6217acac89584826704dc099925e9eeb0b9c13c4f738c920e5c18293f686170e5c37e830a89b71adc07e8409214a20f426d883a9e83089c4fb477d89421df279fd30702913cdeb57846d019a3c9e2bd966e9e4718ec31a8f0b85ca19b2781c64d08553be682a86969de71684984408981123c0c7ca4ebd81d607fa200d63b08013ac609c835e9d5314b45f5cbeb0aa22f9a751d4e11e4d3a76871907d02ae3c921bfc37f277139e673c8ae09caf0c94aeb45db8c82176a398c04708221cc40474339844e0ce2729c22710121e6498185ca9c1f089c6c9d4bd245535f60ec860686070c0c37e80ae998f4d349bf4a6f8a265a1a510c61f0c3a38621f2c30f07c9286e09484f92b3927e624493e892e306cc0f1468582ae25c2340c6850d021bb24f0c1592ded27762898ee893b30c74aa249b781d65bea4d6c6ff0dee0e3a4cbc0672ccd) (q (ReplayFast.packedGroup 6 0xf960fb83e495c3025420c494995c215545f3489182a63bf243cc32311210f8643c8323a69a252419183b726620edc58f432392920c8c0bc934d16aa4d445aa8e0d0d761bf42938aa31be604e49bf883d0daa184c70983112e3a31bc3a981d307c21bacb8f537f8f323ed4b8e8c6e92934d344a453518aa638129a6c1792dc20c8a922c3990fe546a623786349f4f379c2ae85671bd12c3e4578fa686470c8c448ccdf1c320edc69d48799c3236441d68cde864722449bf8323144221e45878c6d2352187435a92a3153d2c3e19188b526fe22445a793510a4e4d32191d37f112249145878323076e1aec5aa8c6f2476046c5514b0fa48a33846178b0f2386046c5315245996230f435d831b248a48ea9bfd37f116a28841db8878a6ff22440bc938d26fe4e5c1db8c6f2ab22fcc1828de50aa24dc4702539799c23374617957b17620c149b8927aa71b34d469c8c3d1a7a55ec5df830526e249da9a0c1610ec122469c6889126820edc9c7cb550aaa37929c6c94911234e349a08179076e2244459538d82f2224493d537f99b60edc7065341a68205e44489276a6ef0c1413853718dfe07d4057536d870e228a43cc87919b528867068a211c2d21d6334866b019905e60bc8cc302f221d468d536b8cd2531425193ee82f305e41d1898d19c1237646e93eea6cb07543a95361ae9a44926ebc5551bad2d1e2a98c6490c7218c5a344db8b52136a518ca310aaa2a525a5c4e11db12d1e5a5854d168d4d462a98dfca69b382c5a78deb1536319c35c96ca9bb714b45a6cb4d0aaa154c6ed4b4d969a15445a35341963e4cc62aa8d2ca65f0bec990c30701994c6e6f1855516a54c5e59985551b054c4e0e3814ea60702e406481f8a5f3031431e528b803e0a3a033c067035549f63d3827ea4f733642a88cd4a4ef4c4c69952738a5a4742931cd830aa23622929cde10aa23802103c2071bfd47ae6f185511c05477e632855118c14746aef8dfca3735a1cba151b1ad065d0a45ac8b51a75454e0959272a2530b847ba4c69a56231a23c7c6ab0f1d22f606388bc942b0c3c50a44f781ce027200cc01909ed449600c93029d8300647605077803246e282cc01923bd407600c92f89f5300647d44fe18032494a7c3c0191f0d3e9e00c9262989700646254f8380323e0a79bc0191e6d3be600c8ef89f3300649974cc78032331a50dc0191435091600c82448d2b006434a4ee580325072413c019104d3b6600c95fc86070064181477f80321dfa766c01924f9002e00c800a9caf00649904e3580325bfa09ac0190269376600c9636943f0064a104a1580324cc21aec01906b9282e00c97509413006476c4a07803249ea4ebc0191f4d26fe00c9058933f0064b40499d803259ca4ccc0192d29264600c91289317006472b4967803259524a0c0192c9124ce00c9650925f0064afc492b80324c6a494c01920ed248e00c949285fb006417e491f803250220f6c01903d9246600c940e922f00648f540cd8032033201bc019006d241e00c91d091e35c6c40848dda40e183a45ec01901925d74a0e48bb8b725b1245acd350c3a34e2448c3870a4521e666e861d19bd218e2aa854f1bb11cbe20b912509f512e6b4780e7062d108600c92f92e5200da1b2c0c50d61081e2a88dde818b00649a640c38032581a060c27d06c902ce32186ec812f0e7c5df4067ad4e06b2022c045052e081c046872f0505019600c81272cad018ea61934080b304040a54029a9de052a00cc9990a5a0062013c6f9072a0d3435486e4804b18447f0401992ce00941cc80b3004e1bfc0fa86ed003200a40958e3506a900a600c8967004a009c0fa899f00b22504478401992ce0e1c8d880590702245c18d899f0d764d440128399004e1bfc37681f5003200a2013c025133e259c1cc93510032009c1c383d307024ec402c91b1122e1aec18d8029a47a0454a2a81ac804f01644cf806300ca0dbc48b86bb26a2259c188899d018a49dc49182e900ce009c843907d1dd6422c16b80dd09723b34bb08f78804f248c031806506de245c9a8896706222674062927706b6452425f898a804b0094293915312450096012809700c6218c032896726a2030443c836f123e0c44448892e804b259c060886300320094097935100ca0c1401386ab09f6435413b4027812e018c431806512ce4d4400c8025018204bc43c950506de247c18282e9018a030c0338029004e4f0c21086a709c60a3c320947b262e192c7bc44218182218c4b393510032009409788792a0a10849e148a78c3a5562431c863012e259c1c0891f00b2030448b889180b2229c95191b0812f006401280c1025e02cc9a88967060a025c44888dd117a241c08d88b5000503069a889670622019c032838701820054772897d1d6a22ec50f89331416246480e48bba6a2259c1c3839501820d54032806712fa3ad41108ee5002a247c503901d12524d8449540c192ce019403193830032259c1c380b326a20c1404b80630182224446e88bd13ae24cc09c8f99116b022c4df489d87d21042060c91f0db2210c42287150e2e2274060886291630fa494540c1822a259c1c38395018222c402c81d302b604e44c848b192ce1dde37f83de8183259c1c380b301820194031892303f63a74a7184f90eee154c9a8896706220ba445d88b1264a192c2f496df1169) (ReplayFast.packedGroup 6 0xd52a61cfff125e0d52061c387072a1abc27384e501855306182827aa8a707d4b59810304fd4ff6682855119d13f6eab9956489bf02d49fe42bf89be20da123c6e70dd20af211ac12b057e13ec123823485630ac4a294c6798ce15547ed54bf9c9615545c94b598a962d62a5ece3d0aaa2e1aa5cc3f10d4e570c4834cbf863632fa970c1fd03a14a6629b92e0999f0e7c04a87b8997b32f466746258c4a157494c547fa8fe2c429f4c31104f609e415b82e727d152a66018551182d52966b785511a99527e6d1947d87463532772c5591dc92c562bb8f9880cb049c11e822f00c9049e1ce93c906aa049c4b34065873a01944b3834e860702d405c81f106052c46a3e8b1084cb07bc1324b119622154458a549d9b36155459e4e758a9a154473a4e2b8c42186c5c24235846a241a191c6d306452d7e7158b5f0a9a2dd2715c5550a9e38aa5a0cd9f0aaa2d02a49cc7b160f15545834fab882a0c9c7ff4f539c8215545c5424f9f56093c7a9844f1eb95246b2f8f4d089a464aa44ce810ab6399a57dcafb0a9a2bfaa40c5550a9e338aa3ec55328f951fe95c95248af713842a08547279a15ec9f0547d8aaa339258dccef0aaa2c6aa3dcce70a9a33e2a3ccbfb0aaa2baaa32d465146d51cea068d66a8d7154467354658aaa2aa258bcb170aaa339a249c4930b49517e1308278a8af31542a88c4ea8930404a0854298ba25d6aa0dc1d900513aae05c8316994b013c02981ac8b6b16c4a6e83f52b09141e20a941a87f3154464b40ed87f203b428385b5194a50a4709d65b1af31904a7c45b5847e16d2652cca50c2e569a652cc6b0c3632921fcc3f91af2188c30b85071d561054b2d8e131d6608846c98d369d5741fc28343f987f2141a6bcc0ed0a0e0fc43208eb320fe53e4aae8221283635e430d8e171b2634e26bcceab1b2635e2a1dc6ff23cd4a4611f8f0ca0cb0c1494846498c9241922dac5b50dd63c321fcc6cf07e216cc3208eb320fe31b48c2955d286238d41fc8886a85316c413190b12c861904a145431848208c401b542987e250862f5955d048200daa0ec2411d654b4e05b92d2a83716c420b93a4a8330e74a1640ed8a0e5884076540f819212b40fc85a484cb15dc2d240ed8a0e191413289a301da16d41d087f2a7ff153c2aa8e28a49b155457c4c6d8b66590a331c66327892df68eb90668b6b55741f8837d064a08fc2eb83510b6a3ffa132c50713462d3413285071346186c4c5d24d16f9245e48b85b51315099628386452ab656fc63680570b621b341f8826498db31b42834265a9f2561413293a498db556cadf80570b6219141f894f909c23762582cb050aaa31e2283cc6d0a0e50649ff940f1c76186c69a4e3b875235c25c2cb850aaa38eaa0cc50718da184c3108e131b1a0ea469b540f9b8e186c6c5540d8aa235129eec3a91b8d2df69ee8b7ca817529c15e53f18aa2391a70fc5511c3d4f762aa8e32a49b154c9265383803a49ba283d3830a0e03b61f8838106224fa49ee83db094203b40f78f7501994e0e9f885070dfa5c741c0831129ca3ccc1ed93dd0732484c07681fb038a07240e393832d760dcc12d8543208647bca04c4fb0e0a11c2a00c4e10a494ffe706861b1d41396672c8e72a7e30e049f853fd83d60e640b793f7907249bc13f4f2789d23c9a9f9c471006a0a3a9f8c50706224fa29f6c1eb07bd4fa637e865d0d1d087610e8638a7c7134498480ef07b54f7e481975710d54f7637e93cb07b94036271900ca7af2e2c60f808b1c814f4605a95daa79b138c35853cb8dd65b0a9e3cc7f2773154464d53a5920e37625b3c11b16cd4e5e3759696a71b013416253518d5e0dac292534d95160b0a494c02112513ffe096934c9db316140e685469cc7422c0ab8f4c9c87133426580cc9bfb145c75a4df780ae09d264fc5870b4931b62838b518d9a098c4da4acba6a236fa510c4e3271922d624e88c48a0f1b4c0078c9f0a0e1b3c56586210da60fc4131838121623b6451088b5272e31b2283c5070da6003a3bbc5750199141e565861d0c4237bc3bb82630d9a2b2c30e86210da60fc464f8381144231b476c85071ffe37da3bbc77715961874b0a86210da62a7cb6588b48a0f137436683710ace1ab42834777993e2b2c30e8b4f0eee2d4264fcacb0c3a18843698a211b1e0ea445a4b4f8da614ba3f8c37b2a11141e35a86cd2d5a181c20d864b0a0e1fc4a984acb9bfa149c5a78acb0da64e947218b8695974f1c5a78e6315961b3435c93a5170e098c1c08d732d964ee464f53c7969e47ca9dec3a91ae54d360928036969f185c5a793a5170a1b4c721c5551c85319e5b8854d16b52d3e3118deb0d724d343668623274a1b4c1318381169e22d454d96cb18ce4ee619283709fff3ffcb5253b799462b34b658d76a76b2cf42a78db49afb1b341708d7ca74b37f43bb91f31bfa4d343bbc39903ea0e043bb534d8c461b4c9a6539d8a9a390290cc57508da150269ac3a91a6937f690c8dfca7330994b56537f8b72376290cd2190aa238f290cd53322a61b4c9bf92190702188c3698263116a288463393979b26088413b538daa424d9a9bfc5511c854866a94921926a315446cd52198da60ea42a89218a69b22d451083a91b153b6619280151db24cc608083749bfb37f43118e8c9dfb157c1bb4ed9925e22b25f3c4eb1db1))) (q (ReplayFast.packedGroup 6 0x2d2c1ca838706ea08bc11e954507ea5c7411f84cf2b390dd62dd837505fe0e1c5044ef789f2093a5a5c38706ea0bfc2dd971d141208fc26795a69413486c13b832704cd16ee4938387004e0e5450484350b7622a41948327298528264938375070e009c1ca85bb11520ca419394c300422d2c1348a0896970e541c3971d099e0d5427c95c12b7d0dd61c3802706ea0e541aa822f26da0e541a783290d5a1aa41aa84e103ba38d432e888686eb0dd41c3834304f50dd6092812d124e0e1c013839516960dd24cbd4cb132d380e54b8aa30aba2a62686c3b714752f9e888844b221d2b168198159202508261048ef6953716e4562486190be3b2c223886100062a6c0c1901a958b4a9c5f38036953f4f147914a9ba05a111c81743898b7222a2013c02715360e24ab2932c9537009c1c385230a5d0b7e16f827a952b38546f184bf1c05009e1c3802692a3254477b49d38cc222ea494ca9f152a12fc54c48ab9ae63a941db8d0c841342742289094818708247fc4027872a53b41ca80c3158a030c11f96d5072a030c117851f004e532c45595450b7e24a41ba945f12fb522c32e863a925316fc1ca832512520f6c1ee865d0dfe484c791451fa996021c1fb9544804f08fc01380c305fe0c3c28f8927072a08bca65954507ea00cc43c948d0cb25d7497c451f818613e400a40c39156009c1ca907f018622b490d835504f609dc49386af064e21e409682ff061e551413380a5240e11ac269824e8187009c1ca80c30a3d0dd61ee8f210dfe56c2052c5b9080e180c0529162818708bc11e907f004e0e5418780c3010e481caa2846b09a6093c43c80c3072a08bc11e80872a8a11ac83f9207061e134c127802704d20bfc1ba8033002a52341b795570a5e5b64a0886e70b490dd6b8b887881870c3c17f8269045e08f44558027072a0dd449380c32a8a16fc203897d2d1255c24bec5bf080e0e5421980cd12fa1b9c29781ef07bd25f6b44863a86eb0e5400a9725024a5234aab86e706ea5b641ef4375864a0dd44e986a5113655c42039544915708dca604027872a1be4013852d119a27fc9dd83832aca1bb4110823d045e133c35386a5115625f499497092a8a04941348a9b240e18ac237824f240a379c0bd908d22d6433c9e9914a9537101c21f945b24261084ae68de729fa2a6aae6c4cf09692b1627c835495372a7c54e8a9b004a2a8a556caad158a12f45535571a40e55c20fbc1f710e9572e903948f125955961ca88cd0d5213e41a7446988d20332954d5651e49420e9549082ab8b055484355bf9cea21e2ad8cfa707b5569e32c8878aa8b259caa24aad89761304556559d896a21e2acdcab323451cce3008733098257b28ecc64323b13fbeb3092fb01a23fba8ccd2072b0618f2798c32315413ca679485e30bca4662794d1450bc2453a78fcf1f1e521784798559190ea09849f7846b01994be626984a11d9a02fc97c5571a91e18f2ab2d14508964522002c0050c6d0b96172828eaaaf55448fc80050b7e482aaa8c6370c72021c06240278712009a78fc5e31e3d5506aa09100a5cf446c7e5829722794aa606d82f925ce01b27d3c0b7018e07ea6f3cfa71bce4aa47025491807a00ec001475d81b2079a127c24f0eb93d1e25494069d0b09acac244b5896a3a1422a844f1e8d3a167a8845123193996742861f1cca39fc2b38ea69d0b39b474285671d5d0f9637f83e48cb3524432c55498a02466232ccf51233e112c8cb46018cb218022ddc6ad0b7616f4aa2cfff069d209641285a49cbb12ec72446019cba3a642b386008cb3579432c8600aa83114487d550faa1e467273ad49129dd12d68cf8f4d08a64622122c245096938ce362838b0dc9287e50f89332141200640086d69c5339d4714854b1c654ffe9ff8b5caa7b2dbc5ab85530a9e38925fbc1ed1071107e5fb8555083d2fde571854f17ed2c96a9e8555164954f66a0854f16414c5698a8d44aa77518c4138dd8aa6b1adc35c8daaaa53088414f54f3a56e32da808c2212665235e08a88d68a6b021404082c285fb14d417e901101992c962a68b2496df15542a6855116dd2bee57d855529e52d1e5a38af8aa3b02c405e8316a26f0ba489b4dd79bae2d22a8bc54d14ed049e99688af082a049a420c3e91081542e2938700aa0b541471e8e31898238c2a82c551097a3a32a80c4471ea10b7e16f8266a967024c0665481ac0a4bb2a33d4812e8d4d4652a92f78aa2294a976cb0f25d92cde59b85551b294a8e515855514a508d611f8234a2af50b42974f37ae0e0af20b6c14d029e042c0b64b59a9f210f25abcb5916ad091620a841709f20912560c423232d28de51b8ac122ae36fa6bec2df1af9286e354935093f3038c97b40fb891603ea0f2c0e103c9250606c89f8846b2504457823482670174099477989ea286a02fc05f0ef1272e02d94668ff306f43fc44e989d23cda420c44b108109164e5824496f71aec951499181be52ca01cc1b7007103ee0db80fa800f06f400341e5836e07921aed39306b9049e4c88126967b5d740a7440d881a16ac2e44a37967a28dc0ef8b7aa9f712f48e754f38a9e31caa77d18d232e110c8cf497dae620534194897c928322bc4a054e984c20bec13854e383da069aa6dc64b00c5535e35784e709ca24bc1a84b45968a15546d154d1873a5912a65c23d00aa) (q (ReplayFast.packedGroup 6 0x4c541db8f52917322bc58d947d168922be45783b7075a3472457ccb307523312451c5b9200a241c45186371dc65a2413848a38bf209da440cf630486334239fc1db09f516ee20c974d133e16fc1a7458380ca009c1ce82e6868703142dd80852aa10b9e58595372a5e154c4d442b1972215547244127919240742a1409f9e22160c87d4065813e57a404f82e70d5a226c032802111462204193832908420b9c356889b013e019401082370686049c158859903590ac6158873f24dd228ea68809e910b08d4b25827291030d0c11b86698652019c9ae926f016a1e9a173c09f2bd2027c45188851f1e22140938881013e009c75a891505ce00bc194814d0cd207b47d448a3915e0192442c12b013d2206293812690c33a4c2a88e448fc316a42f694470b951cfe05b8f20824f027c0138127295e0192093c09f024e0fd499644939ade37141d18d0a869f3c8c065897c824f049c9dd8493013e4cb4a65841902562c3c1fd88a3069e1aa437286e7110d189e05b80b90cd916ee062862f0c4e02f42dd46ef8b7e404a11ac2e1062d049e013809f295e01940938235004200cc01a809f265a18f61fd8ff88b0f44a43368eab1e4108d6013809f099e08d432c83e08927027c043806507ee4cb221dc73f0fc20edc65a8d1e880f22e422a95131ebd0d562378406869b471c54a42458b465b3a0ebc1d703aa370a0edc6ab1136241a090cac703b62a4204fc09f0a5a027c1228027017602c40fc93d5017e149c2c3834d02421b9c249434d804e091405d80b103f210ec27c80bd005a0d3411f95c10bba18f21a6c245005e02fc01380bb016207e421d809f0a4e10e427c83e10dde134c73a4245869a510c1938027013e08dc296824507c20b7c1aa85a30c865b3a1aac23729d2228c293973109f2510c1938fff06521abc806864302f61bb420585971cea074413d843326410d3604f80270a4e14b41a68355069e4ca4110822f047e08f435783290812267c1f0900919a245c41218c66869b027c09284f5069a5be42cc8543004e142a1a6c34d0ddf1fcc04f434d89f20d3411f85da869b04941a6892f004e13d4806850b964a2ce41d19466869b027c285834c8a3f102c73a450b8a5a04b419382df12ce1ab4354802707c2149c27c84f5024a4034285851f01de09ea2c1c44721f9147ebae84d301960a3c97c450b804e39d41fe843304f6221c71686e7193d027e013809f27aa52dc05f80bb03fa160c28594fd2976254ca5589648a1722142a58880887752dc7d443078a5254e217dc0cb1d55027e04f96d1013e510c19486af064e228c0969545201a05ec3218237004e5b3c3808529029a15f413b92e104f60c9c17d83071c66099a10ec43b298e50e4065821c862720d42dc8f090cc2448204fc6ef0c7e504c04f852e814b5504788409f8dde14a4052822f047a55142df8033120e08fc01381fd201a0f840bd90130a3e0ff404f8861045e009c11f852907c208f448383431536142c05b83131e41404e31f90430c693fe64cf904306cd142e2df850b09f2101c73a846b09a11bbe052822f047a551448386ef047e009c019814d03fa3fe47d4500d8066249a7fcc033029a16fc0fe834316961ac429781410d8a15f4a7e816306e91bbe01380a5045e08f411f86ee9f57372425e8d9a9c5b031c05a83168ddf07f471686ef1f53540c0a046efaa8a027c01981492d064ea406380b5062e21ac0fe8b0b0dde558a430c861161538b6aa285bf120e07f41a18a9b0d621b1c007851906ea050231ec317215102961a68355014a3eac2ed40a5869a0d5408283271ffe2d2c0bd86ad0d521abc01380a50c7e221c23591f713a618f4b98857d25c23e6471686650c6e3b8c1384e2d84ce09da31ec34d0d5e1ab4354863f110e47dc1aa81050a520f8471680b50c7938b60a48583280118f61a683270d5e1ab4354863f110e147c2688e74814b0d341aa8105064e3ffc5a580270d5e38b405b80b501720a3c0a485830c7a0504267802703fa3ffc5a5858309f2029421f8fa8814b133c01381fd04ee02949038fa9a9fa39d46f3463d8d5a1aa4a0083fd086a19b431e4e2d804e05041aa834d064e3ffc716834d06aa04141938fff169605ec356802703fa5cc42be94fd25c214bc27c8de71c66133c73a8e59887e59fcab84e3390ea38cc93086e72b2138b61a68327004e38b421a82de9c5b0d5429484f91c5a0f8216fc2df04ed38b62678e74969711bc806416382c61802504d48d2aad25f61478004924f11bc804454f96c2153c716462591363ea22ddc5bf2aa2482c3364579ab66150a234c46d0af10f66722855517190e561ba959a870f3c9c23489be84ff0f6413f43759ea244140ab908e82c7058c1ba8611275a52221bac6251d06156c735416382c6184472c41638c4a3a52013c0270fe20dd2013c02706ea0e1c093c23729a1009e1ba8387024e0dd41ca83872bd20c9c356802706ea0e1c1ca932d29a2147c0b182788b2713042c941639dc625f4173863c804f058c2dd8375070e009c1ca812b265a0d3ca65841907ee0bfc1878329056226fc03345bb870e53441bac3750a4e009a1bac375002a0c9401390a1024a16ec49380b1017607ea493c775018916ee1ba88ad070e16ec13483da8b770dd419280270d9e0e1c1b8435ba1160d6c8a4437586ea14a40134375924e) (ReplayFast.packedGroup 6 0x16ee5e085838aaa2b72285c63f13a5101e0e08f8c86a75bac496828f01964f121a5c09324850d1e35c889685a34c7c94a82d0860f16e446e42fd90464d7211ec64705f908be68e85511a4507b62a9855115c5008e0f697190045068eb518e1880cb465ca80918c80470d4c011915300c904b671f85511d1d049625e8e308047008c1a9823d024a04b49ea8065068e160a011c1a30046149c18341a386a60194011823d034618fca69822f069650b4a9c422f86a6019439b81a30c7e085c11e812d004e049420380c50a163fe413b8881049e218a0edcd751d4d068e11e812d06a601940928407018a1cdc50b83250b7608bc72c81db0d621b24297835300ca1b2400782210e6e04941928023004e228c125836d157a0dd43778e151c1638640d18e10914709e471693068c7b0d444be968f04f116ee03287371e1a1bac13b835184b6097c4be423d86a6019439b8a17246a50ac375822f047a0d4431e85ba86ab0d5401b48858d5616fca8d46ef8b423bda2a7c54f0aaa365a31cc4e123b91896a7394fe872b18dc31c85bf08e1008e011873703d90df676890291e1e0554834423f955a24a2011c02303da4a4437591f5004608fc0f6837d09f250aa1a4c03f0a39044649f903480470d4c088802316a20192011c885045e08f40f6835300460d24088863f0da618f439f834b22ad0d2619292f080472214117823d03da0d4ca8480ed064a04440138331069218942df8527083207f439f80231ffd0d26771823d045e0d241a5873f08325d3437743498c7e48d4a1680272a1207f40ed8125080e331c3de83490afa0e5231ec4192e9a18f21aad01d06a91bbe71a86ee910b07b41a9942b064a4f240138331110a04b409290a1018a02c405d81f9004522160f6835328560444013812d024a221413b88818c7e3b8c44095508b07160ca15488583da0d4c28581ed06a650ac092812d080e03140888325279200dc8098b4b07ee0ff473a8862910301a413d47bd806e11bc6634587aaa2021406291a9006d101e05d889b02965aea1a7d41703450d1e117901d124e24ba088c1ed064a0d4cb8a835303da161c1178027047a2204110950901da0c940888125068e428406285270f790d1e59c89a70daa210c38a883d10120d1c2038f96868f173ca258b5f083e0d1c9ff41118442542407692350dd61cfc204834f0222269c36a883d1086202438a85cf1f2e101c9da41118222590a203ce3b080e4ef2440c4e327aa161c11e822f03da0d4ca84900d2a8a3ffc37585bb0e7d21b62048efa8b0f07b478686eb06a650ac092812d2a1203b41928027068642842c389a70daa210c38a8b5f1672107cae4864b2aa219a677182768b0f07b4786835328560494375812d0686226c2c1d50916963ffc285c25b04ed124e35c86b71cc1101e1d4864d2b922f221c5c4ad1e450d4e1be81ec868f11ec8e741ed942e0d1c0f6932306a50d1e01381ed06a601941c58cd10c7e50647b18313197a03f4204942d0a160d1c4814353804e0d4c1f0c4931352332a1a9c587067f154445742738aa236520ebc1d704e6077c5c0432994663b7a139ca9103ae2d0a0f6ca1703d909160cb934883db01941c581ed004e09cc9768244864f50e42c0863484e710240078582848b01941c5887900ca0e2c0f68027001e160c7b1840f117108de065826683db07b411b8885073a2b141a98329064e1aa4013806507160f84139886d1536190cb67936b0a4e09142058597029a501c0d68b17080e025445184211cc907b60138065071622145878a9b081216e41f081ed04420cfc35886b3110107b6013806507160f8444282730a4e0e74562886d15360d4c80a86a9064e19a40a681ed0842166454a8b1792a205020f6c5b910da00840289585035a098477181ed23325312562c12b11092a6e9768884947317f431a48ababea39fa13ac25d04e9022604481551d71228e31186211155221601388a284e701941c58273001e009c44292ed0812160a090c121147109ce032838b004e09cc9768b0f04ae14bc1ce812b23620f8438083890dda5d3419f86432b9e19a47938a9b152b2a546684a9b97ca05044a8819303fe02dc07581e90159254656289511dbd2a56311862123e519a61ce866900a2019a2c3d4a50aa2368c1d18cee84e754bc58883b722250876a478ec70d19085ea1c821d006a1bba032c0650dd61ba41398587042e2a541cd8a9b2daa3ee4ba682df2d1208f471a8cc6953708fc45d4a958d1e3dd479049dda45a1a9c27d4217842e161c1a848bbaaba0b7a2c1ccbd19a23d8c77d95af23c1085e032834b0b0e160c29685270da209dc16f84f5042d221601382e68b0f01941cd831304e50d3e71a8343069d0d4645d84fb045e08f40ed43438b820d0a1a0d68f062d09ce032827306960d041cd822f047a1cfc11f86eb0b7509ce2c3834104e613e41a8427380ca0e6c37580270d5a0c9c4be80b72d1e221496482728b0f019445d8125025a0d041cd86eb004e09dc8e685872aa1259eb4189dd10d522ee99b83508683285c03286eb200a0e6c1a094d709f622ec11789652e9a38d24b2c5b920ea522c31d48bb80ca0d04375900529ae160c29380270b720e6c1a886a90652221c0a69207117609ec33591ff1f51228e585855511710d0603286eb069604b41cd83411146097413b4915962e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a662c184db0aaa190c33480ed0a4e1b6c41e88090b921a641d48b8f0d9a098cb088307297e192c031938e8c171554204840f0c1654bc5b796e32385182e431852712060454b728b488b0715542a886430cd203b45988b2710ae210c38a858301fa2cac36682630a4e584458f830714022cb22c1c40f163d107e3348eb3135203b499995590b06136c2a88555083e2ba43898575198e1b342dc82630a4e10e430549a9914626a41d48ba69353155457a48a3811619a445189a90c8603b42aa953715ee136c59f86cd04c62d1429388571086584498b83070e2a2d04500c64b124126a62aa8b1c914719a4076808b0aaa2bdcaac8ade8cd319a44d4808b114526a604588ae92932c6c6ce48d790ae210c38a88130b5203f4ac384432079228ea4f8cee913318fc44c484f8d56150a334c08b0aaa2c2a284c9031ab50af601195248117022c75982bd2a651206aac8c168673008c6568d2319510af615e86130c3a022c19c848116fe03b431f971f15562d745bd8ce88903008c63d8d2318f10ce604588a2857b022ca97850901160f1c42b883d0f524ba419c8397060a12042a98b5709c6190c8ec9113057a0edc13e8289162250541c081610a86151c1ed80e50d29120604583c709010ce665a88090cd2154c5ab833915c519a64048bf91c4a0ce619c88d729e1120635a8481154e5b2c6a145098046022ca9241ed897a409c056c6cd04c6192c4278456811702b428481ed011602b44568eb30cd21b3413185271606319ca328f531bba4c5466385750d6a5b2c2dc8439170e26a45ad46699d6602b4076838103da02747f993d717da19a4a8349158702098c7bb962b282107b60568509011602b41c080ed115a149c48a81ed12925564601855515e1252605688ad0a4e03b45008d9683db269c89982270dae20f40f6894914862ffc5fe8bf50b5228a63269020922b02b445685270116245457d8a01998e16e4a8649158a4e02741c080ed2b6a20f4421880903da1c5450082e9160a2454ae38c7a940303b4515450987025302045ceb3015a22b428483810622149c0458b031402269c04e8c6728ca2e146ee93152d962bac5b484230aea10fc514912c8117022c05688ad0a4e280428489a701da2b640f6917e95b303b4abc894914862ff426d85ba9487215c41e88092af2155492a8aec811702b445683810622149c2848a0101da02740458a2b90ae20f44048d9714562b62500c311140128ae57e8b0501fa4ac420489030e0a10f448a8c61084628a67f5829922ed24562aa925515f1022e63f8b091756022c7f9450987021bfc79940ad815a3acc28486ef122a188c19149159d6652f2377c62106451a760118afa8a133acc48a80ad0dde28acb0c8eb32ab2149c8b88af30dae20f441d88090f321e6c34e850906451a765218bb31f6a2b8a284c555204e018c5148adb15ca1a7409c86f10a112bce5dd8af116f62922515d619015a1bbc011852715fa2b64759832314562372132c30f05fe03342698264945744d436b883d101215545dc806311c228ac579869d02722e02377c0232c32584ca49917f0f32394c3774d9790ae20f420f8e5315f502b637f8eb3062202b431f868f0cc21b4c7158878815b20740568d238cc218fca194387805e0e1a663c4e320192d5e5b78b56931719044c54cb58a9646b2132c6ff04c9306e35790588bf7008c2fd477982461de260cc0b9281d23260119366884323242104add83724a0a4c5c0cb25e507b64048cc6815b02b47599533015a54bc05695af00460f1c60c81ec815b3acc056802318ce56bc36a883d101232d466340adab5e1b5441e87991316192c18880231d66306c56e8d230ede15640564c1bab5e1b5441e88090046306c663cd971ca6331a6cbcc7f195249546374c1b9d66008c4c58c1b1a47192c3b785592b5e1b4c293886b283e1b4431693cd0632043c56c923d022a240c64fcfb9065d306e4c5864b0ede156418880ad813a507c31880ac9317262c7598c9f1835331e6118cc717e5306e0118c1a83db1b540f6883d24a229145d09363176d262e64f8eb31315332e31f868e998f49546014cb5883e319cabc8afa993f1fcc1889396983754bca99841f183355e4a924add959a2e2c6518fb51a1d262e27195af004654cc56e85a913152b7636a883d1012172420484fb022a549491f9112939b21ac88e93de813b401c4e6888f26a602744818adc97db03b442b88430e2a30645fd8bed18e2306c922947898e3193449048ed91da53c25dcce53174f15545844b818de20d1a56ccad90aaa2e725afd3d509c637622bac57508da507a5a5c15520dd2bf6638855515f92ce620b841512665d6a2edd3930bb62c966368a1e96370ea46a34b1789f25ada331c5b30c8218ec33196ea943f105c20a8a1e961f00740948066955b4e0c5564aef83ea0e649fb4add8dfe169429395fe958b42842974abda06e594a556c1f528a649f254dc1cf10d52a561e786ec948f07ac1ed445990d24adca0a804901ee06ec22c4a339862154461a492f925e326a50bc5511739274e63f94fb18dd26a6a6d860e925f0edc6214929897a56ac63249279a0e35ac1db8e9891bb31fc61888b9876e30fa451c3c725d1225e26088819c0a12f471c4823895a24b221dc43b02f2108c65e4737965a15546a446ef974e2bbc5dc8fb5148d) (q (ReplayFast.packedGroup 6 0x92201fcb930dfe0e041c1804f07b60c4401f86cd04c624547bb962b0b4a5d740a543d1a28a12548a5403f87020f6c17f83110dfe0f7c799800f220a0b4c1c082ff078e0d5c01f836f04ee4534b43922121a20f8c8b642d3890a10fc3369197092e469a01fcee322da0b4c03e8f5104d244cc01f80d9036a147497d92df1d8e056446e9052809f2e4c1c081ef0b32168402786cd04c6506c7bb404f972607bc37f83811e660e0c0278311142a0f4400784852346070c28e836f04ee3e6c0a5451d9ea2016c8cf80dd1dc609a48b6913300fa0b4ca58803f0e3e1474b309197174f582c25a404f97261bfc1c08f330a460e0c1e383dd2796003c8bd827904f6468c8cf8f51059a036c771804f0386122c02d916d118201f49244b93870614ba5c7c4a90b492e3687a9111222e19d487b47338c0212f43994b859f7a42b47de94ad203d164e89b85929703071475e4b298d9e2ca25b0c6c90dee1b925a9d45b2e8210f41ff854085631bdc41742658dfe20bc2a784e3056212ac2d986412b9615d41328aa7170213ec2048b8516a62e345b68b9516c2186432689212c7e2e1e3ea882c970b15546f18c7d1c8a388455784230c32046c82d4b8180b22d8a5bfc64128752dbe30c8c7096d3561c2c5931096c70d441b74b5d8c8a55747598c6d2cea38d483f4b5b8b660012027c04f29e92cb631786312cc9200e49994288b27215c4228803245e164a255c6cd0b621a8413196ad09562d6c50a8b2d0b6a41fa5adc2630b621b3482a96ad2e4650c41fa907e852f0a5c8b04b578d921b9437390190bd616c413194dd20aa0fd4a184b498cd65aea54dc6c9125e2a6c5a2c2492e4e54625a0c6c9144224bc1248ed5161d2ce63648b3894135a3c5044b3f8c8611bc1c588bc936b154c9b4493f8d9a20d477189b48007000c49f829920812cb60a3836e96530cb4b604373828e07241b99436963b1c1421e4b11a0aa00da576c32b15d92c2e094931909f52c1eb1895ac960b5a1c2bc43b987720eecb804b0387324fb210fc32b04b64824a53821e95fb548413d4af98cd60dba57ad5971d2d2a6e36496408cd75a1c54d8ae886ab240c0948123018a0d52151c6c929a620bc37382630b72181c33583710d5e5ab42559207110e0a8c9ca480f881e203c92a4af3995618446534af197e6089c63742358c4e08d2265c6fb09963064349434d869a3a5c72e8e1495db08b49274aeb83463ab2574c4e30af12b96acc8e9a95c7014c1244adf8d6a50ba56dc27704f6097c18b91ff20892b6614588bc955b02545874aa783de0f6a521c64b0c860c1a519c08521f124be195825b06e1249e075907680eb4bd403a48dd89f201921c5c38b0c69235e9638ec88487008c12148bdac3a1082240c399010609fc7cf42438b861bbc121445f8dfa3df222cd6a909f50ed621a80368487290c1218481117a022c1cc817f08be31fc7258cef1a9a271c71c89c50db6210c38a883d0f521e6440484db256e485c7238221044608a408a95690a96240c12c840904fa172422c94150b560ed408b95b902cd117e2a888bd0902090c04593b90db620f43cc85c31ade136c95b92171d2a088408a956904ae240cba48ae123b1090e240864311ba1b4c42b883d10861c54121845f0aa21e642e1832311ae13042a586790c9624bc1db8d471a824fbca4a8927244924be3218ce91966338c9f78d93242e249e110811523b23e1448148dd8486154446e445f9486117c45ccceb076e352222fc551048722f41218ce5076e350a121ca43117a1204493885710861c5441e87e310121ad41e3808b02fe170c3218323081e409c25e89210486169c258864b0ca649fc22f8634890322f445c84812b525564a5444818902326a45cc8bd125e22e4aac85512e2122e65198551117124be4979559178e0edc5db492f925e28ca45ed61901163e7437f8a43154e0c3c17f8aef117a03342ba8aaa917b073445e4aab95de2ab43d34aa7a6e2022a521d6e1011528ae7e885e91ff526a62d490208e27089c950408b8b86008c37785bb01161c4c451cc4f18620eb463f4713aa4a022c61886bb00d608844518c7b29061024035961915f6548438989029147348c045806b04424ac463c408b80d6088404586ef2665022ea92808b0c3a01ac11092b1160e01ac44c8b04811715540458b0891331bec44c8f090cc216e4134961690c713ec3adc0530e274dbc0974699863a32fa334cfb92e4d19565c78d23172516ee808806a811701ac1108857107a20242e7840f26662be2035c06b1d663d4c0358eb302be022c6cd841f87524c520afc06b1d663d4c0af8eb300d615541d48b2882bf022c759949d00d7008c045806b2a5e54dc1d4911280d719a420f806b18fe2d8c0768d4d063a057c35c85271c45057e91d811b156101ae045866901da107c34c87130b76215c42387bf108a1c5c4218715107a202435a860b07524ccc4a38a730452088c0ea811b24760ebc34f806b0b9247c441485271a7e34b40af875b081a114409986510cf101ae4a3866901da215c4228717107a202404587f3151634fc696961102be1d6c206806b129204cc32a90208b77218c1d485ba90c755e43054713989e34748e1811b150d1a66045921d1669182e1d48c3e883f008c20f4583823621a220fc9a90cd203b4451841f0b06182c34c83a92a5d) (ReplayFast.packedGroup 6 0x5244037427797ce3c6a083ceb304d20be410684b70186021c32283390dd2509c253862d2a46160408391e727624f0c9f284f92a06196451841078c8a1ba496682af291a548411887bd117a041c0b98109074203341a280eb06de540c32c827686730ce475943c39c3236441d48d3a86bb1a9435696bd2d750be632285b30bae1914202808706721ba417c835c86731a0419c437d829626640a443398c8a0ce21aec54309e250c219cc5b32d150be6188853d1d66191406188db0d1a18b415780872a460fdc0118ef927360e84a1881230349083606180870c8a1bec50e868d259a129c31695230bae4f1402b820d0a7a249c8fd420d962a150c118901c8187021c24d85b320fe3acc1ae93c507ee030c37d84cd10a621ac76681732861030e83f8eb300ae0fdc24d93c506ba16cc04384e310d614ac061820d05f2095c8d942f996720b5a061c5b320fe3acc24d93c509c60d74435852b00ae0fdc04380c30d920b5e4cc852e818741fc1fb849b0b663acc9e284e306ba21ac295921110ca1344077836d01861b443708f2081873acc11885b320fe3acc24d93c509c60d74435852b0d8e268c36583f724221acc26880ef01d2033c984836d044219bc71a810302123d9c06180231e420e3c16b837d12a20f1c16682f90f1a54e45a687ad0386186c1868805067215843c88d6886730f1c32a83c316f60ce23c8c561076e341216bca3105ae29b452f8a6b1b26292a16bc2d70f22186c36a883d0f32528c52683b714b91e4653e83b715a10b5e56b83b71501030e13c89a306da3acc337962129165bac34188db068a0e3c1e382d706fa254416682f90f221c7c46e891101863cf2488d49100e21134a2c910c91bb43a47969285207d0b5e51882d722ba3cb4226915485af0b5c79e8f4301873b0c78c80c31db90b5e16b949111f2420a295c6b12412043c71a435d9d66021c2d9852b122203e44d1864506ba15648c2836d11ba4e5c325953906ee54ba488c6fb10a6246246ed43d0d06522c31b483586765492295c49b20fe4f142bb95d885970b2c9c4434b8b861bbc10a426184c65ab41fa8f991bee376210acb510b7214ac3308f09106a170c3699617042a21e418989110612333c34889070936107413095d909a24c2411e834b209209ac12b81030bf62372377c0ed0ddd28267a58f4f0a6e3c02180c3010df62822180c20f051e02dc06584d106012826107828f291a199466549b1841e008c124498ba70a262ca4545cd844e17324cec9452c0214fa3d8c47d23fa1ec206ac0d525012516243847310a124563e0853e892b1d1c3e38501092a26c412648b1808201bc83980d921cd225e7208ce7075a366a399c289058519262cc96f90a85180646288b5171d15beb169308896b06b45c081aa86db02dc9cf42a3a0623c5c0aa907084ef298c54283a314e1096e7658b850896217a0b2c705025e24cc99841638a5e0a8c03281630a5e1b2449794d302ca096c25a812902460dc4356825f0dce09e4504827684bf0e7c059425b84b60e7c8dc836e84b7534c54d836c82cb01940b1852f04be534c36481fd15f2096c27c8705096a0594625921f266105962be8271099e059473a8de7116253f48fc80c900b112d6364892f29a62b8c1b6c2711c5a2c1a12dc06502c614bc12d825f887e0324583425ba9a615ba0b1c16329a614ba0b1c25f04c614bc36484cf0522096c032816302fe0db427c84f50252048c25a860116a60d5231ec1bf25f51806267857d02ca379c1b28f4f231646741b5804101ba01c4a7e871d01321ca40468ff086db098c29786c90dca1ba4267825b237218045a989030cb25d345a4836d04f62bf459f8c4a86db1ba48dc860109c62514b168ebd1ed259ba0b1c4cf00ca058c27c864882c7133c0b18b5306d9058e2678163174e15ba300c4cf0afa059432d91bb1bce180439988968adf07f4267857d02ca18f46f38f4f20a20564881416383fa15f40b18de71e9e41440ac856e8c7b15f40fe89f52a9e5ce431e8c8b15662a245b3463daa1e3d3a12fc06504c614bc36486e50dd2097c12d863d122a2b8c094812309f213d413d8e2d23fe0c5c05c80e7087e06a41aa967706c9245636486e50dd22d0456d463d899e18f4382955f0c9312d45a6463d84c614bc36486e50dce096c32484fb0d5618f2324c4cf2c160db632c8b4c82c744140b1910285a742140ab8447210d0996609855117fd05962be84cf047e2acc8ce409d894219b2032c38105a60994076803f172619242558eb3229a09041ab82791ea252348b6931f24ca1c6c291809d1fe63b240b2899d163a01920b2c5d302ca4f0c8824265870200fc1698b930c9209e4188852304c90b4e1c183810a5e148c1c0803f0706098c5b180ed0a5e1924771836d04be3acc1348aa7122a121416980cd0c8a50b426693ca922b3d4402d916d078e0d5c553917b00b2286406d82c9211e43440dc8add122a49b41ba4b6387022e4c2918381007e2e4c3248b63062209925b1c03f1726097c1c08aa716c61914a168e4327952d8e1c08b930c9209925adc64116b50db601f836d04d23aca1b6c381007e2e4c32482632d421bfc12d865d07b609ec1209125126650a486a85a106da28745b148b1a29644c48d291951162462a48ad17b1f46230499e8ff28a3b55649e343e380d6153a027c031003a))) (q (ReplayFast.packedGroup 6 0x4a348698159207613e421647ff80f2018457991491682033c16789f903321f9239ec0e704f10d267928349223500068a580010ffe451c39e8fcb01ce2c7239ed14b00021cf47924b1da2820b3c1648b1d229d1cf60558af32292122c5a080cf0e7a450407590e3169240ec0ac818726fa434a39ecb410e7a1fa45a9c71f1d912d263ff914701562bcc8a4848b1682033c05c898f0e361c9410087eb098a11f48fb8b492285263e5a080b5131e434a3ffcaf32292122c5a080b50ffe1fa43f3871f0e520b348a080e701d63f2c8718f2508ea0aac869903b131f3a7428b80588fff2d045799149019e131423a8fcb01ce263c8a0400195e645248a5848b00123f2c07380e522821cf4792805b21c62bcc8a4848b1682033c3f28001256a3a7479590b48003016c3f487e50e3e00e4000806e8e7b2d04579898f2291002657991492296122c5a080cf017201e4004907d00ba0704402873d0fca1ffc262847d08ea450c8a391f7169314c42b584fd280d002657991492296122c5a080cf017202dc058800921c6564c7929141007601c43928b3f8fd6263e9c0914c88cb3c9401d8af32292122c5a09060801301e457991492296122c4c784fd167e1f0401c8009240e11948a34b3f96822bcc8a480cf01721f94262847d280e450a4c7d14b036e01e4579914909162d04067898f100a57c43f28531098a11d459f498f9682145c4c74b4195e645248a684551e492cfe8fb914696734514596c449229929be85a8a6f20f92c76318913c962b451457ec44d22992be6229914c90bb05fc0c190b502062172579c0ef04f12b8e27c8f9095bb3a740ac8513289240ea216cf2521c6434c74e81592076016427e8517085a451256dc05920752b6627c903a95a30aac81d4acfa1c63c9474e815924b240ea478c22711e2512a255c38109552a9e0f890769537160495c422d845a22f2544c643073e0b149af809515b128c6019974d120611c2089d3030d1641dc9238112943324cc97848399af620e475648618dce0e7c04990a7209120e66e783d987b2586443043d987b228645448a9b1cd20cc474f960d1462344443083990fe62b3c09c88390a464dc4b41826f001e41ea54dc52710c12a265bf886094631ef44304a1d8702511250cc023194d20e60fa839926e206a40738839279d27de29684ce9333036492e4995a34a55248484993a00a21d2493d2fd18dd21261f58477109257cc04749198192134420e975c84132464b05843d1d8e00cc0a682089233426c9899731221e416c0ac8f609223154452a48dd98aa325c1778ba082232bcc650408998fa154464c40038112000c088445d803e117246dc07d274109de13b88db089a112478b48dba216115478a446588ea1192263c671098d176e298857c89d7588432085b32726008c03286cf18da176ca1884eb110e4e4c320802300ca176c2029430885b4e44216918f0bd2450a3fcc5370ff1230629380648f7b149c3de489b826a12b42d247bd8702008c032802b0176052cb5d8f7711351ede16d849925aa1bc43db479186025b321c5c38b0a811e360d78f73060a08ecb8345618f2238542b080ed06463acc1108cdd0d761b6441e879929461e322b0ce170f2238543de8d8f004e23042b0832291831ef46c7802718d61e4470a8857107a1e647598221256e34e23dec3a91a711eb62d886c51d091e4629692528f1b008c635456198d637847048e170cc62fc469c8e17075215446c796191c011336a428e10840b081426643398b024a6a102cdf3040a335c1db8d2e840b0ce43c68d85062215846f586fd143a1e443d68ee704820814322955d2e6e2fa41c094d3165a37c407688c08f5b1584b108dea8f2315846f589a306711d06b3d8ee686731e346c285611bd6375c19c86f90c82479a19ccdd71bde37cc6f883391bda5c3c41d91d710861c5432686170e821e346c28f7916d20ba49b88de88f1b1eb46f945619be634bc1d48d2f0672170c6f987411bda264c4c78d850ac237c443c86130dae198c4218be907021c541cb83b929ca37ba1dcc61310aa193433c83b92b111586697831d067237b42b08def13ee089c4108be88ac31584b6d4655871a0c2a2b0cd2f063a0ce46f98ded072e2fa411389f71bde534c1db8cd686730ce42b095eb1b09158619c8561132a195466b80230f1913360118c62867315846f984cd1bde37ac3c882910672192c4c9898f1be21ad430e95890ede1b5c16681c310861c5433c97010f5b0ea469747918ac237cc6f5879119ae0eb46c282432bd637c23c8cbe90046318c2b08deb1be626543318df10f1b0e145b081628cc703b4abc45619c2615846f895eb1b0a335c32ac3ad1be5158666b80231d665cbc63144cd8cc20ce62668def067206bc1894339899a37bc19c8df11bd615841a5808a8ac313345a88dee899b0ce46f8802318c613345f48561114e37aa2b0c6a10046318c66b831b0ac220f43cc83350b0308847594561867237c49158df2899b190c0d783391be20c8c366834584c60c1a19ccdf30d8a16e4af586071b0a098c1d68cd685cf1bd434742d7985e089c5d841078c8a030c202810708e241fc75984a70cc6523434841078186041c4d182d726ae083417342d78c8a030c1068107143a1a4431684050dea548c2eb8057010e0b5a17cd4231899041eb468106855f) (q (ReplayFast.packedGroup 6 0x79205cc059229600e48718af32292163c2458b41019e0df426287e70e5202e4047803b1e4902e605c903b0072438c00480b502fe060c06940b995e6452402c914b0072438c2c7848b1682033c0218187020a450c05c92bf011d02e60048af3229202e423a80d48073000405c80b5016e247c0758fcb22821ffc01c872b016a02dc05c891f1f963c940048af322924f6c986914301ab4f148a3403981aa40ec05a80b70172247c7e58f2500b2452c0008b41251a1c7c869815520fa042c79a80e509fa451414296f300710356004805922961ff485a81bd0002035410880b5016e02e448f8fcb00f23c9401d80eb22822bcc8a480592296122c5a08ec91fde1c7416782c90e52453c89e828f0c620a44986914681ab02d405b80b9123e3f2c03c8f25007603ac8a08af3229201648a5848b1682446c7648fef05321c7416782c90e52453c89e930d0c62451a004c05900021abc2988543001205fc00080b527c1002606a800881cb042c28b8f3481ab0164142400981ca438c06a8fcb00b2452c0f080ab001211948a280398072451a0f0caf3229201648a5848b01aa3f2c07290e301d6450416685fc820b11f495f8f6e81cb01648a581b715e645242c781d301aa3f2c00080cf016a03940f18f251d3a042c0a58517085a4512072c059229606dc57991490b1e01e42458b41019e1d943b682010fd615b426286f108ea453c8a3863123960024402806122890356579914900b2452c24580cf01ce0394792914121c6016c2c781b701aa0f2416681e50eca080495a856b216a13f4b4340d595e6452402c914b01ca438c2c780cf20fa3a744b887690e3e1cf202ccb4115e6452406a90e3036a01648a18f25020a22c4020871d0e520a047b781e11f96039c1e491408503131c02c914316822bcc06a81051e4a22c438d87c10a22438c0009149016a060c14090b5228e043c0bb85310a7d14460bf805922862bcc8a48f25020a3d5c263405980b23c92140c1870501016606a90e30a2241f40d9810500b600045799149019e3afc8a2848900b2039c8a087230e3e4a0489e821b0c7a01fc03d9147216a043c005463d81aa438c75f914500b2039c8a08af322921224082805b13221c6c39e4511800214440859410820b035428880010d5a1aa405a80291d39035628880010d5a1aa405a8f2501aa450c08280290c7a41f2082c0d5228602c405c80b71246450405a891f1f963c9400086a90d5e2d04579914921a61c6c95587fb08ea451c1fb8793216a1e5441881852076041402a80371f0e086c88d946122791fee5a090d30e3a1ca400080b713de3eec14887fa81ab02d405b80b9123e3f2c79280b11246450400080d50fff0a4414c87fb852a446c89e8211051d0356579914908fa03523cac0010d521abc05b8291052a1e52288c4fd0a22450c57991491e4a143c8a280411081144657991490a22122475f91448f2b07a489e473d9e4a1c8e5a092e48caf3c9431ec15515b117f6792803b00f22d0406792fa8a2302c405c80b70a22438c4919141059a17f47e58f25007601e45a080cf0a2618f483e45119e4a2bcc28891488bfb2bcc8a480e51e4a438c288c50f0cae45121becaf308fe4522140c85d2075034e40d90b4800317f47e5837d228a3c940008af3229212245a080cf01a63b220c5c4fd1c0d034e01d871d0e4a1ca43f5808f0aa61312000c5fd1e4a3f2c5a08b53000217f47e58af3229211d48a3847d22860fdc3c990b50a7202c405c80b706fa451402c90e31246450424480611ed2144428986b120fa18b40dc90e1229d01667e58f2515e645242448b41019e074c02c85f70ed21fa40c591430e4613140698475216a0a048a3472395e616448a4418b83163d5a2fec0011682039479290e30bee4b9407290e301ce450439187950bfa212a32bc4fd0a26250483e45fd81ce450457987fb229117de8718add1e490df61be84c78e7a3f2a1bec0b90002453475f91430a1e2d045799149019e11f41be914101d63c942fe84c7229e17dcba0914713ce19bc8fc44c7891a131a2fbd14315e6452423e80011682033c2fb8539228e121c262858927a117f687187e90fce1c7c394898f15a10df60008af3229202e48a6850f16820ba433b945b118a15842fe869080030004142caf32292452c2c790e301d609e206acb4111ae2062000d14b0002451439e8fcb0cae438c01c8465228d00e6792803b00722bcc8a4848b1682442407591411e4a01e40308af32292122c5a080cf017202d4058847d0c6218b48a1913d07ee4f1416480d50f024a4c3c2871f0e6a4a741a481bd20fa015c85a810906f9035614a82c900c20a14a308203223638d45a980d5037a070485a810920f91fee33b914c8caf3c94216caf32292122c5a080cf00b21fa423f84c480b3074c5a08af3229202d4946871f21a63a740ac903b00b213f470380fb89f2450a01ccaf32292122c5a080cf0072451c1f78475261500e68a787ff22823c9407590e300c22d045799149016a00e43fd884d0fd21f9438f842d0402434c32b80fb1d3a056427e8ada8ff71ffc8a080eb21c606dc7928af32292122c5a080cf0172193c32987b1228610b43fd856d13f314c49e2442d968202d4946871f260a44ac86984fd20fa056456d40399e4a438c0db807915e645242458b41019e02d401c928f0e36) (ReplayFast.packedGroup 6 0x13ea07fc07b0f924a343ac928f13a2059c163914f0a6e247c253914681cf071c07340eb8022438c0e381bd2296039e9688513021a2c142be40e5878e3c9406e807b01ca4f0c8a082cd2cc103960288001261e446c9ec9455055a02e68a09745227901c6003801121c63c9406e8193216a068401c91450912018400085990b46452c37681bd00e2450c028930f28aa49bc1a49141055a1c7c940913c80e3001c00890e3032642d40ce903b1e4a16648a581bd0b12055483e81c7007a00e425792a901ee01ec8a283e901ba122403892fb2212272c39282c708e64fec3f5891f228e1324253864f229d00e6003801121c600e4046c099207500e600890e31e4a055483e81c70a2e00e48a19687216a053c7788451240e4e2c10291470952452c2a485371bf6157c4ce4039800e004487183f5013240ec0aa907d038e145c75f814f2d0e3bc4ac192071126452c85a8549229e451c29b914d01da11543388df9245a1582003c0392286001c32b907c800f09e47e580d7095e004487181c701ca5b640a7814b2d0e40ec1ab8031005603cc85a8043008a0614073914500c24aa410280eb0a5e16648a58007037a451c04680b881d7071c583814e81cf004487180e52db240ec7e59687216a06140e3814b01e600e48a1937b240e452c003914681cb145c7e5801121c6071c07292592076010cb4190b5030a09e40a4802b008a13f406b84af228a0184073914725524302073c01121c6071c92c903b00865a0c85a8185029203cc01881bb220e44f4046c2dd011903967e5827901ce03ac0bf903b00862ca427e801121c6071c79f80e5229a0fc40009145089243048a38f2521563ca417084a7248d03ae81d8b2906ae004487181c7000207e41e38f3f2df20cac85a81850ebe44f4b448643136d039e07d80398072034e227914c80733f2c23e804701a600e40738087228e0fac20840e79e4a11f4023801121c6011421b91090e3a1ca42a98f6e80733c947e587c50071034e79291411f962d4c23e872b0fbe1fa440c9123052a453c89e86312a9a451a02ccf3520f90116246848b229e275c8a540119e4a074c0ac8e9d2076040400880450a2e4efc0a59721019210fa022c01103a617dc8a5815920763a7408080d9228a011485a810500b213e443591431f2201041f48023025e1c140268fcb03062124398847d228e216c8a440598176040427c91431f2205940a683571de20dc4b3786b3228a01040bf80c9018e42d41e8914b036e036402d81d300b23f2c0d480d310920e7c05c93f3228d01660bf80c7228a06dc06c805b01d613fc05c805907d20104064807b036e036402d80e7085203fc38e807081ff083c88d8203006a0fa403d81d30f861c1c20980ff0b8a171c2389499102a451c8a083db25dd03ae8a2804101b203aa0b2cf9122860f448a2810109fa143428c80d31f9601341b2410583a617dc1e8914502b240ec74e810101b2052c27e84f922863e4402080eba7f24e4206ac849228d01160e985f707a200448a581b702b240ec74e810101b200040e582451f9652d4b43850d09fa5a0c0e59145020200ec022914701aa13e408291432de611dca8a40d589fa1b3c041914501aa482402989171cae23248a18f91052222349c84045ad0e1434b4186cf0396020c08092151f0e011406ad3c902e9011603c968709fa072c02d800109f204148a193910f924a34394928f1ede0b1c76691488023074c2fb914b036e056481d8e9d0202036402d80010d5e1aa435680111f9601e401d80eb06ae0cac19284f922860414022914507a2059406a90b5010641e49f281cb2d0e4f9c0bf83871d9a13f40468f8722924b9c95d40d58076452c0db80d90306212406a914682cb031c1638029251e13f4946939081ab00ec8a5805b01aa023405cd13d239602e2046c079051e18c4148914f011a0b6c3b840458202145c0a59687017642d40c18849228e0ff4ba08f870c0e446c31880452279041627c914300763e442288517240e45248f69687228e1c1485a817f109103ae0088fcb03a617dc0ac903b1d3a0404b9893bf09fa45141e88ae301ab03ec069c3e91276109a01cc7251d9100460e985f7229606dc0ac903b1d3a040406c805b0002013401c81cb216a034cb9893bf24d20f448a284fd00f60134040817f0022086c01b83e701aa109c073d28d251e0b34a4c914081ab00049548f911232583a008d14500f644f48e5910729621cec0098011251a1e14141842705224aa4b078f9081a7072c85a807b018e0134040914b036e04041ab832b064a24cc0a3812f07ce05fc09384f900b244f48e583910172353c29b914707fa45141e88f910e2102e61c8807b25ae0e4403d8169212649ac2b44059a6b60a3a01cc04d01021ab435485f71d3a0404567802906560c9450c84fd0a2e459c09783e7228a0f4485a84f90ef201ec7c88427251a52c4947913d05b60026318914e800302c405a80010d5200e487180b91f963c94069817f00120564567903b064a01340b2400981723f2c792805b01ce450402c914b0072438c0db8af32292163c004848b00022d0406780b525ca1c6c39087250ed61faca3481e7109a42d417692b481a702e47e580e7228201648a5803921c62bcc8a4858f09162d040698b3f0ed9034e05c8fcb01ce450402c914b0072438c57991490792)))) (q (q (ReplayFast.packedGroup 6 0x2860008007010e45240728071228a128cba080a120fa004c8a18f2520e61c7c022c0c722923c9406e805b000206fc13c8045125652c489e40a1838e053c050924680e3001c00991431e4a41cc38f80dd00b603940388fcb02f641f479a8169038e007485a807b02fa06f4129914a82fb12240438001251e0b1c06684a7229e236c167913d292e45020bdc48901ca0164003801322863c94839871b0e8e1c7c06e805b000209348a585990afe1a5485a82c700f606e49474059807640ec07980f500b103960099143000e05ec38d80e482f713f400991430f8e1d1c70391450a1e04ec8a54071802600ec0ee803b002640ec0bd90b5030a034c2d080710a5d05ee0099143007640ec003816920fa03d417b914b240e45141e8824d0a021d443e89391088a45320b2d207228904fe12685010ea21f449c84013807640ec00381651f96004c9039145027e452406980d7030e061487190b51e4a4aa4157871b02d241f424a82f7229505a60848f34827f05947e58013240e04fa0b2c00127b258847c240d3a292035c01d903b0086001c79280d3228e51b4a3a40d39e4a05948a4803b2076010c0038013240e4aa40694165a29200ec81d8043000e450c7b7872b251a1d0c08f803b207603d407b907d216a3cacb43818b2289034e23f80d2827700ec81d800709fa145c9b9907c802713f401d903b000e004c09d900f0a2e452c83e81c12cfa483439090d31e49004e0099149027f126c0688ef321c5004e7929145007640ec27e800721ca1d1400985032169004e27e83f7228a2ce406b8007007640ec021806f09121c6c3e38427002604fc83e81cb0a26452c0308079010e00040b284a7019a0b1c0cc4165a28a001c01d903b0086035c037871b00c201e48a782db033104fe00390e5241a0f3412690b50f26452a09dd00f229604ec2519207000247dc298813f222a452209fc4fd007640ec00380010916145c83e84070986163c25d813f21c63f2c0c99402827f01e401d903b000e000407a81c10f9659f4163874920ee1ca415590e282773d6490340ff8dea247207dc00126ea593c4bb40d5807640ecb6b87490e5211e415540d19e4a03548a2803b2076001c06c80df0e361c843e3876b01a205fc0c38fcb2dda501429e8f91229612549f2907c81a3126c003800101f6450c07f84d5229a283c8a78687036a034207fc0070b1216540f181b7229503ee24d800700020fdc3c984d12296162499340df80764a1481d40d5807640ec00390b501ee06040d88f25007a036406f87690ece1c7c3ac806f02ce03547c840df9e4a036401d903b216a06c40c0849b000e00040f1858909a10346068914081ab14c48f740d181be4caa055c03b2076001c0e781c9039a41f487190b5030225c2050cd7d04f1010683992f5128900ee07d80a11e4a04ec7e5803b01a2001c05591490b421654871914b0082451c24883eb08ee03fc85a80d5027e1f7a06ac103228e0354231853102f504fe38f93a281ff060c4244041814203fc02040ab80823c94055848b090e452c80791468277000406a934880833c948a280412292122405580fa808303ec05085a121c616548a581b71e4a03641e8914500c216240038447008201bc390871f0ed61d7443d928f075e2a8a055c0d50142162400380ab20e64bd442841058ed21c7c072d0731e49035627c914301aa3f2c0ce90e3032e42d40d880a102fe16240038f2501b2039206ac0d501f503fe293920681d706e400387470eae201493383b328dd039e8a782cf2281035606a80d11e49035605080e720fa05fc2c480071e4a3d5c8a485a121c603544b840e7814205fc2c4800702024b448a58f251eae45242d090e3036e03960f180d58ed21c7c96e914c81a7434c06893aa817312b4066407581c2001c03a40ab800211f49a48fca814302848a480ab0142452427c914301a6001c54c8f25008241cc38d871d0e8e1f0c44e8411228a004c1f59147240e403c55184fd0a2e452c2b1813f20f902ae27c847b22850286003800109f202849ba964f2296507c7c88e028143000424d84d08073001c2be8ab32295004692d90d2800f00448718001000e45242d080392bb207ea01cc17f0022438c00391490b4202840c8819f216a13e48a193a700723f2c792803b01a2001c8a480012402135c8a5849b01a9028600890e3000e45242d08f252076055483e90f326120e6400890e31e4a40ec0aa907d038e00e40039149017e127c24d808d27ce05f40d5408d804601940a740718b422774267403980e200448718039033a40ec0d0800722920004792803d1bea451426884cf093612843449147229e45348a085e11f8d01c600890e3000e16848a44039800e452400890e300024cec792801121c6071c046907c800f01c4003801121c6223c00080710022438c07380e503f202e405080ab0dfe0f1c0038039228a0a4409d82b9056a4504bb1834881cb004407290e2817301c4003801121c6223c000801121c6001c03880e703de3c9406e86ff078e00e48a2848900c20ae409d911b055a0ad405c40e78022438c000807103f603960e3907d000e3c94046c155011901c601c91450912018400384af0022438c000817f033a064c81d90b501ee3c9495480dd02aa00f483e81c700e207fc07580e522860fa4073914b01fe109c27e814f1de2) (q (ReplayFast.packedGroup 6 0x4c8718009228e001c01c968726263bc485a85490a6e453422a8a968073004427e871922920044254914b20fa070479280dd229e016c004914700fe00e438f89d080733c9406e803b207600f4003806c8003004400990e3000237d48a44001a29a3c940088455040a000428b907c8003001c792914d08aa00ec81d803d01ba01bc38d87470e3e12bc1f880110026438c000967d079a070485a914b0952011483b40119e4a2c5401d903b007a00440049147228a001c9654011807213f400990e30022071c01d80011e6a00ac086810b011a044a01cc4fd0026438c00881c70012451c01d903b000e05fc792803d1e6a01640b4810d216a00e42cc85a12296452495481bd0a6e0374b7a40398af200e2008d07d228a00248a3803b2076001c792803d0022012c03a96f280972c5479240119e4a004483e91450026438c27e8501229607242cc804b2d264aa2025c03b207600f40049147228a0fbc24780070096452406e851b00dd012e00982e321c5004601d903b20fa03d40049147228a123c00990e3000e01848a4801122863c947c8813f229607242ce804b09fa5a4a025c04b272201d63e687d1241a1c9443e967c802341f40309149228a01d47e58f250012451c00990e3000e168407d8afd002101d683e80612292004c8719405034216849d384ce80c300248a3801321c611d42398fcb228601447c58f8902fe42d403080dd1e490186257803b207600248a39145091e018403f80071e4a4aa401e806f01d61c6a009c0070002004c0db8075229202ac070858f1f9602748a1940302fe078c3b480a1002606dc03a91490b1e001c07080ab1f9602748a18001280605fc0f187690e960144937855903a6002401d903b07ea1064a0f876120f241f4b6b84fd035e582a050c07525521c7c03a914901c200ec81d80072cd23c9204ec075002645242c78009228e001c0684075807640ec05091430096004c0049147000e01d485a80f7030214dc051811e80eb0364069807520fa162404e803b207602848a1804b0012451c0098491036e156403f80071e4a016c4cc928f02fe1c7c99c806f0ae615047c884ef23d901d60698589013a00ec81d80a12286012c0049147002612440db807f000e000407a889100ea1f2c0bf8fcb09fa14048a2944f23d9034eaec80a100761162051c3f3213d027679280a101a613f401d9143002602748a28d5923d9027600380a3058e00248a3849108364fac2ef82cd22820354343809c81ab3ca48a640d381a641f40098559001200ec81d80d501e603dc85a81cb20f24f9c0a540d5a396034c83e82cd2282021406a82db229d035600491470026124401d903b026a1df40e58589216a06043fc40d3807640ecb6b8f25241a1c8406f40a181a641f401d903b00260394b6b874b0ed202840038105014625c42c48009228e000406a8fcb2c1e133c26883090942039a082c01301a641f4072803b207603d40049147092206dc03f80070f96036606c8f2481cb13f428080e481a7034c792914d089a4ecc8a240e58e324512069c0a101ca42d404180d303963c940049147002612440db803b2076001c000805b007a0364037871b0e421f1c3e082f50ed60b1c0f180cd093a45141f796f30ab6119a069c013007640ec003907d1e4a00f406c806f0e361d1c24a80d281cb004c0049147007640ec29b89e11e49034eb6b914509fa1c62050c03b207605fc0c394051f9501d623b85e68027452c009914500ea02845969148814302848a54075a2960004b778007007640ec8a58f25007a0364037871b0eae1d1c38f80750012451c0099145091e018403f80ab1f960144072907d01ea06cc09e880501a6073485a83b3269d03968a5807501563f2c0288013228a001c01d903b1e4a00f406c806f0e361c7c0e781b501a702040049147091e018403f8001100a0b1c16680cd228212b48a788db292e44f2055c03b2076061c06940a180025bba03ac00100ea127c07284d080eb00248a38013228a123c1f780a12286039403a87e7015610a4030807f229203844f381050e6a06c40d98a6e820b19bc2ef82c70c9e453c256866c81cb450c0049147000e16242ca914901a3010479240ab814200248a38013228a123c3e4928d0fd201d42c485952292038423984c480eb00248a3800100ea593c8a440758fba01d2050c013228a00248a3803b207613f428996f301ca41f203ac5db0a7d01c676c857c8027143c254843907fe00ec75f84fa801300ec81d800921c6004c7e5818700e2034a009c00921c6004c8a1803b2076001c00080712292038405580c9090a128c25284a7228a452c050914f088606dc2c781e302fe060493490b51e4a007483993eb00ea05dc38d884d0a620804326856c815701c48a4800921c6004c8a1803b2076034405584fd0a1e144c8a2907d0912110c9c880e5a41e5b5a055c1651e4a01c48a4800921c6164400380712292004c8a190730e421dac244806101a2002487180e1010e00ec81d80010156033416380e50e1642d2072c07b036206044cc40d18012438c038914901c200ec81d8007229606dc2c781890143001c0098105228501c600490e3002600ec068890323ed0026004849b1de500260099143000e00048a48f2500b60374839871b00e2451425180a10d2a41dc8a590b509164ad416d80092395) (ReplayFast.packedGroup 6 0x2c418141b38c8a1bd4aad8415026d062e0c18189033a062a0cfc82f0dce55741c286c90b664e4cb108eb320fe02745ab835113160fdc588419d905e1b9c36494f90b664e4c759907f013a200a0c5c19d033e13ac759823b031606c607686da8317062c2b0883d10861e6438a81a101da34f468d8bbf05de5724075864b0d4234da0d0c581256d067e4d0833111820f0a0cec19f01da3acc110819d0db5067e27583c2833b20f43cc92b724ed063e2a880dc8317268c03a8b4c831333540c181891d6608846708cdf0d6a50943cc92b7196106262a8852d19b1061e1cc9440830b03b442b417d8dfa05f20c1d1d10a4e061466d81831b16266c01f418586ae0c8c9398e0a830734d470641818c96554a0bec3811e6505de3de887882d305a464c8f930262588409d8c9282d304c44108f9282bb055484e413198ca039c62a815d190605dc83f840902da325c0b48c950c322e8463a89292c7e2e1c8e740e78262326447f80e702f714a403240e7826232641c680e682ef31940b48c95192616a40b68c97193619348f18c7481cf30d40b68c9702d2325463286190262326437c86e50d8e320c21180e714a9030e31f80c30d2d05b60988c990c7e1bd4a9291e71f2505ae36286f5139218fca4341699f2604c4af58c9882cb0e145ab415d826214a464c41518dae20f442187870e2a03068e480c12b9104c60988c951936054464b952510aa03ac46e813b192615647598241046222f4ab64151aa4a3e4c37e813b192619148f3413b8276090a09fc3a901b904c609f8c93026230d41218c55075a326a098c13f19261b4c5a881311f2504fe83f952718ea326c35a813f2dd6192c63289a300c6325a09fc13f0b66102464d8791192e31d435a8c6512524d5489d8c950836095ca6c413f98ea16cc3208c9b0d6a4e1431a87910c96325c0318c6482771b4c0988c750dfa18fc2aa91e7160104c664c85c301da0d5c47f8131192a326c42b883d101231d41c08263000204ec2e485ad04aa1dec3e8803f01da215c41e8809192e17242d58c7510861c5435a84fd18ca24a4490913b0ca210ba09ec5b90d9a4f3419684e31f2a240c1aa8129076a00fa09dc40f18c904c66498c99192e04c463a847b26aa326a098c0fd1931047e0658470822701542ee4111873e040e38080b281f705547a840dd81ba35b407980fb1972008c54d8c4281f7008c62180dd1ada03cc69980ed01f61a84759864b1a8608840818d6b2a96018a081c0f31346444a07dc0dd0a5e03cc6b480fb1ad63acc11d8b5c81f703746b680ed0d6e1b5442187151a66350c6388d6e81bb03cc699895301ba040c41783850dce2d5c2948b591ad203ec5608d50821b3eec0b5818e81e703cc6b6810301e635b46b38d331a86534c1c28d6b099e187cb8541058a52058a081c1032bd60f82079c0231ace03cc69986210da6350c2078c431ade215cabc80fd107a2f1c6b488090c86173c110806b23d20d2c131870107024dda081ca7901ba03ec2948d511ad232e4699842301cd037629480dd14f103ee6b48d6b0c3234ca079cc431a66170c65c86211a8604c4207811501fa15346b4969f0a12095c2dc93cd2e9a327a073c13904110376a698023188603741c683e081bb354465c813901f63ba408183e101ba2c9c2b2811b20d60f7c1ed80f3072e2164ab7815081bb03ec2be8cb91aa204e47748d6f077e0ef41f0810307320f7c0f5962915d25a4c25484a501ce422c843908901ba177c7fa8eea81f703ec081c6f907c103ee6a88cb90272589419886c31a6603ec5938fb502361d4c3cb879f01e6074c3d187172e6213e4382835f02ba4214169824b08a247b41ad40fb9ade354407d8d5b0ace42341f0839900b503ee335886b283e423490383e10de226541cc84a707ba0f7c1708aa681bb1be453c8cb91aa235a409c895301e6046c593839900b60f741ef93c301ba275c8488d6f0c9a18fc6b540dda11a35bc37885670c7e42446ad80dd23f103ce53c8cb91aa204e48058ee92d0641444358d6f0ace356a075c64d0c2e5622073c39903220f7a072ca2b2005037e2aa8a2e81bb129ca0f40d9872e02ca06ac22100d5034e2a88a7281a3008c02040ab8aa22b1a022c2e506a501069a8852d14b6010452b804501562962022ca530aa2295403a8a57008214b452d404180824bdc02240419496090c0208a4e808b297452a87bd008a293a055d2a314a2563c421871514a612f43118eb30cfa03440558a4e81a30bbc11d8a3c81572dfc48840a382a63bba050c15916950276b4285d6811b1af43608e7080eb1bec759943d041a22da039c34b00d501be5e78c2907522f8a036cf29184901860e183c080b75cc4aea816c80b331ec1fc8059195a24142938c470752019462d4059995a30dc1db8c46809701340818197025d01161d48a4c80830e8c526403d8d56174427d403b8d6e20042f74039884a16bc2f6402d805a021400d80870492190c31d4013993a0442008d6831dd257542a1400989121ec2003d15b0bca46da000cf250002450c57c80132296002401d903b1e4a00f4008800700e604ea009c0090a1e0042004c011001210e41ff8001007613ea004c00122863c940088009228e001c24e84a92292452c22890730082081438d855b1229000600883f5000213f421c84a922961c648a495831e4a))) (q (ReplayFast.packedGroup 6 0x4be145814482272b8427d4057934604bc0298112805b0cd402c400b8046015c195832d0016045401681bb010e00dc293846f0a520744270802d00ae0cb4011800b065606ec4cf8087006e0ff409785290c8647a4237817508d6149c35686cf1516075c31b828903b60d8c29281dd054a248c0d441dd8c862a2c162809309a20e04348870083b7045418c8a8b03b60b1404980cd09a2291c73a83c32ad25654ab641db95160a940d4827f06e63af20ebca8b0c624d7c34083050e0106ee00584f9005a015c195832d0c861ab431d8085006e586c21a85270046002c08a83190a52143ca0f81bb2356003c71b86db107a1e6419b956c8377008c02b86ad06560cb4005802d0c8618d4293863b010a00dc09791e92c36143ca0f85170a5210c4144811503760746110828f1c6d06ee196812f037621bc025809903a1013634184ce805b002c029804d0c862a2c29386ed0a52076a005c057065a0cac35686430d9e2a2c293802d0172075c2bd852912061bb4a90800b03b71ee48ec870083af00b405c82aa828b18dc911863a8173006c3218a8b23d20254587952110c2079c274402d8a4e015c196832b0d5a190c54584e1005a14d401b81dd133e0fd431a863b051205148f48861137e019c15281750ec2075c05c83d7143609c20ebd6272c6a56820bac32d0ae258d43d3414580ae0cac1968a8b0c8600b429a80370a4e075a016c0570d5a008c0a293930059051602b832b065a00dc29386ad028a05d40ebccc72a7905d63218a8b09c213ec0d5899f055218ea0a2c057065a0cac2708083006e05140e6963507ea13ea0a2c05706560cb4041803702c2088429386ad0632008c3218a8b09c205d43d391e909f622f429484690b0e14f4b5084090ab2192c31d827d05523b040d681f10e0209840a280ed107208241e14145828a1b6c3b7883d0f321ea419a8392828b20e40ed85a90b92201c5be8ae480af075c0a290a109c213ec02b81bc83af051485085bf0b66075c20c81dc83af075c0a290a10712138427d8a8b0c8614d4294852700a202cc0f382c5269a18cc1578a8b10c226fc58741d783ae42842df8a8b054e0ad61828f9f18950a9e0a286430d9e2a2c270853506ca45948ec4145a1420e2401186cf028a0a9c2938529060a16fc2e08a8b055a014c09482af83fa01ac09085b30612003c267834d22210ab601b94af025d0a9e54584e11f3e0d9409482ac828b008c1c490a103ae048c0a2835d054d075e0a281d68557149ca9e42a78d9e138454582ad028a02cc38285290a4e1ab4b5f935f0c5e0a9c1559286855b190c7cf87051f0e4e3409742ab8d5a0aac34886cf0a260de4a1a826b10164bfa155ca8b016614a4a8542a7a7821c020ebc381286904860eb8120851f03b4aba956c83d707ac05740b9839202e2142c8ed29990a0e6868a2c846f10f421f8035046d0a062a88bfc84a7008c6424249872e1ba437591e903fa14b4124825306124f2a129c3970dd21bac8f492c0849309241cb86e90dd647a4345930303fa1664a0f965d054e0f8a124d62104921ba437591e9072e4c0c0fe96cf04a61664324886b02e62732129d3c52811092637486eb23d20e5c9818248849b1b34183424989c659e2122c02300b108f690b80dc842f008c0b4420d89c6240c7c28546841318540ed4205a0da3c4c0aa902c84074adc06e41418aa205a2069ce530f7620acafd40d1802214b406940119502083453f801101da187452f8a7b1d66008c11082088023080c53a8a83002229dc2b382048023083453f8a8301a2193453e81410d9a2a040088a7b0b72192c10193cd064a0104abc8a3f0c860d12102ca81150605041068a7f01a2193453e85b90c96080c53a84dd0d9a1fb420d947682832a04008814081bf008c1c740d1840a004453d820d14fe2a0454186b52906037c0684205802229ec539840f02f9037e540820d14fe08140088a7b150620ec8eb820314ea562c53b88430e2a4c9417495310ab20884544806a802305f410288430e2a083453f820314e62484325892d240e545c759820d14fe0814421871514e6248432596eb041e24b41018a8316de29f432085b310e659c4a9093a50b0e004444182170a7a5adc09180de842f29cc45e80de841b083403a80d2841b083406940d181a228fa106c63f0df629ec1068a8101a228fcb678041150247a42dd40d1aab20342106ca8101da08340a0ca7b04860502106ca811d6608840768a5f0046082695c8040840b2a0c42b8a80840729cc2a8852701b9080634d80ed0dad034e06980dc83f70e14011810482fb05f401180410402062a0bec1fb02fa29041048a85004e01045518aa1040a55e20bec209150a080c2b0820d154205f4121420d84122a1410186550ac1082655183a914e10816101856101da184c045834b1539080e06881fb1542080c0c1861d1546215c42187152af62904798887b10ee4ccc1108a7107522a141dc838126ee098c54e42038b0207ec55082052472080a102c1fb154203b495c8a6284074adc538420195460edc53841fb8a5a23da0fcc6c50dc22d6432c41efa9c217320b5c66102d500e6360803883cf190c39941e5873e2ab20f1c615101d0786040848083a7187433c41cb8b7a4e62046c6b70119070e30185fa837b16cc44241bb873e08f20dcc5b9068506de31f8216836b) (q (ReplayFast.packedGroup 6 0x1ac436486c50dbe5c1a089c29d2bee19fa07ac0f50a5a04f408988be827b04f4b0c80f4827b237c07a807900fa2dfc50680230f7a24249a5893481eb04f407a89aa827b03d409dc9df0a9a26ba07ac0f5004604ec09e80dd12c614a44a589432afa57ac186413d827a052450183b71249052609e8551138e0edc48d413d8a5201dc032413b80ee04ec511895b076e24c4011817a81cb0c3403c807d01ca050c7e48fcd0c6217847e9413b8df218fc8f3865507060e3407f88cd02760c340db86a510a6055409e846d0291055615b831115790526186863f00f201f407281431f9218c49f1868c81cb0c3409e807900fa3f7c31880e4828701e42f185e51ffa18c493a413d80fe01e47fb8fce8277223c27b83da824315444dd40f581ea27f2089c555138103d62a889c081e33f0402640db8b861b4c12180cf00ba090c2e180db17b62edc1d180f281b7154402e824301b65cac5d940db8da6090c2e180cf808e14ba062c4e709c613940dd81e5006d02e61398da6816b008c628409f994a22f204cc61d048902469978a8880bb0174a97805d012202649f8834b013e1b6c052c5c30ddd027e011805d107a1e6404f80ed0c3a32b4a668d16813f008c02e851c8133024402e8e9506963a6430e9559042d0246a40805d29d64f1a02ec0910486198c0c2884310761c548eb805d0fe204ec04c838116d2015c02c40998122090c1c0805d0cc61fc409d81851076475c421871501da1ad42e189892ada154463c834b04c601640009733027a10248ef95ab0b2612c489d85630abe0bac17884ec81230244011822f0122383ca2b4091812203b41d4833f01b90246011957902d21544305405d8116198c15e405780ae1ef402e40578622015c02e84eb061614bc36784e104f6087c5a2405d9a464fa202bcd2329a64fa2029c23d02d101360428087017a02fcb2e4047808e003c29381fc808f002c06f8047001e002c2938120808f015c00780470a4e2d34ab090fb1e22114c8824047809a3edc02b800f001613f414890ff008e440423a809100a643f495d809880a7440402990fb089e4412029c3f52abd011e026805715160a4402390fd0a4e4dd426780ef0cde191c87882c51e220b340298f8121f64abc8824047809a3edc02b8a8b0522149c02e8047013313e487d405d899e017478840918306022c6f1405d8cde1a248789105059a1134b814057809a003c0058a8b09c2149c0fe80df024240ac7db805721fe0174804800f0555017609080df03fa00c4015801d00665d34aa290fb08ee225c04591d5155d015e005800f0a4e017409081fd01be013402b84e109f647bc4fa887880bb149c06f81fd12ce240c31c8fb91c6a01ac0ed4057801e149c0fe800b151613f414885170a1e015c04384a323ee50e451883891206265c64f4057a0d6440c0e0902b01ea3edc03c90ff0922015c9ba80cf01de43c4a8182cd0f95015e87f906b2206070481580f500ba3edc021910101ae2cec23a80910e561d2c0a183bd0756368a026c00f0016013404c880b00ae13e42938121014a21e202bc00b01bd013600580df0a4e003c00581fd009a048443c80a5013e03a49ba404d83fa5d34a0180b502923ea2007c00b15161384007804d0a4e13ec0d580570d9602e48d896270a4a07741fa81128173009c02b86cb001e2a2c02684e109f62c2c00581af2e95015e0078a8b009a138458584fb0a4e14a40058643037a0c9c02b80df03ba5684aec95a680af0134545800f0c8602cc0d3800b27860f5c79b804d001e2a2c0d581a701660f5c32184e109f62c2c0de800b055218ec3c68f84809b013422f800f09f2149c54584e1161604ac09185290016190c05981b903c2133c2ea887900ae02e412785170a2a143c2009039025e00da02bc4f908be190c9d880568173002c54584e10d9622a419782112815015e29395cc809b149c545812b022a14a400580b30e02268c43c8cd11ec60d2c3108cbd2c1216a441e880911c2228c45788691a99003e294804d001e06440cb81230252020c0058a8b0c8602cc06285270e02015c1ea82c1058a234c15a828904d621e426780f1216213a43d380c91e462a7c1fe824e80af2a2c059804d0e02003c0c8917c809b0c240078123103a191c09581970252002c54581d1058a02cc37d86f500ae037c0268e35010600dc1fe846f10f21e9caec8e74809b003c323819715160744160881d001602cc37a80df05123c241338278801f013440e84e109f602e420a8021009a009c293800b02aa036c29380b909c213ec1fa8415009a1024294800b2d0605fc007820904c2064c18282bb239a4fd2130c4cf06520f1c13b8951047e44e47b6909d00921a1206dc4e109f602e41fa84150042013401384090a52149c0059683060a036c0aac2572e95036e267800f04120ca413082430cb209aca828f6d230242748ac80db02aa23e2130c4cf069a3db484e81550bfd08260c1856106463864266834d08560f6205cc4e109f602e4b10841883cf189415141dd8a52149c99a89a30e01076ea8185fe809b14a400580df09c213ec2938a8b01661c044d181db00420fdc1fa8367009a569a0edc4e109f602e420c404b8252048c02581d105590486090808b146d075e8ba90ed208e42f479d929922e5074696782c4837700d4097c6430b8204ba0bac0850289) (ReplayFast.packedGroup 6 0x29eb10804a813701e403e829e8097012c46588e5076e2342025c09b0046012a04dc83d0f0e01f403c829f04421ea4762800504863acc4aa404b800a090c41e878700f201f448095291d65005600280070096005404ac7bd00b9005641e800700961ea404a883d0f52005476296190135005641e880900960054b0c88f4807f002c01f4015800a03b403b807b00fe01e43ba837b064a22b400a82330442512c2e5830d0b4e1b3435880a721963fb40cb8c1a814f1b34b178403006d02562e1807b00f201f44688ec5118e1dd41bd88ad002a26c47eb90b922ce065c913404b907a13ac3d48023006b3b3c4804007800e00d2006c00d1d65001e41e87a90046001a01ac00523a61b6c0768912800f23bc762893c800b001c0028555138d001600380051185001e00280f5000e00141d488a10aaa251a006c2210431001e452855512d90016002895f000a289407a83a91301001607a852d009600343648007000a01fc03c807d006a0e147f6916903263b8c87f83710792086cb449178806b01ec03f83852195003604d800d003e0ea4006c93d0152261a003c007006a029c00380350752003201ac007000a012c01a83a911a1012e0978978806b04f400380350f76534c1d4895b05de56ec438403580f201f43c3829d0752534c4ad4007800a001c03c807d130e23944b1803500961eec3c387a9053a3b1404a890d06020e741bf404b9406534c51182ef2b762252003c007096e012c4c3896302aa007a025c007096e01ec03e804b0276029e054893c8097001c25b83a902aa00361d6890e800f04f403e80070096003403c8fdd032643bc06680a7130d033603e80070096003403c8fdd032643bc066893d03be21c2066c04b00fa001c1d480a9070a45aa054c3b71225026e06e8551128d012e003800d000a14a402580cd013602a2066c55f027902a64b1898700f201f41d181211271026e0cd81970135029e0ef8894813701ec03c807d130e23944b183a312721fdc4868ec504321eac113878b14220a74ac68094806b261c4b1801f874624e2003c0050c623b8c31980072c2e0c34a1c915e800f18cc00286311dc60034003801f013600d4053813d02de05ec054830d0c9a0332053c6330c623b8c05380a98d8a181a053c5051dc64b4c0f486c72e82039201ac62b000a18c437a868f09365a240778035125605bc42d409b8c5618c4a50801f000e18cc002800d027a026cb448e2d0436141435886c70d8a029c186864d0291026e00280790136025433a86711fcd026e03c8fe50de202544c382ef11c9007e3158005001a066c00f86ed0c5618cc31894a109723b8c3718278800f18cc31580050c62003409e80070336064c00f94a10dda12e404d858f0dc6468204dcb8d0129001e00680070d8e001409e863100f2026c800858f1f7e07148f2850503d1026e0068079000a04f404d8631099e01e40b5830d2872044a003c079027a18c400380a90b1a3efa089c143200502a6002862b027a001c0548195140e504c96940a98c6201e4800858f1f7e06540e286ed2826141436e80a7294e5a247f44007800a04f4319862b0c623b8c0cd8193003e528437684b9014e2e342c786dd23824d141869741000d029e511855f13a9026e3188ee31fa6064c00f90eb0b1e456a006c1850c620614002807b00f218ac319800d1f5e437c00f90d9294212e486286750129007e31990a501361bd4429928a801b061431580051dc601ec03c8113001a5a2416e80ef003e0c5c0b5830d01363e847d985e31f61003600682e72149003600680a9014e01ec03c8fa11f663ec47d293870bc6425a089c1850c6618ac002807b00f2044c7d690dd027a52840d484b90356430a089c1850c5600140d6813d02261a340d441ad8dea04f408981a9944605ec2af943f13a9044e2c784bf11aa25b403c807d0225061603d807d1f4642fc0c281a9217a162c09e41a9a14a126c31f8395109e18da0c2c07b00fa42fc7d180050c5a061437a90a5217a1bd43738fa300f601f425c90b71dc219dc04a41859f46001403d807d0c520acc851813d0b1e42f4852809b2512583c79c95b7215e42ec80b8ee11dfe171c0ac888882ab01f403d813b870a42e2090c3851fad03362a589ec800b00140aa409592fe288c1d4895a809725cc4ed83a9129500167bd8095073e01dc29484e3024205bc0b8813b0a8211bc236800503fe578c025400589c614a409d854104be190c1cf812102e202dc00284fb096a21840e88e34800b138c2a0846f0c863dec1cf8129084206e414582c3000a1b147c3404b8c860e7c0ff80cd035a04a402581b92d1d04ee321839f024205c40b784e327a215fc03884ad03fe4b640d681290b0d04860d4886b03922ba204acf7b0276025409e8185024204bc0de84bf138e0ea44a341bd80f601fc03e90d7217a0a9431890c321ba06ae33990da830b429458687b4825f15444b6409584be1b9c37a812f027605bc0b88093812602540dc86350c760a2c76088bc82f7152c4f2413b935604ea097c12f096e02541168155935604f20a4c551138d04f6501813f12f104be7598095025e3e1403b8197006a4492097c07704be3acc7c284b70dea1b9c0cb8095027a091c09788bd028a16e439f412f812604bc96c816f08da264c8fc413d832602541cf828b054a18cc01b91db021e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce0c1807302f906160d8883d01da008c0c1805d1ca601cc020408f82ee170c011818506ae06b404785611346062c047856100ea2d1a047c1b110861c5441e878701da023c7598221018206aa0d6c18506ae170c0c580232c422e6a0d5c4eb1899061601181770356061475982210d761b641e3883d0f32528c49341858b8606120d5c0230b8606140d5883d0f3206b475982212946477a0d6c5c3030a3acc11094a3189a31845bf924c835705dc01185c323a606120bbc3c3263647ac5bf817682bb05747b641a995f64ae4a33419b8e0a5a8207cc1b1107a1e6406a92b6815f0e6405783df10ce285200fc01f00b101a607c80688187096c14180d0805b3c7c01640698a521bd40618ee704de1b943538069020e15020abcf5f2132055c88640698dea030c3229621062206cc773826f0dca1a94a918069043a066c03a919503f2379a034c0692481066e06194d303660c4421d40c383361bd4061419bac4259d47594199820e59d20cbc799256e54920c9c0bb017e16120c4c20302d106160c48c2e82f70cec95b8b2b023629f2071c0e31b5639ac1d48d54827b14b409e40e3827a14b4129883901c6398412181b1107a03b470f8e5b1ca630141c089a720ca355455b96cb16d5038e41c802301c6321209ece1f1cb503ae1c6805681c72a6c67881b1107a1e642c092b71aa900ee32686110b520d5c0d8803b10aa03ac95888430596204c38a92a5207a561c24480e30279028e0f3895104ee115422480a31dad057e1319687204504ce0d8883d0f3204cc759822111fa16c4b50950c8267008c0af805902663acc11081b110861c540768185031a064c626817b189d064e35a8150831b274c62f4185835e008c0af80590362210c38a80ed173a2e6c0bdcf7f1241057e09980230b623acc36680ed00ea1914aad8f9329f202742da8b5f190215f48d18361285104ce2d884ab005e5432047c0431d6501865df80231a76060c69e86631879010e076822102661e2441680c1272619bc148806104fa0a6c14f82eb05e205ec021943102be262a021c4eb044203b46368adf0dae20f43cc833506761a7c18f818d0086023a0bdc4eb27260884099882d01da19e432586a1125a05ec0af943082f704cc41680ed18da2b7c36b883d0f324adc69395871a55023e07684eb18da2b7c36b8843102608c41ab867508fe023c3958727254a09442f782e50d4237444bd815b0edd0186076822102661e2441680c109d64e4c1ab96eb270a192c33d867905d60bc40af943118da2b7c36b883d0f320cd419d831f00c20a7c23f818d0086023c39592a504a245b4135913e80c3088407681330f1220b406093852dd6192c0af867b05d601820afc641080901862758241046216cc9c9822101da0d5ca188c6d15be1b5c41e88430f32204c95b83350d3e0c7c14387810f064a943d9931f0bde057c030876e82bf4e946e84133862a20fc1008334800b0014099415b800a06620aac00525bd052600289d080bf001402f4143800a497a09ec005216504ee002870c826b0014383412f800a1c0a08ec0050e69005e0028016823300143844097aa060052039c11900e61bec0768023012e2bc47be8d3d0b062d5204bc63f285a01cc08c82270f7a047437d806b04be025c090c3a917a504663de802302270be4637407381da4ccc08e80ed004604640398112823b2d4411080ed0046044c07693330233008c6378b9b2c320be2089d55918d10436005852e81eb04d430440e5923a1b9c2f540cd844e2574a5140ab804655b2054d4a329e5029e30e85ba81372dc42aa8e2680ff39cc2a88e2680f708ac48340799bf6008c6488abf00f63a2403c8b79023601fc36d883d0f32485c6b2407f80fe36f403d8e890c46186c7438d231d0501e603f8dbd00f2026c5bf8e80813701ec744807f1b7a01e437f81f501361ce40118c910c424a846b2409b804632441108eb31d02090c1138a1d181901fe03c8023192201ec7448abf0e721b6441e88450ec61e6438b807f16f23ed40ea811b02325b2c95e815b258a06fc1668221078a057c3d787590e52043203fc07b1d12008c39c86d9107a1e64648807f1d023acc11092b71ac901fe002802319222afc03f8117023a01ec74487390db220f440489eb0c4238bc9999255081e10341118e830e12085440f8e87097a018cac0913b059e125c32f407f80f63a2401187390db220f44048c91258a48f4110869f1d663a048138e2e80fb133c845407b8a5a01e6ab58e7a80ef1434aea404b852a0a6488f403586c6042c9a3402d9e5e3d842f48f70803f1a64016401595ae2abc00a8a9101561ef453583b701a1005656b83a90021003627c907e800f037c4d68a94800b0014006883d036200544b1801f000d00560028959001b0034003802311d60ea4486400d8f523b1400283310f32003446880152946243c07693332c4200d200ac7a91d8a251c00688d1000a0cc43f1807700fe01e41108eb300d600d4062854d129a005420480fd09060c341a5895b097a250a00ac25f000a13ec08a8129024618342a8890f01ba2bb42cb8420801b0cc43d4878700f201f475b809b0b0200d2003c04b0046001c47388eb076e2432003c04b000a001c1218015000a48ac03d807d142200344b1404b800a06c400ac007002a012c0028243014e58644f985511365) (q (ReplayFast.packedGroup 6 0xa4402183c7070a45eca8e83a902ca08d48d3864d1abd03060548e7d033e010a059c52d008502a6a69804380f2010c05480b301aa04841488741018236d2090c0d502a23574b10812082a304841d480d5015258846da412181aa010c3a08c0a81ab010c06a80a90166026c06d841d0242061c5ec41218242026c02180d5015202cc31f80db283205441d48c5282a3035405295588243035405980430136036c31f9419196e537c62040b3824202cc02180a901aa026c31f815117b2198c02e941918a505460598187008618fc06a809b0242198c02e941902f904860bb80431346026a059c04301360e7c3f980b3027e15441d48d408167010c04d839f01521fccab34043808602a46dc8d61075201e2021c079030a010c05492eb1991010e04d80a901aa010c0a881832ab206145ec839f00f2215c4218715107a1ea4090803b1a4236dc8e18259022a09f405994152ace05842d18760830b035402181510306556403c8185030f0ea45e241858086035403c815110ae210c38a809b0c860ea40c2803b1a82357c13186cd001e00945008306830b01e41d483ad196d060e03c80a90046314c0bec3a91881010e03c804302ef02a46da83a91ab9054606a8043015203b430e8db5023e33e2090c043015203540a8861d1b6a048403c41518442054406a804325364ccc67c81b1107a1e6495b8d5c82a3088403c802318e6010c64680d50d6a0504a41412181aa03b430e80c1875a33e2021c02301520354b1080c11b72314c5ec8eb30442010c66481212535030675980d5023e030467e81b1107a1e640118c8f04424adc6b040c19d66088406a811f018201e435a817d02ee05420bec0d52c422ed4076961f17890306b10802318662e7c0d880ed107a210c3c387150b02030208fc3ad00f102ae2d98641028a1e44a45811f131501160a28045051a522a054c0a9015605f473980ab0152060c3de8cf8830702a405581131ab905f605495730157035404d839904860e0405586ff20ca0f945818aaa8157035402e80ab02f3579c60440ab8156035412180a9007d02ae06a824301da008c03c809b1f3a23ec4a7805d2c3e236411089e28153026c0548b7f015502a606a84eb00f21ad47598221256602a20bbc12101a90506207802481ab035467f8d6302270edc03c40d580f2358c71b87bd075236ea053c4bd0049026e04d8a350aaa2a9404dc02502ee153c04d869d023605042c4874d01aa4b1204dc1410a4e044c0bb8b770282026c310862316e22dd444c8eb28137044c0bb8b7700462bfc04d813316e22d44053412fa52e155c08b812e822705dc0bc8b6516ee2dcc30d809b06ae108c0a085890e9a1b6441e87991012008c57f811316e216a481389a90be20b6410582510e1e1dca089c61b0136008c57f814100ea2dd4759823b00862b9a04dc02315fe044c04d41798a4e05020bbc52d0281029e0538b748283480c39641218c460092089c3391625026e045809a81b339440348e54811f008c65140619d160174608402581b20094030820680e7008c03240618226023c0398061070625a40fd408f811e01ca089c025040e01cc030808f113e07ea047c5c300460d5c0308165031623ca039c06100e657ac93188b3075a49ea039c207004b01cc08980610df200948f38b550aa6023a089c0730226009403088b326b20e7c9c7411382f201cc69e807317e6008c637831d06ae0184a69818b1e821582039c11300c201cc0908bd3028214b473c4141804a061c0304121822601cc1d48bbe80e7048412f80728243018437c86f724ee0ea49314113828204842b0811300c2062c7a0822706320c7465886c9070a0d3a0a0c023022630bc61e83a900c2313429488f300c90486089806129a6008c075898d1985044e089835702f1044e03080250df21bb41cc8072804b00940bc86e7105e0182079c38502c500963218027004a31840a080d98a5a0182012c0612bd6044c32081830dd60364079856100c20e3401386e70242338416b8024824319040c180f300c2158418d8f411d51044e6ef85510a5a37fa079c02701d6018206cc38300c1023e2968e0480e7376c030c177011e060c0398323004603b4030805d23be4ccc11080d90e0201ac12f8bea81b322cc1918381030615840768023036220f48ef93330442088c02e87a90f320d5c01d806b24ee081c0bf921704c600041688255282a1dcc1dd80f70eb2059c4da916e80c305dc04783230f7a008c08980d902ee023c03983230306158407688a72666088403089a517e6190c6f2854d00f215d427191e90fb6024e2cb809080c305dc047818300e6158419188a701b201842b08323030600ec0769333044206c44218715107a1ea43cc8643073e01340498d1b1b1a485c12c811504fa0a24a0a8d8302c21534a7185751b0d024e321804d073e158401d80ed266608840d888430e2a0ea46968d370a9a002c06282630d9a16e412c8d31049a4f343ed85750c620cb499780930a4103660bb808f064603640c28b5481b3008c2aa8c61030603b42dd4073811e05dc191808f02fa0364090807301e6061658f83a9166503ce2a980f307523622039c07302ed04860be938e81b31bf406c8177011e06143de817d1cf101865f9812100c105f60bb80ed011e060c10a8073030a0434011818302ee2e6c5f784db00c1) (ReplayFast.packedGroup 6 0x28e2719451041a069204ec54d0085026e8c591870a6e431a049c22703dd01260248d950a5a15446d340499b5e024c0248da88127001c0d8883d0f32008c6288eb304424adc68f40498da602d405c8daf166e01246d6834b083a038ca9a8bd71a3e184c38940499b5e2cdc4538bd71a3e008c62885c31b5e136c071834b1b5a365456f80250092018c03fc6cd04c6290a03cc6c31d6101c61138ea2808b138cba0941f095201c200fcc8702362db2003c05b001a1b4c02d8093013a0364011809b033601e411d864113160904a6785b327260884012852722e2481c083804509c615d44b380072dd6192c03f852b0da2028c00f81c503ed007e4a886232566007a051c6d3008200446c992a10c462b5203fc52710d615642ca8f6906ee028c12d8a3a800f481ca6780251dc618c4a4581090c1202dc00386d109a6028c29580c2808b19042d9804480f3016c011809b0336027411080792a4206a203cc0a90da6037c06c805b0c8216cc9c9809b013a024c011802500fe149c08383a10dda262c03c92070a6203aa083d1251206083c0a2407f8136016c01185b306d202a436980df00b6008c04e809b01b2190404983a10dda262c2938641004a1b44903807f0a3e03ae8f7865881b3027404d8221004651fa04dc05b0c82027401180a901360e6406c955d015710549c98a0b02460bf40b880aa813702a402d809d01261b4c075907f0c82557420b841501be19042d99393120e14bc08493852dd6051404d807d046a09e2075c6d301be02a402d809d01b2105420b80eb0a4e041cb758109a91a3b8c13c41078c8216cc01282e52b06051445e85950cb103ae474805a81b341fc02d40a9ac42016a04eceb300b5024e02d962100b60664759405b8046024c02d8049075a0ea46594093804a02a4310805b10ae20f44048049081e173c110854d0086027404580db04be138c3ed857527aa024a04ec62110ae20f41d6809d1ca62eb204ec3a91855016e024805b00861534a3e8cee80b702a404580db09c61f6c2ba93d50092009431086db107a022c5698e53175a190c12f839f2666088407540498152036c0128621013a0364011805b0daa149c4c28cd31b462a4c6958c5f107a20ec6d8831b081e4a5c4ec88090f4604e42068efb0092045c11183b306be27c400b405b804a02a4310808b00b6036c42b883d013a138c3ed857527aa20244578c2d081e394c2e78be50442190c12f839f01d74cbc12382c5051252ca06cc6b50d76334a02dc0430152009404e805b01d6022c09580d881d702a4045805b0da6027406f80db004a1884321841d009a031409481230372003c0dd839f0256009419786b10da213e420594ef240e28e202dc023004a0274054804301b6149c04586d301be036412f839f00b6168ca818a61275e004206cc62101b6149cad186d5107a1e642a68cc5189e53345ea40d5aa3e2322060ccbb1a1d02a67b1809d848602a4021939d01520274121922b0182010c41d879b0a4e153470e8fd515510306121947a813b090c04e40a9848602a404ec09d2a5902a605486ff09c6009c05992190fb607d405740b389c601ac334886281535864121952d2c320276121809d19ce0edca39409d8aa217d203ec6410b6e46ca03cc04301521904aae864109c601e42d9809d20fe267c1c589a3201101e627180b30a8604242d985411d6641fc295803100fa030403c85272b4901e632084e30b6602cc2a0907f064e041c03c40c18c8216cc8d99185020e0d42059c0310b66190483f8327004a1ba405991b318da19642cd833c8167138c06a80b3289a09e2059c0c1020e02ca06ac6410b6618d42cb81070c8216cc83f832700f301e401240c188da208a059d3930b6624b49c285471e16043c0b9877f25b64f32054c043035e01fe2d98641013a138c83f8eb32aba2594189807f01370094365852b024e3afc961865880ff19042718eb300fe41fc2d989650a56481c01282570b3e196203fceb30c8216cc04e94f92aba4e4ca188965240e11b4189807d20fe049c03f94dd04d2165c7b483db0e0101fe093807f0b0a073c58b407f8b2e049a03ec6410dd24d642d9864100d241fc012807d064e01e203ec0690d8a14a4320936b004a41fca038079899e1962021c043016601fcab34043808614a404d8399018202a402180b300b60354013802500f233dc727813900fa12f40758e7680fb02cc0218027071a03ac03e407980f202cc2be80d5004e009402184bb022603642af838d01d6133c8ce40d9808602cc0128e5101b201a426795eb071a04f430c919e8227035401284bb00f2010c013840f022657ac075813d1e063952089c0d5004a010c03c80b30afa03042af81e3022657ac67d411381360e6406080a90086016cabb41059cea009206ac0c119c6044c6a040c180860e0c03f80c11b4a010c1c286c9245a36e406a8db7004a14b46d9957d00f1035603f8975008603540b28db481ab01fc02180d5056236ca06ac0430b86008c082809a80ff008c03f80430a5a55b203fc11f01aa01fc68040d581aa01e41d6959f0b860cc404d8043078e0354082c589105e0e144f481048243186401240d5816604fc03c40c18a52010a054caa5008615442968aba80ff02cc054807f2c4205e2054c0a9016603047ed8025008603541f8861902ca38a206ac2ef00f2))) (q (ReplayFast.packedGroup 6 0x90c2e1803e800b011430e800500d6088404581b1107a20242e585a72666000432180170d5e1394271814503762bec042807a802f011430e800500d6088404581b1107a20242e784090b96169c99992b12a3e13ec01181b1107a1e640358221002e2bec3828b5e800b170c02d800104be190c04a832506321abc0d888430e2a20f4404883b02fe011430e866f0da601343808589000a14c42ba87db00ce02b46a68c3f0d6a00ec999923b1a8e088408a932f00b902b60d888430e2a20f43d48799075231fc05a80ce80cf170c3698001008e011430e896b189e2b7c06d8d1c800b00043698643012a0c9419686ad0d5e06c441d91d7107a1e641cf85c3008e010c0028d951b46313c68e958b242e192c08a863509f63e140334005808a19bc0008643009a02540f2893307ce010c12f86d30e020c9418c81b1108e1efc41d91d710861c5441e87a90f32170c023861d015a02d41d48d3f187e0344ac5856709ba4ccc1148223105219443298005068d02d6000825f073e011430e8c7f1a9a4ccc90b8221022a096413e85a326825052056c043036220f4aaa80ad0b5200ec41b84dd1c4502b658d8e46812b0004022866f015a00ec321804d018a025429881e51292518c9bf4095836202b405a80450cde008c2c486b5107a202441d817f0c3a010c04a83a912d6313c06dca87266608a41118113025d02d6000839f0da601143378102815b0004022866f0da604440d8883d1012011430e8001073e170c0118c7f266608840568025081a1b4c0238223045216243cc817f018a388c4e28d4d15621ae490b84db025e0454723853109f6518c0f28418815b02c405e85350f9e28ca052c903008501160568001016a0e7c00780db0c8e0d2c22f80a512de368c6ca8d9d10ae20f4404942d1b323bf432592d92ace0114436835481b7000405685c3137a367c01f8242816b02d46a480e1048902d60458001015a2074323806b044203b46d18d1d166a587c627839b285a154c6cc40ad816a02b46a640b5815a029405a80db01c303e404540db9c960854067c4db1c8d02d6056802318fd02b61d480a510ae20f40008d49015a0d6420e839b00d62c8461f82212a56046c06840ad878e170c36980cf000102566a4803b1a8e16e436686b100020e7c321804d036220ec8eb80ed0da613c437684ef0e02025461080ad0a7202d432592d9268640741448bf6816b0004ac482e918962a22056d3ef2b7a151204ac5b92102057a02ec39f04be09645448861051215dc3bb40179a8e4adc63c4001802e090c000802300ba1ef404a8a1702d902560008017048606c441e87bd0c7e008c37e879901da479c0359257020d000602e80170002090c3de826480c315040214001812a005c121802300ba06c441d883d01da1ef40568061016a1ad400080dd097e03f2000c3810f521e644048357256e485c089822901b23044131800105a2505407b805e81b3130401240b5982e12fc60140ad802e0174121803b09b62f42030c017048606c4421871501da19e4325805d0f7a170c056828100c102b600b95530485025600b8243004601740d888430e2a03b45d5803b174a025404cc1810cf1025601187bd01ce12fc5ce405d802e02541214017802e017406180ed2ab20262031c86b0085005e00b9699002e2f5402e801700462e645de80b5036220f442187d710122f8430e84db0a4e05045ef8adf0b9200940568062816b005c2e180b5175d005e02e809917ca06c442387bf10861c54076805d0212309c00b82f30796038433e401780ba2f940d8883d02122f441d380db0f32485c08e80ed1012047c99982290446238c61383a50232210c38a8143024e005c0e984b31805005e06c81b1107a1e645e89217023a238c07693330452088c404811f002e1e1409d926b0f5205fc24c849728c250540b385330fda149c6034127a64a052433e411f881a009208ec1171491044e2d583ed0d45042602e8be501da0ea45e6803b179604240c09588821301745f281b11076475c1d48bcd00762f2c35a810903021bca084c05d0da6036c2c48be501da06c441e879926660ea45e682ed05e6233c35a82230452210c38a880907621bc40e9815b09161f9408e801102120cdc34f83210b9204d423d840d09890426467822304520ccc08b81350a4e16ac15f8bc281b7036c0d8883d01da008ca5483a9020f03742a880fc80bb017406c40fd9782394c61f405d81fa0174b4e80fd00ba042408f802300ba0ea45d540fd804a18fca0c80c301da044c40480fd1ca6041c08f8bc124aa0d2c5e5411f8752136c1a58c228227170c41e81b100b5041e08385c300b603b4aac8bbd0696136c5ef410980ba5a62083c02301fb0d2c0848107189e03f462c410998fe32a407ec14101f9041e3058025081e03f41d48c448133008c06181b110861c5404c8059020e06345d541078132030c0d8883d00b2210c38a87d710121ad401d8025020e0ea46278c5900c605040f640ad897a02b2083cb97187653ec61f40d98046022c0d8883d101203b4035822101b203ae0a085ce81b3022c076806b044206c441e87991012170c2e5944b0d3e0cd463c86cd14422bea061c5c300b502e61ab88af293d02d61ab805a815f22ac5c48ea71aea04b41e380af2c3204b2057cdcb03ea1bfc26f84e3243202ba054c03126c1) (q (ReplayFast.packedGroup 6 0x6660c4919e832f07244dc4195807e0182012c4570049063e2218024831b1124012418b888e00920c4c44b0049061e2288024830b11540124183889a00920bec44f004905ee222802482ef114c0124175884600920b9c61f0049010e2a2804282df151c021413188da010a086c16f0085035e2378042816b15dc021404581920112004c44300110196b0c8aee80af008c02b4045817e226a004c0d7001100ee1d480b4800f001c2aa817702ea05cc011803b02624f5408680648077001c2aa817701c20edc0ba4007804600ec003813127aa05dc086817507520194022403b82ee0edc01d415b806211740a68096821b149c086404b82b6012c7ec82931fc5012e025829682f3008c0294177802e155404e4175810a155401d41738752033a0b8c09d019e05b61d4808482cf021406888f101b505860c7808482bf02cc2a880da82b7447c7e18295224d0496092835882a3034411380da829312ec01241118a6204420a2c171008503ae2a880d0815f033c2a880ea80030004057401f8002007a0a1c0011839025e0008096802b000400a40898002022209fc00115e901be000806e827b000441c413b80022baa09ac00115c904ce0009602826300042a7412f8002068a096c001069904ae00092e2824f000495641258002492a08fc0010ccd04760008cd08233000449b411380021182088c0011c6d04360009538821300044e141078002242a081c001130503f60008a2681f3000473640f78002355a078c001190d03b60008d2881d700046e140e78002374a070c00119d9036e0008c0081a3000463e40cf80023682065c0011c9103160008b908187000462e40b580023122059c001182902b60008be28157000461440a380023422050c0011ba9027e0008eae813b0004726409580023602048c0011ce1023e0008e9a8117000468c40858002352a03dc001179d01ae0008d7e80bb0004660405b80022582029c001195d011e0008d14808b00045a1403b80022cba00bc001172900460008ba8800f000458c40058c2a0092000c01700d6001c00280750046011c00b80010166319a003c00100a600140088007007a548a003c007036220f43cc82210da6174401d833506322b1201dc0170579004600381b1107a1e6411080170046045441a4005800e06c441e8799002e00040358221000a00ec95b9314800b005c0358005044206c441e87990046149c0998025002200ec0d0804502f60cec19a811b0d3e2c8c5148b308077005c01d802300b5001600b806b044206c441e80230009011e00b806b047600046338007008e005c035823927aa138c00b8cc726fd011e00b806b047600ec36980470002124c02e841f2939019e2a1804280bb000400b8023276e2e2a026d61d008500fe2718042802f005c01f852700f500fe00b8007272631b450f907e802f008c02e80172c423acc11880ab20fd005e5a7805d0fe6021403380170116010a00bcb4f00ba1fcc321804d000e2bb412f8017007e165c2d1809e80cf00045a7805d0fe6001c0d8883d0f32284c720808f1aee02542a692b7002e010c110803e80bb2d3c00381b110861f5c076802500020e7c02e808516a206dc0338e41011e35dc7338ea1159a153443484230086045448180a308125a1c0ca80a108b5019e0038b51004a1ba437581b110761e6c42187d701da02b403380b5084648dc02184e327aa1f6c2ba809d1f32102404884af08ad027637486eb09c64f543ed85751f32027404840b5807600049ee40678076019a056c00716a2009400086e90dd606c441d879b10861f5c07689571aa635c491b804309c61f6c2ba8f99012212bc8e28409013b240c2ca953e8123001c5a881b11076475c01d86d30d26192c3328ee520cd0216000803b000e06c4421871501da009404a8085013a02446928bc929f635ca04ec0070362210c38a80ed004a00ec011800100b22e8ca7d8c56812300ec00381b1107a0004045804310861c543d4879901da009443492b7075204547d58dc917ba0244051408580760004042405d969e0e7c37580071d6616cc4d18133283a08c445b897d2b9602dc065926f00ba2a7c83f405d9d6608c49c9805d08de0d543c985992465025600381b110861c540768025007600047528e41183e53ec6e6408b8002153401d80859b360ea46a2407b8002014ea398053075254b2029c03b00022b2a01dc0010076001c03d80850732022ca76809501ba3a340d8883d0f32008c02981150002303c09881890f5203b47ed89032b9e0584a0a829313f604940124095800e01ec042839929da000401d8023011606c44218715107a1ea43cc80ed0a9615440218e3d28e62fec63b92b7242e045448180d92b9e024633e816105265052045c4eb000d021603d8007000213aca99407b8f7a001a01dc00100f65884b0c8085007654b41db946a810b000482e407b8016008c32180f100c9019e0008da90752354a02ed41d11d222f202dc05b0aaa2c249148af680b731fc61f83a9189d01160d8883d0f324adc39b403b80025032008c6d300224adc0204005832e444a000c0050002138c04e401789c61394355864302ea0312000c0c3000a000400b803b00d61b4c2a68043021a00fe12f85970aea1f6c048403b800a4f5404e40178186001411080ed036220f440480ea800b0004002864301e2) (ReplayFast.packedGroup 6 0x37c013800d000200b48d7814102a2003e0078006806b05048d7402d89f25d3482f8f6d02ba05649a39110801b00342938065099e14a4096800b00e2037c00a802d03ce0f3c1eb86410dd900b60388529001a149c032812d099e002c27085190a26145c0168edb20be060c82b402dad06018c06f83c7002a00b48df90db1eda46d429b8f45031646f488891af13f20f3c1eb92132a22573a016c063006a05ec0c18f551e0e105402c933f298a129c03e802d027900d67ae8159221600d49bc40718a520054006852700ca04b4267919f0cb63d340c1851723250196294811e80b714a400340599eca14dc7b5400b8a52002c275805900b604a4003405980b2016e29380072c46002c2708b2509f5016602c8123000d012e025918880b3002c9c9864129f23f82025cf4d0316464a008c1190211002e01185290016016400380110252048c00081710282012c02d802104c642c47f0405b80160004008811500b2149c0b881410aa202ccaa3816880b30004367800b09c2149c02c838100ae133c096918901aa05040a8912e80b313e4008405182220182025c00107e2016c08989d9020d004602585290022138427d84090a4e002c02c800102d20374113805080b314a4008804b09c213ec204800b01d600041138551010a01464ec893f0041012e29485270016057a008c04b0a4e002c00084e109f6008c0b9840900a20044059807b13b215440a840518a4e008c0448001044e0004025817309c213ec20489d90a4e0582025c527027d011e01f8f950d9a16e4320872f110e035c9d24045810e05ba01bc0812965006600c919a802f16a406d954301a1004e296801326e2001a009c52d0026148c00340138a5a0c44009830f0dfe09b41e98867002e032401b84d30b4900de0e68065000d005e17f86ff142a011430484a91049004e009852d05fe0c14188802316fe1ef43208b5b27624f0c293815b2d11004e296813d060a0c441748023000216a40098527002e014c02c803701e220b440b81752079005e182831105d2008c2968017008e012c3ce949b242e01ea025c80d0e2a512cae381328027000409e80170286004c43f80930282032a023c0ab00e2027a01bc0532b8e016200ed053003a412cb05904d03063b4a00ec17d02f6413c763904c802f045437f8017103a00dcb5981f50732069c00e91fb2c1e13ecb54868903d5007600b8115006e07d41cc81a72d66207429d84fb036a4f6200bc1150a5a005c003852d0a4e07d41cc81a72d0e025a00bc0470a4e1bfc02585a507022cf437f804b0b4a14b408a80150046149c00e84fb0d4e1abc01f88b500ea005c028407589f61abc29386ff0b4a1a9c45a86ab0a5a0054b599619251203a426984a112a218142ec8020803f153404e401d809614b400a86ff0b4a045400e8950802f007c2b3801680a3055c0288ef502a63c62028c11503160564102404b8a4e012c1c08ee880971bfc08a852d002a1654293804b09f61a9c357860103ce01441028187031e3c52028c15902a63bb40c78eee8097045401b96b300a21bfc8f3945526e1011e0fa80378a5a001a00bc0530236005a00cd19d0a6e4332001c3f102ca00641f884f30b621b1420a841700aa57ac0d781fd200e14a42da825d006e1ac4b17810b00061b9c2f587ad1f51000e0d786c50b6a0fc4771825d006e042c08785b12c5e57ac0fe891d0f5a09b40238439240e560c7a3848520c62f9475c8003030a3d6ca48815503ae0b548c1404783fa011c025929e803306bc27985b10d8a1ac403a85b10d8a10541f880790dce1ba42f594210032043c17e4079abd61b1420a8529026e10e42da86eb2c5a53540e140758d8a105420b83f126025374ae194b9006e13e429485f9021e573c37586e9026d012e75c81830095015600e80750a5a05ac26740479d96060c42f401d80ea0304095819b082e015402885272eba000438c802302e603e402c801501ea092c1318047003a0c6cb598079018a4d8c3d240f587e203d46fb419b833601d42d8841507e2067c36689330f1e1ac20cfc19b00ea06bcb07841502560fc40d080ef034600dc0cf801c834708c413a41a18182066c03a81af2c1e105409583f109a61274250860904ba00dc08e819fa8a6001a0cdc00102e601d40608f8107e25d344139471013e01ac1db8046803b04ac06f801c8257133c060c00700ea03046678312818301d4060826302560474188937104ad04ae03a89a302561064330874e825701d438c812b0cc20fec302412b93461062060c9a31f02219403ac0c1004201d4267811f9346001a060c11f00d203041ab812b03360d5c7b1419b800a0d5c65e40c1823e534c060812b871a4fa2060c06902560304666412b800a01d49fe807529a6133a08fc4cf00eb14b403a40a994ce00145344075827a008409080750256048403a8641019650ec2aa80c4804304f40028000803b14b429384f90b420054a81811f027a02a400e8021029a1b340cf40a98a5a0fc429385a109f20054a81811f027a1c640cd81a109e6106405483fb029a54ec1b596ac834301d42838b3c823f149c2d084f90a5a0054a8196870e320484002800100ea105c07c80231e0a05d408f904c833f149c2d084f90a5a0054a81871909e6066c0cf801d1e3a05320cfc3f1006e042c35885b10831066e01881cb0299)))) (q (q (ReplayFast.packedGroup 6 0x1c012801723250066000852d001600f405280078032001c039403da33e13e48c481771e99006601e865b0016006490384f900950066000852d0022002c00c9101007a196c0fe962d09ea015c0c8819702dd00f600085290022000400c9101038e3d340a580330a5a58b421c800e80333d340ac8e63209e13e4080810525a2145c90396870032018a01dc0d92c6500960058f4700b9000e000800300d23a44012800502d63a52012c001000601a4748803b0002008c0b480030fea00040088ac90016397c0348e910dea37141428139182e4d9432391e91705000e01180dd0006002c00880011b8a28141d180f31a15000e001840920fd000e83f80111d323714001802505de588460b40038242000c74a40258002002c74c8881099e397c33e882d0faa016c0128e950d8a16d400b826d230100ee0a08e38807314b40004037870a000201ad4d30001007e00080ff043a465a008c001071a0042001c0030001004600f8010804f00c402782de8023000401b8035204a1a9435395eb071a0e0c00880270df20f7c37584fb0baa11743ad82de806f00041c695eb002214b40059213087e00dc93c8311161a041201bc001002214b47d395eb071a0e0c790403590420002008c001071a000437c839907be000401c80370df21b9435384fb0a5a002c00885db006900e600083990df21bb401c86890cb900e64fb8000806b002c0829207032200d402b403780020e3400f4021802e003c7a4401f800214b41c189ff27d2133c005960b003e003e00b800f232d007e7a88f49002b015400b40138002000c80c4007800e58e456440078ace001a007c185232500360bd81771e91001e2ae8ab48003001cb108000801305d42b38156800f008c0078007019e000408f8007001e02b42a6801501ce000405380ed0016012405086bf0186040c0338357008e04f43268175024219e4415882d0f32205c90b92b7044a17cc01c811700bd001e00380011d6600046bc8001001200fc00989a3001e002c00680a5007a174c00f8031028a01340b784a51ed2069493880b712fa011c08e401f8002002401f801328610036004803f001a004e0418044801b048ca1880008013007c2a6816c800301c401d8001024a1fcc37d825f0c8e003c08e800d0012002c1848b510996008421f801503aa09248874001801e04741ab8013001a0164011803b0cde0024000806f044e0c4c09e8021006e014c0b38e53102205043f787a113b20cd43db915080bb481c0ca403b80ba004c032806b0002027401d809f028205cc4ec406b80ba00341d48065801a000403d8085024e01ac0a080a72afd017600680090002019403a8085024e01ac0a080a71e06009409e87d9075a20cc04c805c80eb0ea4006406580120004005809d00ce027c0a08173014e00943e987d9101220cc98e867900fe04f2006c007001e00340328001019e0284004814100ea107407380a71e06009409e87d91066026408e40758002003c006806502e610740734065801e02ba006c00f019e000401180c30282003202cc00b01220ea407b405380120004005813d004202343f0403780ea0002006c00f01da0c740568227066a1e7440685cd00ca04f2004c009001e02bc0048053075204d2004c067006e02742a6800b000e002401b8079010204ec131841b0d9a016407e85b90c1e21d4086800c8103001c004803701fa003c0508053002605fc20d8001022a485c3ce880d0746022c04e8141024a027c98e813d1f0651c203cc037003e00fa01bc053001e002c0338037027a0ea40ba8048806f00dc004800f000e000403c80cf001e002c02486bf02fe049407380a702e6060426c40798752014a01bc009000e1564029839f001e004c0bf800100f2159c0ca8063024a021c08683a9019e039c0a0817313b20884098932f0a424d7c144803680f3003c00583a90091014e00580f700ce014c0ba813c80cf003c08e405388363f12004c0130836000400580530012025407b8175027a019c366808100f2050404483192e25022611383350f3a2034285812729e10206355947080f300240424067801e03b41d6805c8013019c0298079001604bc00780a10026000411392b70f3a1c543c5809f05de05cc06982a10cfa00244ec40798016019c189813a80cf0ea40334075827a0084a25406780a6004c0008227001e002c0248175027a01940a080ce80cb003c4ec81730626039a029c00f00dd00ee0558001044e05e2009c00f0046014c01d80c2801f004c0074011807e002c0c881f100c600440b7400f801e04d40b080650aa20edc070401180ce1a52007c011001d01ce2ed919c80e3002c2974067818e48c2032c08f076e028a02dc1750242009202cc1f32091015e27a819100320182028c1892b8a413201ac09b030e2822016ca090312465486485372321005e00b8183031a3d3200bc1991ea1003e0058072801b02d4033400b8a52149c0068001001605cc02c813e801714a400785270a52002c016801700a2037a016c529002e002c02b811c802f008c0068529005a000427084cf025a19a45a284fb0426084408a80350a5200340008017115204f2016c059005a14a4293812c80b30164028d6e100b500b6016852909c2149c1b684cf2bb2016402d81b52c9e3b340284059801614a408e402da27214a40058015233e) (q (ReplayFast.packedGroup 5 0x13e4023801d007900360128f20800b011400180010072001404485b10dce175400984f900f2423c07d9052800b0034001800b01c6003c3208004801f000c0058001075a33ca006c003000200e401d4005800600043268121234e189cb1085b300fa020413c40038072003403c800d0006001453383ad00ad00160068003002a003c0548005075a014a007c00f00460034020800b002a00e400b8ac3156a29942d48175019a007c52240178016005c882858d2345005ea2e8069232d003e01c803f002a01cc005843f001e005a006c00b002a00e40068073087e00fc02384f90209011e003800b00e610fc0288017801610fc00b8f48807f00e4047403da10e00f487e401d801606340c7908f220a46340a984f9003900f60a9904c801b540c27c8ebb001a001c0be8374801b540c27c8ebb00160054763800d06e9000e023803d002a00e4001805d03be00fc27e81750096343c00291050092465a01fc03900aa002c01f403b8006133c01d8006807f000c01f8e6e80ab00f401c800300ba077c02a804700ca01ec0358cf51cce16a400280cd211e4414a7b8f7d00b1017602e800b1571017602a8039008e13f40ba8acd14da16a400280cd149201e400fc0650c8e007a02ac047007a005401c802318720104001802303be012c0058c88809713f40ba8139210e41ac024c073087d011e01e80151a2500f601e80458016012201ec055007a011a01fc0d9007d00f600a8039007900fe2678006807b04e427e8045007a152c01f817500c2421a00ac0150072023426780070292036445c8094804b03bc02e40158072000c046804b002a009404b8173075a017a04bc00b211e133c00380790272029c70d40258072340c0b9905309f246340a08ce4802b00e4001804b002a2994681817301f6423a00ac039011a01e401c8003001600542ed95ef0272024c8464015822a002c0528025002a04e41d68048802b423c00a9086809700e4046804a80f3133c11f80068097012c1d68d0680c3481ca2d80608023004403c8cee812b00ec00140938ab6159c0014011802202e2034c01108750006034800081230394000408f802215ba046c0ff0001022e0ce800081132474000408582ca0002040c011068101fe00883e080f748b40004079802222ba03ac011197901ce008962c80e31b74000406f8d920002035c6c70001019e362800080cb1bd400040498022012202fc0111b7d0176008831680b700440ff4059802207f202bc011151901560088a9280a70044547404f8022371a026c6e50001012e0088dc0808f004466940458022374201ec0111b89006600882fa800f0004296800b0032) (ReplayFast.packedGroup 3 0x4011819302c5000e0278e3b1d410006002808d0002000c011807b00d6053c0a68027018e0c2479040058016000c0a6800d021601dc03886b10b72000c0a68031029e031c00680710192042c133866d2bba0012006c003029a00cc018814f0192031c026806704ce19b4220800580da01d2001c003000200e42678003001a022437385b10baa019c007800509fa00e40108f47240e501c21980bf28621d5402180930026468a006c003001e08ec0008039002a0084969800c802b000c007823b000a13f40008237087e006413c400f8006024445d80030122001427e86e7009a1a942ec960b007200042678007047e))) (q (ReplayFast.packedGroup 2 0x401a84cf000e000c2e1800100de008c497800502c60034041801b005600bc04394c90059000e001808b0001000e001888b0002008c0b14003800201bc001807b0075000e001800100de008c4978005001a058c00d802b005e02c405d80bd017e273ca64911900b60022006c0010046018c0418162800b) (q (ReplayFast.packedGroup 1 0xe2a88010800300dc01c80030002098c1b780010006098c0038001004602ec0a38004800f0004037836f06e207646fe8028800b02140b140038016) (ReplayFast.packedGroup 0 0x4001803900fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38900 : (runProg 6 (evenMask 217) (s38900,get4 s38900 0) p38900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h68 h76 h84 h93 h100 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s38900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7030,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z4670 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5266 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z5690 u100 100),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4020 u76 76),Z7235,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,(R (R Z4824 u76 76) u93 93),Z1025,Z1025⟩,⟨(R u46 Z1942 46),Z5382,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2908,(R Z5827 u127 127),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R Z7448 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z4945,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,(R Z5487 u127 127),Z2207,Z2207⟩,⟨(R Z3315 u127 127),(R (R Z6769 u28 28) u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z653,Z4463,(R Z7725 u116 116),Z653⟩,⟨(R u84 Z1425 84),Z5040,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2450 u127 127),(R (R Z5586 u93 93) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3822,Z7065,(R u65 Z23 65)⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨Z2680,(R Z5723 u102 102),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),(R Z4067 u93 93),Z7293,(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4847 u76 76) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5406,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z5856 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,Z4340,Z7506,Z472⟩,⟨(R u57 Z1245 57),(R (R Z4968 u93 93) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2234,(R Z5513 u93 93),Z2234,Z2234⟩,⟨Z3355,(R Z6799 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z692,(R Z4508 u100 100),(R Z7762 u28 28),Z692⟩,⟨(R Z1547 u93 93),Z5201,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2498 108),(R Z5606 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,Z6919,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7107,(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z4772 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,(R Z5332 u93 93),Z1817,Z1817⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z5742 u102 102) u127 127),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R Z7341 u116 116),(R u71 Z327 71)⟩,⟨Z1126,(R Z4883 u76 76),Z1126,Z1126⟩,⟨Z2047,(R Z5429 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3032 57),(R Z6724 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z518,(R (R Z4374 u93 93) u100 100),(R Z7578 u28 28),Z518⟩,⟨Z1320,Z4988,Z1320,Z1320⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5534 u93 93) u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,(R Z6832 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4547 u102 102),(R Z7848 u116 116),(R u7 Z723 7)⟩,⟨(R u31 Z1574 31),(R (R Z5224 u93 93) u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5635,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z6947,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3973 u76 76),(R Z7170 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z4800 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1873,(R (R Z5352 u100 100) u102 102),Z1873,Z1873⟩,⟨(R u117 Z2852 117),Z5802,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4248,Z7404,(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z4925 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5453 u100 100) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u108 Z3107 108),(R Z6748 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,(R Z4416 u93 93),Z7636,Z599⟩,⟨Z1369,(R Z5010 u102 102),Z1369,Z1369⟩,⟨Z2409,(R Z5563 u93 93),Z2409,Z2409⟩,⟨Z3449,(R (R Z6867 u68 68) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z779,Z4624,Z779,Z779⟩,⟨(R Z1656 u95 95),Z5244,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2619,(R (R Z5660 u100 100) u102 102),Z2619,Z2619⟩,⟨Z3670,Z6981,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7042,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4682,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5285,Z1712,Z1712⟩,⟨(R Z2662 u116 116),(R Z5695 u100 100),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,(R Z4027 u76 76),(R Z7251 u28 28),Z247⟩,⟨(R u117 Z1053 117),(R Z4829 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),(R Z5389 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,(R Z5837 u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z424 65),Z4307,(R Z7466 u116 116),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R Z4951 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2212 u44 44),Z5492,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,(R Z6776 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u46 Z665 46),(R Z4468 u127 127),(R Z7743 u28 28),(R u46 Z665 46)⟩,⟨Z1433,Z5045,Z1433,Z1433⟩,⟨Z2454,(R Z5591 u100 100),Z2454,Z2454⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,Z7071,(R u65 Z27 65)⟩,⟨Z884,(R Z4734 u76 76),Z884,Z884⟩,⟨Z1788,(R Z5312 u127 127),Z1788,Z1788⟩,⟨(R u117 Z2748 117),(R Z5727 u102 102),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4080 u102 102),Z7299,(R u7 Z310 7)⟩,⟨Z1108,(R (R Z4853 u76 76) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5411 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z5866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4346,Z7516,(R u106 Z484 106)⟩,⟨(R u121 Z1271 121),(R Z4973 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5519 u93 93),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3373,(R Z6811 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u110 110),(R Z4520 u102 102),Z7798,(R Z702 u110 110)⟩,⟨(R u31 Z1557 31),Z5206,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u57 Z2509 57),Z5619,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z6924,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨Z915,(R (R Z4783 u76 76) u127 127),Z915,Z915⟩,⟨Z1824,(R Z5338 u93 93),Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z5750 u102 102),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4192,(R Z7355 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z4888 u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,Z5435,Z2055,Z2055⟩,⟨(R u121 Z3048 121),(R Z6732 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4380 u93 93) u102 102),(R Z7592 u28 28),(R Z540 u76 76)⟩,⟨Z1328,(R Z4993 u100 100),Z1328,Z1328⟩,⟨(R Z2347 u125 125),(R (R Z5539 u93 93) u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R (R Z6841 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),Z4592,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u31 Z1614 31),(R Z5229 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5640,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3644,Z6959,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z156,(R Z3988 u76 76),Z7191,Z156⟩,⟨(R u84 Z997 84),(R Z4808 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1908,(R Z5358 u100 100),Z1908,Z1908⟩,⟨(R u117 Z2863 117),Z5809,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4256,Z7420,(R u71 Z364 71)⟩,⟨Z1182,Z4930,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5459 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z6753 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z623,(R Z4424 u100 100),(R Z7646 u28 28),Z623⟩,⟨Z1377,Z5023,Z1377,Z1377⟩,⟨Z2418,(R Z5567 u93 93),Z2418,Z2418⟩,⟨Z3471,(R (R Z6872 u68 68) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z784,Z4644,Z784,Z784⟩,⟨(R u1 Z1663 1),(R Z5249 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z5673 u100 100),Z2632,Z2632⟩,⟨Z3691,Z6991,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7050,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4691 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z5293,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2667,(R Z5700 u100 100),Z2667,Z2667⟩⟩,⟨⟨Z270,(R Z4042 u76 76),(R Z7256 u28 28),Z270⟩,⟨Z1076,(R Z4836 u76 76),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5396 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2927 u116 116),(R Z5842 u127 127),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u93 93),(R Z7481 u116 116),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R Z4955 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2221 108),Z5501,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,(R (R Z6783 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z679,(R Z4478 u100 100),(R Z7748 u28 28),Z679⟩,⟨(R u31 Z1461 31),Z5054,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u46 Z2469 46),(R Z5596 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3547,Z6901,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7077,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z4739 u76 76) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1802,(R Z5316 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2761 117),(R Z5732 u102 102),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4098,Z7309,(R u71 Z318 71)⟩,⟨Z1114,(R (R (R Z4858 u76 76) u102 102) u127 127),Z1114,Z1114⟩,⟨Z2031,(R (R Z5419 u93 93) u100 100),Z2031,Z2031⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6713 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z496,Z4359,(R Z7528 u28 28),Z496⟩,⟨Z1288,(R (R Z4978 u93 93) u127 127),Z1288,Z1288⟩,⟨Z2295,(R (R Z5524 u93 93) u100 100),Z2295,Z2295⟩,⟨Z3380,(R Z6817 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R Z4528 u102 102),(R Z7815 u116 116),(R u7 Z707 7)⟩,⟨(R u31 Z1563 31),(R Z5210 u100 100),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u121 Z2535 121),(R Z5624 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z6930 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7134 u28 28),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R Z4787 u76 76) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z5343,Z1831,Z1831⟩,⟨Z2833,Z5790,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u93 93),(R (R Z7360 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z4897 u76 76) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5441,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z3069 u127 127),(R Z6737 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z545,(R Z4394 u93 93),Z7605,Z545⟩,⟨(R Z1338 u122 122),(R Z4999 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5552 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3430,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u95 95),Z4602,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1646,(R (R Z5234 u93 93) u127 127),Z1646,Z1646⟩,⟨Z2596,(R Z5646 u127 127),Z2596,Z2596⟩,⟨Z3651,(R Z6969 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3995 u76 76) u93 93),Z7197,(R Z164 u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1919 u102 102),(R Z5364 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2884,(R Z5816 u127 127),Z2884,Z2884⟩⟩,⟨⟨(R Z386 u68 68),(R Z4266 u100 100),(R Z7434 u28 28),(R Z386 u68 68)⟩,⟨Z1198,(R Z4936 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z5476,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u31 Z3231 31),(R Z6758 u68 68),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z632,Z4434,(R Z7671 u116 116),Z632⟩,⟨(R Z1389 u95 95),Z5030,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2427,(R Z5572 u93 93),Z2427,Z2427⟩,⟨Z3498,(R (R Z6883 u68 68) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z798,Z4650,Z798,Z798⟩,⟨(R u1 Z1674 1),(R Z5255 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2637,(R Z5678 u100 100),Z2637,Z2637⟩,⟨Z3722,(R Z6998 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z7057,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4703,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5298,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2672,(R (R Z5707 u100 100) u127 127),Z2672,Z2672⟩⟩,⟨⟨(R Z295 u102 102),Z4056,Z7275,(R Z295 u102 102)⟩,⟨Z1088,(R (R Z4842 u76 76) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5401,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z5851 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z446,(R Z4326 u102 102),Z7489,Z446⟩,⟨Z1235,Z4964,Z1235,Z1235⟩,⟨(R u108 Z2225 108),(R Z5508 u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3341,(R Z6790 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z684,(R Z4486 u100 100),(R Z7753 u28 28),Z684⟩,⟨(R u126 Z1542 126),Z5195,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2487 108),(R Z5601 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3564,(R Z6907 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7095,Z35⟩,⟨(R u84 Z902 84),(R Z4749 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u100 100),(R Z5326 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z5737 u102 102) u127 127),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4104,(R Z7333 u28 28),(R u71 Z322 71)⟩,⟨Z1121,(R (R Z4875 u76 76) u127 127),Z1121,Z1121⟩,⟨Z2038,(R Z5424 u93 93),Z2038,Z2038⟩,⟨(R u57 Z3021 57),(R Z6717 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,(R Z4367 u127 127),(R Z7559 u116 116),Z503⟩,⟨(R (R Z1312 u28 28) u58 58),Z4983,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R (R Z5529 u93 93) u100 100),Z2332,Z2332⟩,⟨Z3386,(R Z6823 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4542 u102 102),(R Z7830 u116 116),(R u7 Z716 7)⟩,⟨(R u31 Z1568 31),Z5219,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5629,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R Z3895 u76 76),Z7155,Z88⟩,⟨Z943,(R Z4796 u76 76),Z943,Z943⟩,⟨(R Z1840 u44 44),Z5347,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2848 u53 53),Z5796,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z339 7),Z4224,Z7389,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z4921,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5447 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6742 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R Z4403 u93 93),(R Z7625 u116 116),Z557⟩,⟨Z1355,(R Z5005 u102 102),Z1355,Z1355⟩,⟨Z2401,(R (R Z5558 u93 93) u127 127),Z2401,Z2401⟩,⟨Z3443,(R (R Z6861 u68 68) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z773,(R Z4618 u127 127),Z773,Z773⟩,⟨Z1652,Z5239,Z1652,Z1652⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5655 u100 100) u102 102),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3658,Z6975,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4002 u76 76) u100 100),Z7204,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z4819 u76 76) u93 93),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u46 Z1933 46),(R Z5368 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5821,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4278,Z7443,(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z4940 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5482,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3303 126),(R Z6763 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4443,(R Z7691 u28 28),(R Z649 u93 93)⟩,⟨(R Z1393 u95 95),(R Z5035 u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2438,(R Z5578 u93 93),Z2438,Z2438⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),Z4662,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5261 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z5685 u100 100),Z2652,Z2652⟩,⟨Z3752,Z7017,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7036 u116 116),(R u1 Z5 1)⟩,⟨Z811,(R Z4671 u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5267 u102 102) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z5691 u100 100),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4022 u76 76),Z7245,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R (R Z4825 u76 76) u93 93) u127 127),Z1044,Z1044⟩,⟨(R Z1947 u54 54),Z5383,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2912,(R Z5831 u127 127),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z418 65),Z4295,(R Z7450 u28 28),(R u65 Z418 65)⟩,⟨Z1217,Z4946,Z1217,Z1217⟩,⟨Z2208,Z5488,Z2208,Z2208⟩,⟨Z3317,(R Z6772 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z654,Z4464,Z7726,Z654⟩,⟨Z1427,(R Z5041 u127 127),Z1427,Z1427⟩,⟨(R Z2451 u127 127),(R (R Z5587 u100 100) u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,Z6893,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7066 u116 116),(R u65 Z24 65)⟩,⟨Z873,(R Z4727 u127 127),Z873,Z873⟩,⟨Z1773,(R Z5306 u127 127),Z1773,Z1773⟩,⟨Z2683,(R (R Z5724 u102 102) u127 127),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z305 7),(R Z4068 u93 93),Z7295,(R u7 Z305 7)⟩,⟨Z1103,(R (R (R Z4848 u76 76) u100 100) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5407 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5860,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z473 106),Z4342,(R Z7510 u116 116),(R u106 Z473 106)⟩,⟨(R u57 Z1248 57),(R Z4970 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z5514 u93 93),Z2235,Z2235⟩,⟨Z3357,(R (R Z6804 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z695,(R (R Z4510 u100 100) u127 127),(R (R Z7766 u28 28) u116 116),Z695⟩,⟨(R u31 Z1554 31),Z5202,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u108 Z2499 108),(R (R Z5607 u102 102) u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3572,Z6920,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7111,(R u1 Z40 1)⟩,⟨Z907,(R (R Z4773 u76 76) u102 102),Z907,Z907⟩,⟨Z1819,(R Z5333 u93 93),Z1819,Z1819⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z5744 u102 102),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4119 u127 127),Z7348,(R u71 Z328 71)⟩,⟨Z1127,(R Z4884 u76 76),Z1127,Z1127⟩,⟨Z2048,(R Z5431 u100 100),Z2048,Z2048⟩,⟨(R u57 Z3034 57),(R Z6728 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R (R Z4375 u93 93) u100 100),(R Z7589 u28 28),Z519⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5535 u93 93) u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,(R Z6836 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4548 u102 102),(R Z7852 u116 116),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u31 Z1578 31),(R Z5226 u93 93),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨Z2560,Z5636,Z2560,Z2560⟩,⟨Z3633,Z6952,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3974 u76 76),Z7173,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4801 u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R Z5354 u100 100),Z1893,Z1893⟩,⟨(R u117 Z2854 117),Z5804,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4249 u127 127),(R Z7413 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z4926 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5456 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u108 Z3116 108),(R Z6749 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z609,(R (R Z4419 u93 93) u127 127),Z7637,Z609⟩,⟨Z1370,(R (R Z5011 u102 102) u127 127),Z1370,Z1370⟩,⟨Z2411,(R Z5564 u93 93),Z2411,Z2411⟩,⟨Z3452,(R Z6868 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z780,Z4628,Z780,Z780⟩,⟨(R Z1657 u95 95),Z5245,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2620,(R (R Z5661 u100 100) u102 102),Z2620,Z2620⟩,⟨Z3672,Z6985,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4686,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1713,Z5286,Z1713,Z1713⟩,⟨(R Z2663 u116 116),(R Z5696 u100 100),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,(R Z4028 u76 76),(R Z7252 u28 28),Z267⟩,⟨(R u117 Z1056 117),(R Z4831 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z5390,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2924,Z5838,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z427 65),Z4308,Z7469,(R u65 Z427 65)⟩,⟨Z1223,(R Z4952 u93 93),Z1223,Z1223⟩,⟨(R u108 Z2217 108),(R Z5493 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,(R (R Z6777 u68 68) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4470 u100 100) u102 102),(R Z7745 u28 28),(R u46 Z667 46)⟩,⟨(R u84 Z1435 84),(R Z5046 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2456 46),(R Z5592 u100 100),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3531,Z6898,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7072 u28 28),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R Z4735 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1789,(R Z5313 u93 93),Z1789,Z1789⟩,⟨(R u117 Z2755 117),(R Z5729 u102 102),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4092,Z7300,(R u7 Z314 7)⟩,⟨Z1109,(R (R Z4854 u76 76) u102 102),Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z5415,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z5867 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z485 106),Z4350,(R Z7520 u116 116),(R u106 Z485 106)⟩,⟨(R u121 Z1276 121),(R Z4974 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2274 108),(R (R Z5520 u93 93) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,(R Z6813 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u110 110),(R Z4523 u102 102),Z7800,(R Z703 u110 110)⟩,⟨(R u31 Z1558 31),(R Z5207 u127 127),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u57 Z2515 57),Z5620,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,Z6925,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7129 u28 28),(R u1 Z44 1)⟩,⟨Z917,(R Z4784 u76 76),Z917,Z917⟩,⟨Z1825,(R (R Z5339 u93 93) u127 127),Z1825,Z1825⟩,⟨Z2825,(R (R Z5751 u102 102) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4195,(R Z7356 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z4891 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z5436,Z2064,Z2064⟩,⟨(R u121 Z3058 121),(R Z6733 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4387 u93 93),(R Z7594 u28 28),(R Z541 u76 76)⟩,⟨Z1331,(R Z4994 u100 100),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5540 u93 93) u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3425,(R (R Z6842 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4596,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5230 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5641,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,(R Z3990 u76 76),(R Z7192 u28 28),Z159⟩,⟨(R u84 Z998 84),(R Z4811 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1909 117),(R Z5360 u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2864 117),(R Z5810 u127 127),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4259 u93 93),Z7422,(R u71 Z368 71)⟩,⟨Z1186,Z4931,Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z5461 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R Z4425 u102 102),(R Z7649 u28 28),Z625⟩,⟨Z1381,Z5024,Z1381,Z1381⟩,⟨Z2423,(R Z5569 u93 93),Z2423,Z2423⟩,⟨Z3472,(R Z6875 u68 68),Z3472,Z3472⟩⟩,⟨⟨Z787,(R Z4645 u127 127),Z787,Z787⟩,⟨(R u1 Z1666 1),(R Z5251 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2633,(R Z5674 u100 100),Z2633,Z2633⟩,⟨Z3696,(R Z6994 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R Z7051 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4692 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u42 42),Z5295,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R (R Z5701 u100 100) u127 127),Z2668,Z2668⟩⟩,⟨⟨Z287,(R (R Z4046 u76 76) u127 127),Z7265,Z287⟩,⟨Z1077,(R (R Z4837 u76 76) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5397,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2928,Z5845,Z2928,Z2928⟩⟩,⟨⟨Z436,Z4319,Z7482,Z436⟩,⟨(R u84 Z1227 84),Z4958,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2222 108),(R Z5502 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,(R Z6785 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z4479 u100 100),(R Z7749 u28 28),Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5055 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5597 u100 100) u127 127),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3548,Z6903,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R Z7080 u116 116),(R u65 Z32 65)⟩,⟨Z895,(R Z4742 u76 76),Z895,Z895⟩,⟨Z1803,Z5319,Z1803,Z1803⟩,⟨(R u117 Z2764 117),(R Z5733 u102 102),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4100,Z7320,(R u71 Z319 71)⟩,⟨Z1116,(R Z4868 u76 76),Z1116,Z1116⟩,⟨Z2033,(R (R Z5420 u93 93) u102 102),Z2033,Z2033⟩,⟨Z3018,(R Z6714 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z497,Z4362,(R (R Z7529 u28 28) u116 116),Z497⟩,⟨Z1296,(R Z4979 u100 100),Z1296,Z1296⟩,⟨(R u46 Z2302 46),(R (R Z5525 u93 93) u100 100),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3382,(R Z6818 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4531 u102 102),Z7824,(R u7 Z710 7)⟩,⟨(R u31 Z1564 31),(R Z5211 u102 102),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5625,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3610,Z6931,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R (R Z7135 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z4788 u76 76) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,Z5344,Z1834,Z1834⟩,⟨Z2834,Z5791,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z336 7),(R Z4200 u93 93),Z7370,(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4901 u76 76),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5442 u127 127),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3071,(R (R Z6738 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z547,(R Z4396 u93 93),Z7613,Z547⟩,⟨(R Z1339 u122 122),(R Z5000 u100 100),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5553 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3433,(R Z6856 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z758,Z4610,Z758,Z758⟩,⟨Z1649,(R Z5235 u100 100),Z1649,Z1649⟩,⟨Z2605,Z5650,Z2605,Z2605⟩,⟨Z3653,Z6970,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3996 u76 76) u93 93),Z7199,(R Z165 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z4815 u76 76) u93 93) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,(R Z5365 u102 102),Z1925,Z1925⟩,⟨Z2885,Z5817,Z2885,Z2885⟩⟩,⟨⟨Z387,(R Z4268 u100 100),Z7437,Z387⟩,⟨Z1202,Z4937,Z1202,Z1202⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5478,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6759 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z638,Z4435,Z7673,Z638⟩,⟨(R Z1390 u95 95),Z5031,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2428,(R Z5574 u93 93),Z2428,Z2428⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨Z799,Z4651,Z799,Z799⟩,⟨(R u1 Z1675 1),(R (R Z5257 u100 100) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2638,(R (R Z5679 u100 100) u127 127),Z2638,Z2638⟩,⟨Z3742,(R (R Z6999 u28 28) u116 116),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7060,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5300,Z1765,Z1765⟩,⟨Z2674,(R Z5718 u102 102),Z2674,Z2674⟩⟩,⟨⟨(R Z296 u102 102),Z4060,(R Z7276 u116 116),(R Z296 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4843 u76 76) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5402 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z5852 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,(R Z4327 u102 102),(R Z7491 u28 28),Z452⟩,⟨(R u57 Z1239 57),(R Z4965 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,(R (R Z5509 u93 93) u100 100),Z2226,Z2226⟩,⟨Z3351,(R (R Z6791 u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z4492 u100 100),(R Z7754 u28 28),Z686⟩,⟨(R u126 Z1544 126),(R Z5196 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2488,(R Z5602 u102 102),Z2488,Z2488⟩,⟨Z3566,(R Z6915 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7097 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R (R Z4750 u76 76) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),(R Z5327 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z5738 u102 102),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4110,Z7335,(R u71 Z324 71)⟩,⟨Z1123,(R Z4876 u76 76),Z1123,Z1123⟩,⟨Z2041,(R Z5425 u93 93),Z2041,Z2041⟩,⟨(R u57 Z3022 57),(R Z6719 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,(R Z4368 u127 127),Z7567,Z509⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4984,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R (R Z5530 u93 93) u100 100),Z2334,Z2334⟩,⟨Z3388,(R Z6824 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4543 u102 102),Z7831,(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1569 31),(R Z5221 u127 127),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u121 Z2547 121),Z5630,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z6939,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R Z7156 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z4797 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1842 u44 44),Z5349,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2849 u53 53),Z5797,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4228,(R Z7390 u116 116),(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4922,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2083,(R Z5448 u100 100),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6743 u68 68),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4411 u93 93),Z7626,(R (R Z569 u28 28) u44 44)⟩,⟨(R u31 Z1358 31),(R Z5006 u102 102),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2402,(R Z5559 u93 93),Z2402,Z2402⟩,⟨Z3445,(R Z6863 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z4619 u127 127),Z774,Z774⟩,⟨(R Z1653 u95 95),Z5240,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R Z2611 u122 122),(R (R Z5656 u100 100) u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3661,Z6976,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4003 u76 76) u100 100),(R Z7213 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z4820 u76 76) u93 93),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u46 Z1935 46),(R Z5370 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5822 u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4284,(R Z7445 u28 28),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R Z4941 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5483,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3304 126),(R Z6764 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4449,(R (R Z7695 u28 28) u116 116),(R Z650 u93 93)⟩,⟨Z1421,Z5036,Z1421,Z1421⟩,⟨Z2440,(R Z5579 u93 93),Z2440,Z2440⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨(R Z806 u76 76),Z4666,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5262 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R (R Z5686 u100 100) u127 127),Z2655,Z2655⟩,⟨Z3753,(R Z7020 u116 116),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7037,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4672 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5280,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R (R Z5692 u100 100) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4024 u76 76),(R Z7249 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z4826 u76 76) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z5385,Z1977,Z1977⟩,⟨Z2913,Z5835,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z421 65),Z4304,(R (R Z7451 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z4947,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2209,Z5489,Z2209,Z2209⟩,⟨Z3318,(R Z6773 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4465 u127 127),(R Z7741 u28 28),Z657⟩,⟨(R u84 Z1429 84),Z5042,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2452 u127 127),(R Z5589 u100 100),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,Z7068,(R u65 Z25 65)⟩,⟨Z881,(R Z4731 u127 127),Z881,Z881⟩,⟨Z1779,Z5310,Z1779,Z1779⟩,⟨(R Z2691 u20 20),(R Z5725 u102 102),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4071,Z7296,(R u7 Z306 7)⟩,⟨Z1105,(R (R Z4851 u76 76) u102 102),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5409,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z5861 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4343,Z7511,(R u106 Z476 106)⟩,⟨(R u121 Z1265 121),(R Z4971 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R Z5515 u93 93),Z2241,Z2241⟩,⟨Z3359,(R (R Z6808 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4512 u100 100) u127 127),(R Z7767 u28 28),(R Z700 u110 110)⟩,⟨(R u31 Z1555 31),Z5203,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2504 u110 110),Z5617,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3574,Z6921,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7112,(R u1 Z41 1)⟩,⟨Z908,(R Z4777 u76 76),Z908,Z908⟩,⟨Z1821,(R Z5335 u93 93),Z1821,Z1821⟩,⟨(R u126 Z2809 126),(R Z5745 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4120 u127 127),Z7350,(R u71 Z329 71)⟩,⟨Z1128,(R Z4886 u76 76),Z1128,Z1128⟩,⟨Z2052,(R Z5432 u102 102),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R Z6729 u68 68) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R (R Z4376 u93 93) u100 100),(R Z7590 u28 28),Z535⟩,⟨Z1325,(R Z4990 u127 127),Z1325,Z1325⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5536 u93 93) u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3417,(R (R Z6837 u68 68) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4549 u102 102) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u31 Z1579 31),(R Z5227 u93 93),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2570,(R Z5637 u127 127),Z2570,Z2570⟩,⟨Z3641,Z6953,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3982 u76 76),Z7176,(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4806 u76 76),Z958,Z958⟩,⟨(R Z1894 u53 53),(R Z5356 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2855 117),Z5805,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4251 u127 127),Z7416,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z4928,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5457 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6750 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z620,(R (R Z4420 u93 93) u127 127),(R Z7641 u116 116),Z620⟩,⟨Z1375,Z5021,Z1375,Z1375⟩,⟨Z2412,(R (R Z5565 u93 93) u127 127),Z2412,Z2412⟩,⟨Z3469,(R Z6869 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z782,Z4639,Z782,Z782⟩,⟨Z1658,(R Z5246 u127 127),Z1658,Z1658⟩,⟨Z2623,(R (R (R Z5662 u100 100) u102 102) u127 127),Z2623,Z2623⟩,⟨Z3689,Z6987,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7046,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4687,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z5291 u127 127),Z1715,Z1715⟩,⟨(R Z2664 u116 116),(R (R Z5697 u100 100) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,(R Z4030 u76 76),(R Z7254 u28 28),Z268⟩,⟨(R u117 Z1062 117),(R Z4832 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z5391,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u116 116),Z5840,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4311 u127 127),Z7471,(R u65 Z428 65)⟩,⟨Z1224,Z4953,Z1224,Z1224⟩,⟨(R u108 Z2219 108),Z5496,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,(R Z6780 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4472 u100 100) u102 102),(R (R Z7746 u28 28) u116 116),(R u46 Z670 46)⟩,⟨(R u84 Z1438 84),Z5049,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2458 46),(R Z5593 u100 100),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3545,(R Z6899 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,Z7074,(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z4736 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1790,Z5314,Z1790,Z1790⟩,⟨(R u117 Z2757 117),(R Z5730 u102 102),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4093,Z7302,(R u7 Z315 7)⟩,⟨Z1112,(R (R Z4856 u76 76) u102 102),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5416 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z5868 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4351,(R Z7524 u28 28),(R u106 Z486 106)⟩,⟨(R u121 Z1277 121),(R Z4976 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3376,(R Z6815 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u110 110),(R Z4524 u102 102),(R Z7801 u116 116),(R Z704 u110 110)⟩,⟨(R u31 Z1560 31),(R Z5208 u93 93),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u57 Z2516 57),Z5622,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3606,Z6927,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨Z928,(R (R Z4785 u76 76) u93 93),Z928,Z928⟩,⟨Z1828,(R Z5340 u100 100),Z1828,Z1828⟩,⟨Z2830,(R (R Z5752 u102 102) u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4196,(R Z7357 u28 28),(R u71 Z333 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z4893 u76 76) u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2076,Z5437,Z2076,Z2076⟩,⟨(R u121 Z3059 121),(R Z6735 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4391 u93 93),(R (R Z7595 u28 28) u116 116),(R Z543 u76 76)⟩,⟨(R Z1336 u122 122),(R Z4995 u100 100),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3427,(R (R Z6843 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4598,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5232 u93 93),Z1643,Z1643⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5642 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3992 u76 76),Z7194,(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z4812 u76 76) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1911 117),(R Z5361 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2876 u127 127),Z5814,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4260 u93 93),Z7429,(R u71 Z369 71)⟩,⟨Z1191,Z4932,Z1191,Z1191⟩,⟨(R u121 Z2125 121),(R Z5462 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6756 u68 68),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z626,(R Z4427 u102 102),(R (R Z7650 u28 28) u116 116),Z626⟩,⟨Z1387,Z5027,Z1387,Z1387⟩,⟨Z2425,(R Z5570 u93 93),Z2425,Z2425⟩,⟨Z3475,(R (R Z6876 u68 68) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z788,(R Z4647 u127 127),Z788,Z788⟩,⟨(R u1 Z1668 1),(R Z5252 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2634,(R Z5675 u100 100),Z2634,Z2634⟩,⟨Z3716,(R Z6995 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,Z7054,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),Z5296,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2669,(R Z5705 u100 100),Z2669,Z2669⟩⟩,⟨⟨Z290,(R (R Z4047 u76 76) u127 127),(R Z7270 u116 116),Z290⟩,⟨Z1079,(R (R (R Z4838 u76 76) u100 100) u102 102),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u116 116),(R Z5846 u127 127),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z440,Z4320,(R Z7486 u116 116),Z440⟩,⟨Z1228,Z4959,Z1228,Z1228⟩,⟨(R u108 Z2223 108),Z5506,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,(R Z6786 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z681,(R Z4480 u100 100),(R Z7751 u28 28),Z681⟩,⟨(R u126 Z1539 126),(R Z5056 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2485 108),(R Z5599 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7083,(R u65 Z33 65)⟩,⟨Z899,(R Z4743 u76 76),Z899,Z899⟩,⟨Z1805,Z5320,Z1805,Z1805⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z5735 u102 102),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4102,(R Z7322 u28 28),(R u71 Z320 71)⟩,⟨Z1118,(R Z4869 u76 76),Z1118,Z1118⟩,⟨Z2035,(R Z5422 u93 93),Z2035,Z2035⟩,⟨(R u57 Z3019 57),(R Z6715 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4363,Z7547,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4980 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R (R Z5526 u93 93) u100 100),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3384,(R Z6821 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4532 u102 102),(R Z7825 u116 116),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1565 31),Z5214,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u121 Z2541 121),Z5626,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z6934,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z7152,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z4792 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1837,Z5345,Z1837,Z1837⟩,⟨Z2842,Z5793,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z337 7),(R Z4211 u102 102),Z7378,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z4902 u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u102 102),(R (R Z5443 u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6740 u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4399 u93 93),Z7615,Z548⟩,⟨(R Z1340 u122 122),(R (R Z5001 u100 100) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5554 u93 93),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3437,(R Z6858 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z770,Z4611,Z770,Z770⟩,⟨Z1650,(R Z5236 u102 102),Z1650,Z1650⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5652 u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3654,Z6971,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3998 u76 76),(R Z7200 u116 116),(R Z166 u20 20)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z4817 u76 76) u93 93),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1928,(R Z5366 u102 102),Z1928,Z1928⟩,⟨Z2888,Z5818,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u102 102),Z7439,(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z4938 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5480 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u126 Z3301 126),(R Z6761 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4440,Z7679,(R Z646 u93 93)⟩,⟨Z1391,Z5033,Z1391,Z1391⟩,⟨Z2429,(R Z5575 u93 93),Z2429,Z2429⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨Z800,Z4654,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z5259 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z5680 u100 100),Z2639,Z2639⟩,⟨Z3743,(R Z7014 u116 116),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7061,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z4707 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z5301,Z1767,Z1767⟩,⟨Z2677,(R Z5719 u102 102),Z2677,Z2677⟩⟩,⟨⟨(R Z297 u102 102),Z4062,(R Z7285 u116 116),(R Z297 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4844 u76 76) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z5403,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z5854,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z454,(R Z4328 u102 102),Z7501,Z454⟩,⟨(R u57 Z1242 57),(R Z4966 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R (R Z5510 u93 93) u102 102),Z2230,Z2230⟩,⟨Z3352,(R Z6794 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4502 u100 100),(R Z7760 u28 28),Z689⟩,⟨(R u126 Z1545 126),(R Z5197 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2489,(R Z5603 u102 102),Z2489,Z2489⟩,⟨Z3568,Z6917,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7100,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z4768 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u100 100),(R (R Z5328 u93 93) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5740 u102 102),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4114,Z7338,(R u71 Z325 71)⟩,⟨Z1124,(R Z4881 u76 76),Z1124,Z1124⟩,⟨Z2042,(R Z5426 u93 93),Z2042,Z2042⟩,⟨(R u57 Z3029 57),(R Z6720 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,(R Z4371 u93 93),(R Z7568 u28 28),Z514⟩,⟨Z1315,Z4985,Z1315,Z1315⟩,⟨Z2336,(R (R (R Z5531 u93 93) u100 100) u127 127),Z2336,Z2336⟩,⟨Z3390,(R Z6826 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4544 u102 102),(R Z7835 u116 116),(R u7 Z720 7)⟩,⟨(R u31 Z1571 31),(R Z5222 u93 93),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 Z2548 121),(R Z5631 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z6941,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R Z7161 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4798 u76 76) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1844 u44 44),Z5350,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2850,Z5799,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z341 7),Z4246,Z7391,(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z4923 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5451 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3103 108),(R Z6745 u68 68),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4412 u93 93),(R Z7630 u116 116),(R (R Z570 u28 28) u44 44)⟩,⟨Z1361,(R Z5007 u102 102),Z1361,Z1361⟩,⟨Z2404,(R Z5560 u93 93),Z2404,Z2404⟩,⟨Z3446,(R Z6864 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z775,(R Z4620 u127 127),Z775,Z775⟩,⟨(R Z1654 u95 95),Z5241,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5657 u100 100) u102 102),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3663,Z6979,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4006 u76 76) u102 102),(R Z7217 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z4821 u76 76) u93 93),Z1023,Z1023⟩,⟨Z1937,(R Z5371 u102 102),Z1937,Z1937⟩,⟨(R (R Z2904 u54 54) u64 64),Z5825,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4287,(R Z7446 u28 28),(R u1 Z402 1)⟩,⟨Z1212,Z4943,Z1212,Z1212⟩,⟨Z2189,Z5485,Z2189,Z2189⟩,⟨(R u126 Z3305 126),(R Z6766 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4451,Z7713,(R Z651 u93 93)⟩,⟨(R u84 Z1422 84),Z5037,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2448 u127 127),(R (R Z5580 u93 93) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R Z807 u76 76),Z4667,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5263 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z5687 u100 100),Z2656,Z2656⟩,⟨Z3754,Z7021,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7041,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4674,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5284 u127 127),Z1706,Z1706⟩,⟨(R Z2661 u116 116),(R Z5693 u100 100),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4026 u76 76),(R Z7250 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4827 u76 76) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z5388,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,(R Z5836 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4306,Z7461,(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z4949,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u44 44),Z5491,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R Z6774 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4467 u127 127),(R Z7742 u28 28),Z663⟩,⟨(R u84 Z1431 84),Z5044,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2453 u127 127),(R Z5590 u100 100),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,Z7070,(R u65 Z26 65)⟩,⟨Z882,(R Z4732 u127 127),Z882,Z882⟩,⟨Z1787,(R Z5311 u127 127),Z1787,Z1787⟩,⟨(R u117 Z2746 117),(R Z5726 u102 102),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4074 u100 100),(R Z7297 u28 28),(R u7 Z309 7)⟩,⟨Z1107,(R (R Z4852 u76 76) u102 102),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z5410,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z5862 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4344,Z7515,Z483⟩,⟨(R u121 Z1270 121),(R Z4972 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5516 u93 93),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3372,(R Z6810 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u110 110),(R Z4518 u102 102),(R (R Z7768 u28 28) u116 116),(R Z701 u110 110)⟩,⟨(R u31 Z1556 31),Z5205,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2507,Z5618,Z2507,Z2507⟩,⟨Z3589,(R Z6922 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7113,(R u1 Z42 1)⟩,⟨Z910,(R Z4781 u76 76),Z910,Z910⟩,⟨Z1822,(R Z5337 u93 93),Z1822,Z1822⟩,⟨(R u126 Z2813 126),(R (R Z5746 u102 102) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4191,(R Z7354 u28 28),(R u71 Z330 71)⟩,⟨Z1129,(R Z4887 u76 76),Z1129,Z1129⟩,⟨Z2053,Z5434,Z2053,Z2053⟩,⟨(R u121 Z3047 121),(R Z6731 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z538,(R (R Z4379 u93 93) u102 102),(R Z7591 u28 28),Z538⟩,⟨Z1326,(R (R Z4991 u100 100) u102 102),Z1326,Z1326⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5537 u93 93) u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3422,(R (R Z6840 u28 28) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4551 u102 102) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5228 u93 93),Z1606,Z1606⟩,⟨Z2576,Z5638,Z2576,Z2576⟩,⟨Z3642,(R Z6957 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3984 u76 76),(R Z7178 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z4807 u76 76),Z969,Z969⟩,⟨(R Z1897 u53 53),(R Z5357 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2858,(R Z5806 u127 127),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4255,Z7418,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z4929,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5458 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3201 126),(R Z6751 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,(R Z4422 u100 100),Z7642,Z621⟩,⟨Z1376,Z5022,Z1376,Z1376⟩,⟨Z2413,(R Z5566 u93 93),Z2413,Z2413⟩,⟨Z3470,(R Z6871 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z783,Z4640,Z783,Z783⟩,⟨Z1659,(R (R Z5247 u100 100) u102 102),Z1659,Z1659⟩,⟨Z2629,(R Z5672 u100 100),Z2629,Z2629⟩,⟨Z3690,(R Z6990 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7048,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5292,Z1724,Z1724⟩,⟨Z2665,(R Z5699 u100 100),Z2665,Z2665⟩⟩,⟨⟨Z269,(R Z4038 u76 76),(R (R Z7255 u28 28) u116 116),Z269⟩,⟨(R Z1070 u93 93),(R Z4833 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5394,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u116 116),Z5841,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4315 u93 93),(R Z7472 u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z4954 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2220 108),(R Z5498 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,(R Z6782 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z673 u30 30),(R Z4477 u100 100),(R Z7747 u28 28),(R Z673 u30 30)⟩,⟨(R Z1443 u76 76),(R Z5050 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2463,(R Z5595 u100 100),Z2463,Z2463⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7075,(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R (R Z4737 u76 76) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,(R Z5315 u100 100),Z1791,Z1791⟩,⟨(R u117 Z2758 117),(R (R Z5731 u102 102) u127 127),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4095,Z7308,(R u7 Z317 7)⟩,⟨Z1113,(R (R Z4857 u76 76) u102 102),Z1113,Z1113⟩,⟨Z2030,(R Z5417 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z5872 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4358,(R Z7526 u28 28),(R Z487 u76 76)⟩,⟨(R Z1282 u93 93),(R Z4977 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5523 u93 93) u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3378,(R (R Z6816 u68 68) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4527 u102 102),(R Z7810 u116 116),Z705⟩,⟨(R u31 Z1562 31),Z5209,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u57 Z2521 57),Z5623,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,Z6929,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7132 u28 28),(R u65 Z67 65)⟩,⟨Z932,(R Z4786 u76 76),Z932,Z932⟩,⟨Z1830,(R Z5341 u102 102),Z1830,Z1830⟩,⟨Z2832,Z5789,Z2832,Z2832⟩⟩,⟨⟨Z334,(R Z4197 u93 93),(R Z7359 u28 28),Z334⟩,⟨(R u7 Z1139 7),(R Z4896 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5438,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z3060 121),(R Z6736 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4392 u93 93),(R Z7596 u28 28),(R Z544 u76 76)⟩,⟨(R Z1337 u122 122),(R Z4996 u100 100),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5551 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3428,(R (R Z6845 u28 28) u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4600,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1644,(R Z5233 u93 93),Z1644,Z1644⟩,⟨(R (R Z2586 u54 54) u58 58),Z5645,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3649,Z6965,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3994 u76 76) u93 93),Z7195,Z163⟩,⟨(R u84 Z1007 84),(R (R Z4813 u76 76) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),(R (R Z5362 u100 100) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,(R Z5815 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4263,Z7431,(R u71 Z370 71)⟩,⟨Z1197,Z4934,Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R (R Z5463 u102 102) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u31 Z3230 31),(R Z6757 u68 68),(R u31 Z3230 31),(R u31 Z3230 31)⟩⟩,⟨⟨Z629,(R Z4428 u102 102),Z7668,Z629⟩,⟨(R Z1388 u95 95),Z5029,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2426,(R (R Z5571 u93 93) u127 127),Z2426,Z2426⟩,⟨Z3489,(R (R Z6881 u68 68) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z794,(R Z4648 u127 127),Z794,Z794⟩,⟨(R u1 Z1672 1),(R Z5253 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z5677 u100 100),Z2635,Z2635⟩,⟨Z3718,(R Z6996 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7056,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1758 106),(R Z5297 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2671,(R (R Z5706 u100 100) u127 127),Z2671,Z2671⟩⟩,⟨⟨Z294,(R (R Z4048 u76 76) u127 127),Z7273,Z294⟩,⟨Z1082,(R (R Z4841 u76 76) u100 100),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5400,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u116 116),Z5850,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z443,(R Z4322 u100 100),(R Z7488 u116 116),Z443⟩,⟨Z1232,Z4960,Z1232,Z1232⟩,⟨(R u108 Z2224 108),(R Z5507 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R Z6788 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z683,(R Z4484 u100 100),(R (R Z7752 u28 28) u116 116),Z683⟩,⟨(R u126 Z1541 126),(R Z5194 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2486 108),(R Z5600 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3563,Z6906,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7084,(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z4745 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,Z5324,Z1808,Z1808⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z5736 u102 102),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4103,Z7332,(R u71 Z321 71)⟩,⟨Z1119,(R Z4871 u76 76),Z1119,Z1119⟩,⟨Z2036,(R Z5423 u93 93),Z2036,Z2036⟩,⟨(R u57 Z3020 57),(R Z6716 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,Z4364,(R Z7550 u116 116),Z500⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4982,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R (R Z5527 u93 93) u100 100),Z2310,Z2310⟩,⟨Z3385,(R Z6822 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4535 u102 102),Z7826,(R u7 Z714 7)⟩,⟨(R u31 Z1566 31),Z5215,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u121 Z2542 121),Z5627,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3612,(R Z6936 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7153,(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4793 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1839 u44 44),Z5346,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2843,(R Z5795 u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),Z4218,Z7383,(R u7 Z338 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z4903 u76 76) u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2081 u100 100),(R Z5445 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6741 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4400 u93 93),(R Z7616 u116 116),Z551⟩,⟨Z1341,(R Z5004 u102 102),Z1341,Z1341⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5557 u93 93),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3441,(R Z6860 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z771,Z4614,Z771,Z771⟩,⟨Z1651,Z5238,Z1651,Z1651⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5654 u100 100) u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3656,(R Z6972 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4001 u76 76) u100 100),Z7203,Z194⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z4818 u76 76) u93 93),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1931,(R Z5367 u102 102),Z1931,Z1931⟩,⟨Z2897,Z5820,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u102 102),(R Z7442 u116 116),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z4939,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u106 Z2171 106),Z5481,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3302 126),(R (R Z6762 u68 68) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,Z4442,(R Z7690 u28 28),Z647⟩,⟨(R Z1392 u95 95),Z5034,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2431,(R (R Z5576 u93 93) u127 127),Z2431,Z2431⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨Z804,Z4655,Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5260 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,(R Z5684 u100 100),Z2651,Z2651⟩,⟨Z3750,Z7016,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7063,(R u65 Z22 65)⟩,⟨Z859,Z4722,Z859,Z859⟩,⟨Z1770,(R Z5302 u127 127),Z1770,Z1770⟩,⟨Z2678,(R Z5720 u102 102),Z2678,Z2678⟩⟩,⟨⟨(R Z298 u102 102),Z4064,(R Z7290 u116 116),(R Z298 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4846 u76 76) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5405,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z5855,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4334,Z7505,(R Z462 u42 42)⟩,⟨(R u57 Z1244 57),(R (R Z4967 u93 93) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2233,(R Z5512 u93 93),Z2233,Z2233⟩,⟨Z3353,(R Z6795 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z690,(R Z4506 u100 100),(R (R Z7761 u28 28) u116 116),Z690⟩,⟨(R u126 Z1546 126),Z5200,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2497 108),(R Z5605 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,Z6918,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7104,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R Z4770 u76 76) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u100 100),(R (R Z5329 u93 93) u102 102),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z5741 u102 102),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4115,Z7340,(R u71 Z326 71)⟩,⟨Z1125,(R (R Z4882 u76 76) u127 127),Z1125,Z1125⟩,⟨Z2044,(R Z5428 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3030 57),(R Z6723 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,(R Z4372 u93 93),(R Z7576 u116 116),Z515⟩,⟨Z1316,Z4986,Z1316,Z1316⟩,⟨Z2339,(R (R Z5533 u93 93) u102 102),Z2339,Z2339⟩,⟨Z3412,(R (R Z6827 u68 68) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4546 u102 102),(R Z7846 u116 116),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u31 Z1572 31),(R (R Z5223 u93 93) u100 100),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5632,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,Z6945,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R Z7165 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4799 u76 76) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5351 u127 127),Z1871,Z1871⟩,⟨(R Z2851 u53 53),(R Z5801 u127 127),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),Z4247,Z7396,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z4924,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5452 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3104,(R (R Z6746 u68 68) u116 116),Z3104,Z3104⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4415 u93 93),Z7631,(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z5009 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R Z5561 u93 93),Z2407,Z2407⟩,⟨Z3447,(R Z6866 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z777,Z4623,Z777,Z777⟩,⟨(R Z1655 u95 95),Z5242,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2613,(R (R Z5658 u100 100) u102 102),Z2613,Z2613⟩,⟨Z3665,(R Z6980 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4014 u76 76),Z7227,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1024,(R (R Z4823 u76 76) u93 93),Z1024,Z1024⟩,⟨(R u46 Z1939 46),(R (R Z5372 u102 102) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2907,Z5826,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z404 1),Z4288,(R Z7447 u28 28),(R u1 Z404 1)⟩,⟨(R u84 Z1213 84),Z4944,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2200,Z5486,Z2200,Z2200⟩,⟨(R u126 Z3306 126),(R Z6767 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4459,(R Z7716 u116 116),Z652⟩,⟨Z1424,Z5039,Z1424,Z1424⟩,⟨Z2449,(R Z5584 u93 93),Z2449,Z2449⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),Z4668,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5265 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z5688 u100 100),Z2657,Z2657⟩,⟨Z3756,(R Z7025 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38900 ok38900)
