import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 8781442893991406600212) (lf 57349)) (node (lf 12148056227) (lf 8486529178191163850776) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 8043744292016778559552) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 2056224) (lf 1876169) (lf 1876169))) (node (node (lf 13490135177) (lf 864774695634010123) (lf 91269800181786) (lf 13490135177)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 1035951066443415636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057660081) (lf 138000521019440) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 936839987327451174) (lf 1543675923)) (node (lf 3959873587) (lf 136351522422836) (lf 3959873587) (lf 3959873587)) (node (lf 48934106505241) (lf 9150666047623862812768) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579283) (lf 810731501447970840) (lf 936856480001867844) (lf 10671579283)) (node (lf 175926223028272) (lf 1026926274868150330) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 1103489670241091596) (lf 6510338129) (lf 6510338129)) (node (lf 3260709) (lf 693631310576697356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335429) (lf 3342687) (lf 999880487445512212) (lf 1335429)) (node (lf 56628540137507) (lf 810742496564248620) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 8486529200181396406336) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234498218) (lf 16845668388) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187981) (lf 94561892663307) (lf 13959299104) (lf 1187981)) (node (lf 7449485359) (lf 8412535051706494795828) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 15704342612) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 16846028880) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 688135) (lf 107763951239216) (lf 46732801122309)) (node (lf 1098981675319574692) (lf 8855301946572114755638) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441666201) (lf 136355146301546) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 9127067656) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 100065759117336) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 126450682986554) (lf 5570617411) (lf 5570617411)) (node (lf 140752589619408) (lf 1130507970007253012) (lf 140752589619408) (lf 140752589619408)) (node (lf 3440941) (lf 9395814412) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 114354578259990) (lf 1409392645)) (node (lf 1450151) (lf 864785690750566444) (lf 1450151) (lf 1450151)) (node (lf 15906414733) (lf 8043744296414825070664) (lf 15906414733) (lf 15906414733)) (node (lf 62129856929839) (lf 16443031590) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302673) (lf 100061195714571) (lf 1071971067906097184) (lf 1302673)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (node (lf 5704933445) (lf 8634112172065223917654) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 138001863196740) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 118760007204926) (lf 84023517438318590189256710)) (node (lf 1107989974220161190) (lf 12214501430) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6107521051) (lf 1103478674856214536) (lf 6107521051) (lf 6107521051)) (node (lf 3326221) (lf 104462731952136) (lf 3326221) (lf 3326221))) (node (node (lf 10625612834976808763408) (lf 8855301930079440338968) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495683) (lf 14630469690) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 2056214) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 936830091722407956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 999903577189629974) (lf 7231862348606289805445)) (node (lf 129204227498147) (lf 963864884029325356) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 128656283091016) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 1130507971483648042) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473613) (lf 119856096297018) (lf 8191291207615796346916) (lf 3288473613)) (node (lf 132504104607919) (lf 12080283700) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 8855473103149164445786) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130777) (lf 1130517869235929162) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330573015638421454856) (lf 16643981323) (lf 118761215164496) (lf 10330573015638421454856)) (node (lf 35738356211759) (lf 8855446061760190873654) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 1130525561388253192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 7969876220142187741192) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 1116976278525345816) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 16107044922) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 16845586458) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195205) (lf 738671707447132180) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3293521) (lf 111060607123476) (lf 548869)) (node (lf 12148121765) (lf 8634112137980363456536) (lf 12148121765) (lf 12148121765)) (node (lf 119311039013001) (lf 8634040102376557953088) (lf 119311039013001) (lf 119311039013001)) (node (lf 2040009) (lf 16844898336) (lf 2040009) (lf 2040009))) (node (node (lf 352267) (lf 981868290710913048) (lf 8191210137324945391642) (lf 352267)) (node (lf 103915460059277) (lf 9150593961442522431532) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948559) (lf 15033172052) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 1103503966308384816) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5570224147) (lf 13422362635) (lf 104465013653546) (lf 5570224147)) (node (lf 12282405043) (lf 1008906378532044854) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 8855473108646722584676) (lf 53332287332377) (lf 53332287332377)) (node (lf 1157561459784024256) (lf 855758700152012808) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10403094669) (lf 8855247886883911794712) (lf 8191291225207982391364) (lf 10403094669)) (node (lf 141300197744817) (lf 12885426234) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510288977) (lf 1130514566540247052) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 855760899175350284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3424613) (lf 8191327227616722354196) (lf 1597575)) (node (lf 10847144912192639614982) (lf 8855247897879028072492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772377291) (lf 126456722931776) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 1130511269615927332) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 981879286095626284) (lf 104458302767136) (lf 11610988677)) (node (lf 4228243495) (lf 98961684119604) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8265123247394833252438) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 16443621486) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 1008923970718318603) (lf 118759067680816) (lf 99516071190675)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 1130484879457419272) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 90169080578056) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 1035911484024504344) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 688186) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 1103496267847827476) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 122055186694156) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 855777391849848854) (lf 4630683653)) (node (lf 1351817) (lf 981879282807029804) (lf 1351817) (lf 1351817)) (node (lf 129755929673868) (lf 8634040106774604464200) (lf 129755929673868) (lf 129755929673868)) (node (lf 61030076833839) (lf 134701315047462) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433739) (lf 1026920777309929483) (lf 792723699068698660) (lf 1433739)) (node (lf 62126769446959) (lf 8265042163909842763828) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 128657222615126) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1130522266879852612) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 1035951068658057312) (lf 111063828348996) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 8486466144289054965814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 114358336749576) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 1080987063388209210) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542244) (lf 16844898326) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473723) (lf 84672327663636) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3187075) (lf 972885277557686294) (lf 319495)) (node (lf 1053937981860438154) (lf 1053936877918912556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972619) (lf 1008923970718318676) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 1103496269324222506) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 1105978) (lf 104464745218086) (lf 5435957257)) (node (lf 106114751766673) (lf 117659824472116) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621101266) (lf 128657491050586) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056411) (lf 1130534361910591562) (lf 2056411) (lf 2056411))) (node (node (lf 118757524668552) (lf 774702702684110872) (lf 130856380121176) (lf 118757524668552)) (node (lf 11732417495893935505438) (lf 8634103147273783115830) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195679) (lf 1130488178260787212) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 6124985642184786214924) (lf 3244315) (lf 3244315))) (node (node (lf 29140078338083) (lf 8412679151501408124952) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852103) (lf 8265042170506912530496) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 137999044624410) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211591) (lf 6494001592850987663380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 882786895523250196) (lf 548875)) (node (lf 15369412773) (lf 8855491081263790243864) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 8855419045659984740416) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 138003205521440) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1400971) (lf 1026904287253135384) (lf 855775192826560544) (lf 1400971)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399313) (lf 1117018059967332436) (lf 14027399313) (lf 14027399313)) (node (lf 811059) (lf 16443228222) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 125353386082388) (lf 130853293113386) (lf 12013756563)) (node (lf 12282388627) (lf 1080963973643714614) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 128658162139236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 693629111553441800) (lf 3219847) (lf 3219847))) (node (node (lf 10335977612) (lf 819738700702728216) (lf 8191291228506517274698) (lf 10335977612)) (node (lf 1153027620231151792) (lf 1008916274136809530) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025179345) (lf 1130534357749841932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 1071933684510359564) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3359079) (lf 855768595756695574) (lf 1335443)) (node (lf 12282290339) (lf 819749695819005996) (lf 12282290339) (lf 12282290339)) (node (lf 14027415749) (lf 963880277192114248) (lf 14027415749) (lf 14027415749)) (node (lf 1974509) (lf 1130514568150859812) (lf 1974509) (lf 1974509))) (node (node (lf 647185) (lf 11543085067) (lf 107756837699616) (lf 647185)) (node (lf 11879702695) (lf 1080962874132086836) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 8412724221582542372950) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 138001460543550) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 1080981567373705302) (lf 909823886718713904) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 963870381587464246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117012018962432152) (lf 1130488177992351752) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260681) (lf 7010510420318724866056) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 7379562404179991855128) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1053959967663112250) (lf 1613893) (lf 1613893)) (node (lf 7181459491) (lf 16844587030) (lf 7181459491) (lf 7181459491)) (node (lf 3326257) (lf 7969876222341210996748) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 573462) (lf 11074084997)) (node (lf 58827026571307) (lf 11543199788) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 119860189937736) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 1130517866820010022) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 114360215797796) (lf 1695879)) (node (lf 11215908654132681342992) (lf 109963242962996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 8412724223781565628506) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 138002265882694) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 1080989263955099748) (lf 130855037943876) (lf 48930482233367)) (node (lf 1581245) (lf 117659958689846) (lf 1581245) (lf 1581245)) (node (lf 1126021967331803290) (lf 137997836664840) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 7231979435594699227144) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 109961363914776) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 1053967664244621370) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 138003205521430) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 9932374036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 83571943604235) (lf 972891874627551254) (lf 1122313)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1080981565829988436) (lf 1712209) (lf 1712209)) (node (lf 202317723467824) (lf 1130525563669954602) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9731940489) (lf 963875879145439239) (lf 114360350015526) (lf 9731940489)) (node (lf 16174817457) (lf 8486511179185817124916) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 8855464099248444571744) (lf 1777753) (lf 1777753)) (node (lf 2105589) (lf 1130534362313244752) (lf 2105589) (lf 2105589))) (node (node (lf 118757524668552) (lf 8264916047727113371672) (lf 999903577189695550) (lf 118757524668552)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099679) (lf 1130493675819008012) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 9150548914451132366872) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 981890277923520576) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128777) (lf 1130525562596212762) (lf 16175128777) (lf 16175128777)) (node (lf 3342663) (lf 8191102047635353419796) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211615) (lf 8191237155624174780436) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 136349643374616) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328513094792527882) (lf 8634085138372831739968) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245347) (lf 1130496975964553252) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1206973497100812292) (lf 1080947480969019403) (lf 12751192096) (lf 1206973497100812292)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1117019159478976596) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007267) (lf 2056262) (lf 2007267) (lf 2007267))) (node (node (lf 29138736029715) (lf 128649974677515) (lf 7969876238833885413418) (lf 29138736029715)) (node (lf 169328347856916) (lf 7896071254737473241142) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709622509769) (lf 128658296356966) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 7010456377123196321800) (lf 3293443) (lf 3293443))) (node (node (lf 12617678988) (lf 8412535036313332006936) (lf 12617678988) (lf 12617678988)) (node (lf 4765294659) (lf 117653516222522) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909264) (lf 1130493676355878932) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309867) (lf 96766418878476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3391851) (lf 262166) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8486322023603420708908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 1053952271081701448) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 1130525563267301412) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 12080021515) (lf 114354578571296) (lf 647215)) (node (lf 12819226795) (lf 8043645206227906461748) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 1130522266477199422) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 14362435670) (lf 107764890763326) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 1035927976699134006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087627) (lf 1130493675550572552) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 93467615510536) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749209) (lf 8265006119719660945432) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042054213) (lf 1026940568519524410) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 138000118136854) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 765693303332192276) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 14898937878) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1130534359494672422) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 109960223064122) (lf 7674701308757696561188) (lf 7600842271574581133446)) (node (lf 11216124835161333661712) (lf 1026919677798547508) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 65427317907527) (lf 123159932829786) (lf 65427317907527) (lf 65427317907527)) (node (lf 206716307161176) (lf 138003608223814) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 15436144742) (lf 14898937926) (lf 48929945329673)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 794709) (lf 1130517864806744072) (lf 794709) (lf 794709)) (node (lf 3211543) (lf 8191210127429340741640) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 1026904284635758616) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1080990361923141690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 972858889278324756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143287027277830) (lf 810731504870522904) (lf 855768595756744730) (lf 9740205143287027277830)) (node (lf 1351106279510458404) (lf 117659287601196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750363153) (lf 1053962166686400596) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 1103486374122078256) (lf 16175194289) (lf 16175194289))) (node (node (lf 14026940553) (lf 12885426187) (lf 882796791127900198) (lf 14026940553)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 126458870415456) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007229) (lf 76974940848136) (lf 2007229) (lf 2007229))) (node (node (lf 10404224882845061103626) (lf 9150359763266782461976) (lf 8191291221909447508030) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 900825483422728250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1130500272888872972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 747674506507763724) (lf 3326241) (lf 3326241))) (node (node (lf 10773348927599370608674) (lf 8486511163792654336024) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101460469257547055112) (lf 1053947873035190336) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892553) (lf 138000118136864) (lf 1892553) (lf 1892553)) (node (lf 3195211) (lf 7231889370199221420052) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 104463537258516) (lf 90117)) (node (lf 15369281699) (lf 8634103130781108699160) (lf 15369281699) (lf 15369281699)) (node (lf 119310502109321) (lf 8265105220901695832128) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712081609) (lf 138001460477984) (lf 16712081609) (lf 16712081609))) (node (node (lf 7379382255801213173892) (lf 900803497418096664) (lf 10335338522) (lf 7379382255801213173892)) (node (lf 103915728511147) (lf 8412724198492798189612) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461298454544) (lf 1053965465221333076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952529) (lf 1130514568956166192) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1071947978161831974) (lf 1812111379)) (node (lf 3691405347) (lf 100061195747382) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 131956428636256) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952545) (lf 666607516339306504) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698143899) (lf 7896017195049270280216) (lf 972885277557702724) (lf 14698143899)) (node (lf 175926223028256) (lf 1035933474257109050) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 134699570216972) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 747674506507845644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597573) (lf 3514795) (lf 8191264177221939052564) (lf 1597573)) (node (lf 56628540203047) (lf 7896017206044386557996) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772278987) (lf 8634103152771341254720) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 1103486373316771876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611021453) (lf 94567328596012) (lf 14496235552) (lf 11611021453)) (node (lf 3154468903) (lf 8855256909476329340980) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1117024657037197396) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 16443441240) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 1106004) (lf 11811733552) (lf 10182981044251920580612)) (node (lf 1098981675319574676) (lf 105565330604086) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043033) (lf 136355548954736) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 855758700152094728) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 900803493190123544) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 128649974677562) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1103489670777962516) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 111060070252556) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 130849265942550) (lf 2483134469)) (node (lf 1368201) (lf 900814488306401324) (lf 1368201) (lf 1368201)) (node (lf 129756332376260) (lf 8265105225299742343240) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856897103) (lf 16845684774) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433745) (lf 1008906378532012039) (lf 91270471270436) (lf 1433745)) (node (lf 8781505959783715651750) (lf 900818887158333492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933397) (lf 9150621006130030886998) (lf 5704933397) (lf 5704933397)) (node (lf 7986798679) (lf 1103496271069052996) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 14630838362) (lf 122058542137406) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 8043744286519220420662) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 107761266884616) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 105563317338136) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 1026943867054456890) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 138001460477974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 972858889278242836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1071961172301299734) (lf 1105927)) (node (lf 129204361715875) (lf 981879282807242796) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 131954818023496) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 1130511270018580522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 125351036928011) (lf 93469628776486) (lf 5435957261)) (node (lf 12953460909) (lf 8265105214304626065460) (lf 12953460909) (lf 12953460909)) (node (lf 122610110882003) (lf 126458467762266) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249018073) (lf 1130522267282505802) (lf 17249018073) (lf 17249018073))) (node (node (lf 10330573015638421438472) (lf 16644137080) (lf 122059750096976) (lf 10330573015638421438472)) (node (lf 35738356211743) (lf 9150593966940080570422) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913148743045081579550) (lf 1130534357481406472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490073) (lf 936823494653034504) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 10201235480) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 16643981370) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3227973) (lf 7674584206371291693076) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 114359142055956) (lf 155655)) (node (lf 11611185285) (lf 8855473066865280729112) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 8855401031261475225664) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664420122824) (lf 138002265882656) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 614411) (lf 1008889888475185176) (lf 972862187813519386) (lf 614411)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 1035953265466703956) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 1130525564072607792) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 117656804573268) (lf 107763548586026) (lf 10403094675)) (node (lf 12148170915) (lf 1026920777309962294) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 9150621013826612281444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 882780298318888968) (lf 3162371) (lf 3162371))) (node (node (lf 12684845205) (lf 98966247473176) (lf 8781623064364780814404) (lf 12684845205)) (node (lf 106115624304816) (lf 109956800512058) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510288929) (lf 1130517865075179532) (lf 6510288929) (lf 6510288929)) (node (lf 3260711) (lf 76970511826956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3457381) (lf 84664543035414) (lf 1204363)) (node (lf 10847144912193109417990) (lf 98967589650476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 128655746220096) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 134701180829732) (lf 15906726117) (lf 15906726117))) (node (node (lf 1417357) (lf 1053936879865249836) (lf 909831583300042784) (lf 1417357)) (node (lf 7449468967) (lf 963869282075623476) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 8412697199984778100822) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 16846274670) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 1026938371845161046) (lf 130853695766576) (lf 12147925139)) (node (lf 30239992635415) (lf 8855337975369133785142) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 134699301388296) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 7010501413119470108680) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1053925882802421784) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 981902372551442490) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 130851279847436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 96761721258006) (lf 4630814725)) (node (lf 1450121) (lf 1035922479140782124) (lf 1450121) (lf 1450121)) (node (lf 129756332327052) (lf 9150548940839411433544) (lf 129756332327052) (lf 129756332327052)) (node (lf 110620845065368920025317422) (lf 137999849930790) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 104464611000356) (lf 1695883)) (node (lf 62126769446957) (lf 8486403092794760036404) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704818709) (lf 9150666042126304673878) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 1103512763743715396) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1117015861950873696) (lf 114362363281476) (lf 13745439023113)) (node (lf 11584834533905444192282) (lf 8634040096878999814198) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 118756383326216) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 8486403077401597247512) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1117015860944044090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603336999258325028) (lf 138002265882646) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 7674539170375017906196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3219847) (lf 999906875724562454) (lf 581639)) (node (lf 1053936882281627786) (lf 1080958476085788716) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 1026938369496236116) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713616) (lf 1130517867088445482) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288604689) (lf 475147) (lf 107763280150566) (lf 3288604689)) (node (lf 132504104607917) (lf 8855419039062914973748) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254427492562) (lf 131956025983066) (lf 135254427492562) (lf 135254427492562)) (node (lf 2105595) (lf 1103500669920936016) (lf 2105595) (lf 2105595))) (node (node (lf 14496768148) (lf 7379472332187444281368) (lf 882809985267433534) (lf 14496768148)) (node (lf 11732412989545260630046) (lf 8855464076158700388406) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162959) (lf 134699569905676) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083))) (node (node (lf 55528357404707) (lf 8486466127796380549144) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453641) (lf 9150485886046581620800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 1130514567479771162) (lf 16711999717) (lf 16711999717)) (node (lf 3227975) (lf 91269397528596) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7453367392674450538516) (lf 286739)) (node (lf 15369281669) (lf 128653061865496) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 138003608223776) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 936839987327189024) (lf 1663115)) (node (lf 8707709976289488486540) (lf 126455380754476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079633) (lf 15301640276) (lf 16175079633) (lf 16175079633)) (node (lf 679987) (lf 16845881406) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 125351037141003) (lf 855777392386883626) (lf 14161240211)) (node (lf 819754100241744018) (lf 12214288438) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287234073) (lf 9150666049822886068324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 6051225685288554807304) (lf 3227907) (lf 3227907))) (node (node (lf 12617728148) (lf 7896026202248525037592) (lf 8191327257303536304202) (lf 12617728148)) (node (lf 140750441922736) (lf 1035937872303685690) (lf 140750441922736) (lf 140750441922736)) (node (lf 141302345490649) (lf 137998641578004) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 90169349013516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3408231) (lf 909811792090447894) (lf 1597587)) (node (lf 15503515811) (lf 7896026213243641315372) (lf 15503515811) (lf 15503515811)) (node (lf 15906513099) (lf 981894675970031688) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 1103496268921569316) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 900818890580885556) (lf 936856480001851424) (lf 385035)) (node (lf 12819243183) (lf 12080070708) (lf 12819243183) (lf 12819243183)) (node (lf 102157552558725185994768402) (lf 8855446079352376918102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925125) (lf 1080981565829988363) (lf 972874282441424944) (lf 12147925125)) (node (lf 11437512784544503578646) (lf 981884780365381686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9150593986187843141784) (lf 134699301470216) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 864774696976515096) (lf 14966579355) (lf 14966579355)) (node (lf 46734143692867) (lf 1080981565829988410) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772459235) (lf 134701180551190) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 972854491232124940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13556596758) (lf 13221568645)) (node (lf 58827831877675) (lf 864785692092792876) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8634085142770878251080) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 1130522264866586662) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433759) (lf 12214255623) (lf 118758262374436) (lf 1433759)) (node (lf 11216124826914795126800) (lf 963869282075836468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 8634085152666482901082) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 134704133701702) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 1080989262411497483) (lf 13556596806) (lf 48929945346057)) (node (lf 12685058221) (lf 8265123229802647207990) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 1103492968507588616) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 855758700689211400) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 963853888913047576) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 1117018059967332410) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 138003608223766) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 81368558338068) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 117656804573195) (lf 999913472794427414) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 8412679162496524402732) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1117010363385823316) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194349) (lf 1130534359763107882) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456909) (lf 963875879145439243) (lf 118758396592166) (lf 11879456909)) (node (lf 132504104607889) (lf 8855446060660679245876) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348821) (lf 9150612004428334268512) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105581) (lf 1130534362850115672) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 8412490000317058220056) (lf 1071961172301365310) (lf 1269787)) (node (lf 105565935550638) (lf 128655075131446) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708973774) (lf 1130494775330652172) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 8191020978444014092300) (lf 3211553) (lf 3211553))) (node (node (lf 55528357404677) (lf 117657945423896) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166948361) (lf 1008911876090396736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974503) (lf 1130534358689366042) (lf 1974503) (lf 1974503)) (node (lf 3457353) (lf 8781397857995132813332) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 8781532965983954173972) (lf 1106053)) (node (lf 8412526040113556504708) (lf 6715425585324827770924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063694858) (lf 8855446067257749012544) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962027) (lf 1103478676735262756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652990688889487364) (lf 1116976279532273688) (lf 13153894432) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 819754093865517108) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 15435874388) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007251) (lf 16443326538) (lf 2007251) (lf 2007251))) (node (node (lf 46730922074131) (lf 131950455947348) (lf 7969930282029413957674) (lf 46730922074131)) (node (lf 1387137825643986964) (lf 8265006136212335362102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930391) (lf 131956831289446) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 7674539163777948139528) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 8633895965198249279512) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 119852807913530) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062288) (lf 1130494775867523092) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326251) (lf 792710504929165324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 104457765650454) (lf 1409359877)) (node (lf 11208532105) (lf 8633895976193365557292) (lf 11208532105) (lf 11208532105)) (node (lf 15906513093) (lf 1080973869248577608) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 864791188308672523) (lf 122052099489824) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8634103164865969160278) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1035947770123173978) (lf 12751257662) (lf 47830836387863)) (node (lf 135252682399922) (lf 1053942375477051446) (lf 135252682399922) (lf 135252682399922)) (node (lf 6376087579) (lf 1103473177297993736) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 7010528434717234380808) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 8412580072309605793816) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021381) (lf 1035947767908483130) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 134701985955862) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 9932292116) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 15972810774) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 900814489111822380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 1130500274902138922) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 109955995090955) (lf 8781505953182282924068) (lf 1187857)) (node (lf 11879702701) (lf 1035926877187506228) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 9150612001129799385178) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 134706147213382) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233353) (lf 15435874315) (lf 15972810822) (lf 48930482233353)) (node (lf 35738356244535) (lf 8412724203990356328502) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1103500665089097736) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8781505937789120135176) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 1035911484024717336) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 15435874362) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 999880487445200916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004101) (lf 819738704125280280) (lf 909811792090497050) (lf 13490004101)) (node (lf 1351106279510458380) (lf 8265123224305089069100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843385361) (lf 1080983764853276756) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 1130507971886301232) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027202705) (lf 109960223162440) (lf 7674728331454972461094) (lf 14027202705)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 8855491120846208843872) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 7010393326728413020168) (lf 1941693) (lf 1941693))) (node (node (lf 10404368998033136959498) (lf 94568200896536) (lf 8781587032269226901566) (lf 10404368998033136959498)) (node (lf 105015575691422) (lf 105558753935418) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926440472734) (lf 16442818572) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178789) (lf 855760899175268364) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 8855446045267516456984) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473106039078920) (lf 1080969471202066496) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175112393) (lf 134701985955872) (lf 16175112393) (lf 16175112393)) (node (lf 3244363) (lf 96766955749396) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 107762072190996) (lf 155653)) (node (lf 125905692565667) (lf 8855464059666025971736) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 8412679173491640680512) (lf 13490495625) (lf 13490495625)) (node (lf 2040049) (lf 134703328296992) (lf 2040049) (lf 2040049))) (node (node (lf 106507) (lf 83571944095768) (lf 114359544709146) (lf 106507)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 1080987063388209236) (lf 14027448521) (lf 14027448521)) (node (lf 16174948529) (lf 1103496269726875696) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570207763) (lf 13422362631) (lf 7969930279830390702118) (lf 5570207763)) (node (lf 3691405331) (lf 963870381587251254) (lf 3691405331) (lf 3691405331)) (node (lf 53332287332425) (lf 136354475212896) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952513) (lf 738665108095549448) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 8264952076524132401176) (lf 7969903274725300846660) (lf 14698111123)) (node (lf 175926222913568) (lf 1053947873035026490) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 137998105100300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 765688905285763084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3375461) (lf 8781559987581718446100) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8264952087519248678956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 125357211287616) (lf 14698504387) (lf 14698504387)) (node (lf 9224435015574619766954) (lf 1130507971080994852) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11610988677) (lf 900814492534374444) (lf 14898937888) (lf 11610988677)) (node (lf 4228243499) (lf 100067638165556) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 16107044948) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 16443490398) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 688139) (lf 111062486171696) (lf 10182981059645083369476)) (node (lf 9002857884217955877012) (lf 900819986669961270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 1103458883646619656) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 909801896485847048) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 83568521330712) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 131948912214074) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 137998641971220) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 114358605185036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 11006148630) (lf 4630618117)) (node (lf 11879620745) (lf 94563637608492) (lf 11879620745) (lf 11879620745)) (node (lf 114362766885004) (lf 8412679177889687191624) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856897071) (lf 1130507971215212582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695889) (lf 1008906378532012043) (lf 93469494558756) (lf 1695889)) (node (lf 1450033) (lf 7896107282434980642868) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 126458199326806) (lf 5973385285) (lf 5973385285)) (node (lf 7986798647) (lf 1130517868833275972) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 14630871130) (lf 130854635290686) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 8265105215404137693238) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 16442785800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 9127378952) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 900803493995544600) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369576645) (lf 1035951066443415610) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 134703328296982) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 999880487445118996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3506553) (lf 107756837699606) (lf 73735)) (node (lf 783720904639398026) (lf 1008900880974118956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 138000118366250) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 128649974464523) (lf 96768163708966) (lf 2214731785)) (node (lf 11879686289) (lf 8412679166894570913844) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 8855491117547673960538) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315284696) (lf 1103503968053215306) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280490633) (lf 6641602569237720039448) (lf 130855843250256) (lf 119307280490633)) (node (lf 34638576148527) (lf 123157516910646) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195735) (lf 134699569823756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 972852292208869384) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 8043744270026546003992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 900825484228100160) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1103489671180615706) (lf 16577847527) (lf 16577847527)) (node (lf 3260741) (lf 8191093040436098662420) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 118757188632596) (lf 155659)) (node (lf 15369347237) (lf 9150620972045170425880) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 117660629778496) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 134704133701664) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 1026904286984699928) (lf 11006148640) (lf 1155211)) (node (lf 6936768500368374268044) (lf 8634103141776224976940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 1053967664244621396) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 117653516222475) (lf 114360618450986) (lf 12013707411)) (node (lf 12148170899) (lf 1035927976698921014) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 126459138850916) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 74771488489480) (lf 3187075) (lf 3187075))) (node (node (lf 12684845197) (lf 7084369463003828371480) (lf 1071967769371164742) (lf 12684845197)) (node (lf 1153027620231151792) (lf 963880277192015930) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510223393) (lf 1103503963892465676) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 909804095509102604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3506533) (lf 747682203089190934) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 819749694074175532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 131954281152576) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 137999715713060) (lf 1941739) (lf 1941739))) (node (node (lf 139275) (lf 1053936877918584843) (lf 936853181466918944) (lf 139275)) (node (lf 7449600047) (lf 1008905279020417076) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 8634058128869695373398) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 1103489673596534846) (lf 1859795) (lf 1859795))) (node (node (lf 10268876933) (lf 1026938369496236043) (lf 882802288686039088) (lf 10268876933)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 137997836271624) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1080947480969297944) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1008923970718318650) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 1130534358286712852) (lf 6913024035) (lf 6913024035)) (node (lf 3260721) (lf 855760899712466956) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 12751192086) (lf 9463472261)) (node (lf 96768164659336) (lf 1053936877918699564) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 117661166649416) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666798638) (lf 1130514568285077542) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302663) (lf 1080963973643681799) (lf 107763145932836) (lf 1302663)) (node (lf 62125695672337) (lf 8855337974269622157364) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544182333624451366932) (lf 131955757547606) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 15033491552) (lf 118760409858116) (lf 48929945346069)) (node (lf 12953559221) (lf 8855401025763917086774) (lf 12953559221) (lf 12953559221)) (node (lf 1126021967331868874) (lf 1103489669972656136) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326223) (lf 122054918258696) (lf 3326223) (lf 3326223))) (node (node (lf 2885984291) (lf 8633977029991542095896) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 15033172026) (lf 47833655337027) (lf 47833655337027)) (node (lf 195719848296484) (lf 134704133701654) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277119) (lf 8191048004439824875540) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3416479) (lf 114354578571286) (lf 1122439)) (node (lf 1053937981793255562) (lf 1116987273641623596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 1035945568885194836) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 1130522265135022122) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436088337) (lf 900825483422728203) (lf 11140644902) (lf 5436088337)) (node (lf 132503030833297) (lf 119858847760436) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254830153943) (lf 136354072559706) (lf 135254830153943) (lf 135254830153943)) (node (lf 2056429) (lf 1130525566220091472) (lf 2056429) (lf 2056429))) (node (node (lf 118757524668552) (lf 774702704428941336) (lf 7674728344649111994430) (lf 118757524668552)) (node (lf 106115691372719) (lf 125356540198966) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 137998104789004) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293467) (lf 81373255860236) (lf 3293467) (lf 3293467))) (node (node (lf 55528894275619) (lf 8634040080386325397528) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 109964048269376) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023753) (lf 1130517866014703642) (lf 15504023753) (lf 15504023753)) (node (lf 3260743) (lf 7231871355800711905300) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7674728321559367811092) (lf 548883)) (node (lf 125906229502117) (lf 9150666008041444212760) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 8412724209487914467392) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 138004682096672) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1155085) (lf 1053925882802143243) (lf 1071947978161569824) (lf 1155085)) (node (lf 8707709974640019669132) (lf 128654404042796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 1053968763756265556) (lf 15101206673) (lf 15101206673)) (node (lf 1666396739890462770) (lf 16443277380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618653843) (lf 125353654517844) (lf 7969849217236121141290) (lf 945853788618653843)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 131956697071716) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 6125012661583527231496) (lf 3252619) (lf 3252619))) (node (node (lf 12617728140) (lf 8043600154838469885976) (lf 8781650096957661364312) (lf 12617728140)) (node (lf 140750441906352) (lf 1080973869248479290) (lf 140750441906352) (lf 140750441906352)) (node (lf 141302345490641) (lf 137998641659924) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 91268860657676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3457383) (lf 999883785980035094) (lf 1597603)) (node (lf 12282355879) (lf 8264961094718503436332) (lf 12282355879) (lf 12282355879)) (node (lf 14027415693) (lf 1008916274136907848) (lf 14027415693) (lf 14027415693)) (node (lf 1941733) (lf 1103500666968145956) (lf 1941733) (lf 1941733))) (node (node (lf 385031) (lf 98961684070411) (lf 972885277557686304) (lf 385031)) (node (lf 16040468655) (lf 864790090139303988) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 1103496270666399806) (lf 2040053) (lf 2040053))) (node (node (lf 810731505810817156) (lf 1117010364392734806) (lf 7969930285327948841008) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 1008906378532257846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454455960) (lf 137997836353544) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 747672309632122888) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 7896071238244798824472) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 14362001466) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 137999715434518) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7969903243938975268876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 13959299094) (lf 10000375941)) (node (lf 58827831894059) (lf 7896071249239915102252) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 8855446071655795523656) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 1103503965637296166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695903) (lf 12214919222) (lf 130852890460196) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 981883680853753908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106488855) (lf 8855446081551400173658) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028512710705334) (lf 138002668585030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619751945) (lf 15301640199) (lf 13959299142) (lf 18143619751945)) (node (lf 1548469) (lf 8486484158687564480566) (lf 1548469) (lf 1548469)) (node (lf 794715) (lf 1130514566271811592) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 7453340364479616499720) (lf 3277077) (lf 3277077))) (node (node (lf 3422904355) (lf 981868287690965016) (lf 3422904355) (lf 3422904355)) (node (lf 56630687948871) (lf 15301640250) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 138004682096662) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 909808493555613716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 774702707851493400) (lf 747682203089240090) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 8634040091381441675308) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 14362001492) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248952559) (lf 16443113520) (lf 17248952559) (lf 17248952559))) (node (node (lf 14026940557) (lf 1026926274868150283) (lf 122056931524646) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 9150593965840568942644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106603593) (lf 125359358771296) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105533) (lf 1103512765488545886) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 8486276976612030644248) (lf 7969903271426765963326) (lf 50031738740763)) (node (lf 105565935550622) (lf 131953610063926) (lf 105565935550622) (lf 105565935550622)) (node (lf 8265145767599913156766) (lf 1130496974353940492) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 8781316788803793485836) (lf 3244321) (lf 3244321))) (node (node (lf 55528894275589) (lf 119856968712216) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 1026926274868314176) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999689) (lf 137999715434528) (lf 16711999689) (lf 16711999689)) (node (lf 3490121) (lf 6494019607249497178132) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 936830091722801172) (lf 1138821)) (node (lf 1368103) (lf 810742494819418156) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1130500274499485732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1206988890464952330) (lf 10201653272) (lf 573472) (lf 1206988890464952330)) (node (lf 3288719399) (lf 7896026217641687826484) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 1080992560946430036) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 16845979722) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 131948912214027) (lf 8191327239711350259754) (lf 46732801122323)) (node (lf 169328347742228) (lf 8412580088802280210486) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622509721) (lf 136354877866086) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 738665108095631368) (lf 3326211) (lf 3326211))) (node (node (lf 2214846491) (lf 8855256894083166552088) (lf 2214846491) (lf 2214846491)) (node (lf 5570601027) (lf 123151745450042) (lf 5570601027) (lf 5570601027)) (node (lf 140752589668568) (lf 1130496974890811412) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375405) (lf 104463000387596) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 4697882646) (lf 2483101701)) (node (lf 1368229) (lf 8855256905078282829868) (lf 1368229) (lf 1368229)) (node (lf 14027366541) (lf 1117002666804412488) (lf 14027366541) (lf 14027366541)) (node (lf 62129856929895) (lf 1130496976098770982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 900819990092513334) (lf 936859778536783904) (lf 1187979)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8855464093750886432854) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1035947767908483083) (lf 111063425695806) (lf 47832447000599)) (node (lf 135252212596902) (lf 1080963973643927606) (lf 135252212596902) (lf 135252212596902)) (node (lf 6107586635) (lf 1130494775062216712) (lf 6107586635) (lf 6107586635)) (node (lf 3260685) (lf 96766150443016) (lf 3260685) (lf 3260685))) (node (node (lf 35736342700049) (lf 8486367048604578218008) (lf 35736342700049) (lf 35736342700049)) (node (lf 11953868501719538221060) (lf 1053962166686400570) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007331) (lf 138000520839190) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 81368558256148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 104458302767126) (lf 13221666949)) (node (lf 96218878664867) (lf 7896107278036934131756) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 16443064362) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140957193) (lf 5637619723) (lf 972867685371658276) (lf 1140957193)) (node (lf 106114751783085) (lf 1080962874132299828) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 125358956118106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 138004682096710) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454868) (lf 1080992560946429963) (lf 114362765934666) (lf 10330573015638421454868)) (node (lf 35738356244527) (lf 8486511180285328752694) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 1130522262853320712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 882780298453483528) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 1053925882802634776) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1080992560946430010) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 1130496975293464602) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 1071938082556870676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268844169) (lf 83571943882776) (lf 936833390257373210) (lf 10268844169)) (node (lf 1351104630041640972) (lf 8634058105779951190060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396644407632502259728) (lf 14630469716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507191877809) (lf 1103489672657010736) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248239752) (lf 963880280480464968) (lf 7969876236634862157862) (lf 936845489248239752)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348761) (lf 9150639026026098540640) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058959936815292) (lf 7453115184498247565320) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10404369013426501148682) (lf 6715425574329711493144) (lf 8191327250706466537534) (lf 10404369013426501148682)) (node (lf 1581121) (lf 981890277923356730) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 1103486371706159116) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195173) (lf 76970511745036) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399365) (lf 1116998268757901376) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 138000520839200) (lf 1974501) (lf 1974501)) (node (lf 3293515) (lf 7231916391796985692180) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 9932685332) (lf 286725)) (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564335817) (lf 8486466149786613104704) (lf 14564335817) (lf 14564335817)) (node (lf 1974473) (lf 16442245152) (lf 1974473) (lf 1974473))) (node (node (lf 221195) (lf 963853892201398296) (lf 118757591285786) (lf 221195)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 1117015860944044116) (lf 15101206735) (lf 15101206735)) (node (lf 141303419117745) (lf 1130517867491098672) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812127763) (lf 13422878792) (lf 96768432144426) (lf 1812127763)) (node (lf 3959840787) (lf 981884780365168694) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 8634112179761805312100) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 9126985736) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 8486313005409049673752) (lf 7969930296323065118788) (lf 981871590588432522)) (node (lf 106115691421873) (lf 1080969471201902650) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 1103492968776024076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 9395503116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8191291198819703324692) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8486313016404165951532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246211) (lf 8634112159970596012096) (lf 15772246211) (lf 15772246211)) (node (lf 9224444022773874507946) (lf 1103489671851704356) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1155205) (lf 94563637493771) (lf 15972810784) (lf 1155205)) (node (lf 7449468971) (lf 864790088797077556) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 16643981396) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 16846143582) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 981902375571374166) (lf 114361021104176) (lf 10268876947)) (node (lf 1098981675319459988) (lf 8265042165009354391606) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622395033) (lf 1130480481410842632) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1026904284635545624) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 136347495596090) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 118756651761676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 11140382742) (lf 2483200005)) (node (lf 1450149) (lf 963864884029112364) (lf 1450149) (lf 1450149)) (node (lf 129756332376204) (lf 8486466154184659615816) (lf 129756332376204) (lf 129756332376204)) (node (lf 61030076833871) (lf 1130511269750145062) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 1026920777309929479) (lf 96768029491236) (lf 1302667)) (node (lf 35737416622125) (lf 8043681235024925491252) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973385237) (lf 9150639020528540401750) (lf 5973385237) (lf 5973385237)) (node (lf 7986667575) (lf 1103500669115629636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 1026943869403299936) (lf 13153910852) (lf 1253401)) (node (lf 1414164371814629402) (lf 8412679167994082541622) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 16845438984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 111059801817096) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 7896107267041817853976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495621) (lf 1053965465221333050) (lf 13490495621) (lf 13490495621)) (node (lf 195719848542276) (lf 16442245142) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440955) (lf 1071938082556788756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3539321) (lf 936856480001851414) (lf 188423)) (node (lf 8633859947400709554314) (lf 1035922479140995116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 981902372551442516) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 475143) (lf 792724798580326438) (lf 3288473609)) (node (lf 16174686381) (lf 8855401024664405458996) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959250) (lf 9150639022727563657306) (lf 122060287959250) (lf 122060287959250)) (node (lf 2056427) (lf 1130525565817438282) (lf 2056427) (lf 2056427))) (node (node (lf 10268868744) (lf 6715389545532692463640) (lf 122060286967896) (lf 10268868744)) (node (lf 34638576148511) (lf 8486529194683838267446) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 137998104707084) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 7969930263337716285448) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1130511268944838682) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 6272640663966070390804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 130851816718356) (lf 286731)) (node (lf 12148056197) (lf 126454038577176) (lf 12148056197) (lf 12148056197)) (node (lf 972891882211803272) (lf 8265123235300205346880) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 138002668584992) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 1026904284635267083) (lf 11140382752) (lf 1269899)) (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948553) (lf 1080989262411497556) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 123154362794068) (lf 118758665027626) (lf 14161191059)) (node (lf 12282388643) (lf 1053942375476838454) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 9150639028225121796196) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 936823494652641288) (lf 3195139) (lf 3195139))) (node (node (lf 12684796045) (lf 7379517368183718068248) (lf 972891874627551302) (lf 12684796045)) (node (lf 140750441922748) (lf 981894675969933370) (lf 140750441922748) (lf 140750441922748)) (node (lf 53332287299617) (lf 1130525561656688652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 936825693675978764) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3539301) (lf 10334978070) (lf 1597579)) (node (lf 11745419427) (lf 7379517379178834346028) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478159274122) (lf 136352327729216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 1103492970386636836) (lf 15906726061) (lf 15906726061))) (node (node (lf 139271) (lf 11543085063) (lf 1071961172301299744) (lf 139271)) (node (lf 11879702699) (lf 1035926877187293236) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 119861129461846) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1130511271360757822) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 1035945568885194763) (lf 7969876242132420296752) (lf 12147957909)) (node (lf 65424633159703) (lf 109963377180726) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570648) (lf 1103466580228128776) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227913) (lf 91268592222216) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 10201022488) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 1035945568885194810) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7181459523) (lf 137999044263958) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 8781505939988143390732) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 13153894422) (lf 10000343173)) (node (lf 1400875) (lf 1080958476085575724) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8412697192288196706376) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 1103496269055787046) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433735) (lf 1080963973643681803) (lf 11006427172) (lf 1433735)) (node (lf 62126769446929) (lf 9150485879449511854132) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 134703730999366) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 15033524320) (lf 122058944790596) (lf 18143619768329)) (node (lf 12953559213) (lf 9150548930943806783542) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 134699301781512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 130851011411976) (lf 3178773) (lf 3178773))) (node (node (lf 3422855203) (lf 9150485864056349065240) (lf 3422855203) (lf 3422855203)) (node (lf 47834058006599) (lf 1035953265466703930) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789637) (lf 138002668584982) (lf 15369789637) (lf 15369789637)) (node (lf 3309887) (lf 765693303332274196) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3383707) (lf 122052099489814) (lf 1368199)) (node (lf 1417261) (lf 11543412780) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200842) (lf 1053959967663112276) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1657386792661942320) (lf 1103503965905731626) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436219409) (lf 105558753935371) (lf 111061815083046) (lf 5436219409)) (node (lf 12953460881) (lf 8412724202890844700724) (lf 12953460881) (lf 12953460881)) (node (lf 135254830145746) (lf 8634103170363527299168) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056381) (lf 1103512764549021776) (lf 2056381) (lf 2056381))) (node (node (lf 14496768136) (lf 7895981166252251250712) (lf 936853181466984510) (lf 14496768136)) (node (lf 106115691372703) (lf 8855473083357955145782) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 1103472078054785036) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326235) (lf 7231790286609372577804) (lf 3326235) (lf 3326235))) (node (node (lf 29140078338053) (lf 8855401009271242670104) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 963875879145603136) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 1130522264061280282) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 7453232284685629177876) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 7969876226739257507860) (lf 548899)) (node (lf 125905692565637) (lf 131951596797976) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 8486511185782886891584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630361895557480490) (lf 1130494776941264932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887652990688889487364) (lf 1080947482513244184) (lf 936842186350477344) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 1080990361923141716) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 2007110) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 126452897726548) (lf 8781505956480817807402) (lf 1220629)) (node (lf 169328347856932) (lf 864791189650931766) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 136354743648356) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 84671522357256) (lf 3260675) (lf 3260675))) (node (node (lf 103364428988556) (lf 8264961083723387158552) (lf 103364428988556) (lf 103364428988556)) (node (lf 1597507) (lf 13422362682) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1103472078591655956) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260715) (lf 93467883945996) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 91262015504406) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 13624713357) (lf 1026930672914825288) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 1103503965503078436) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 12080021511) (lf 999906875724562464) (lf 385055)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 123159664394326) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 1130517868430622782) (lf 2007269) (lf 2007269))) (node (node (lf 47830433718291) (lf 14362402902) (lf 8191327243009885143088) (lf 47830433718291)) (node (lf 104465887019174) (lf 1026920777310175286) (lf 104465887019174) (lf 104465887019174)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 122058542669978) (lf 8043645190834743672856) (lf 122058542669978) (lf 122058542669978)) (node (lf 55531042021443) (lf 1008926169741606970) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 137999849668630) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 8191327223218675843084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 14496235542) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 8633941012189639344172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 1130525563401519142) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 12214255627) (lf 855774093852000292) (lf 1695919)) (node (lf 11216124835161333678096) (lf 1008905279020630068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 47834326425623) (lf 9150593986731289870426) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 134704670638150) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 15301927012) (lf 14496235590) (lf 48930482233365)) (node (lf 1548461) (lf 8855419040162426601526) (lf 1548461) (lf 1548461)) (node (lf 745557) (lf 1103496267042521096) (lf 745557) (lf 745557)) (node (lf 3162391) (lf 7674701293364533772296) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1008889885857841176) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1053968763756265530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 137999044313114) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 936830091722489876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 774702701744422923) (lf 10335027226) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1026940568519524436) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 16845766704) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879456905) (lf 12886007872) (lf 130853024677926) (lf 11879456905)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 8634112177562782056544) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 1130534363252768862) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 8633850929201975492632) (lf 7969930293024530235454) (lf 50031738707987)) (node (lf 105565935485086) (lf 136351656640566) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708973726) (lf 1103478675124649996) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277089) (lf 76967961608204) (lf 3277089) (lf 3277089))) (node (node (lf 10773132750418740527108) (lf 8412724187497681911832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101460473106039095364) (lf 1035933474257272896) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040039) (lf 137999849668640) (lf 2040039) (lf 2040039)) (node (lf 3162443) (lf 93468420816916) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 972858889278636052) (lf 1204357)) (node (lf 30239724199971) (lf 7379508371979579588652) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198019) (lf 123158187999296) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023324234498250) (lf 16443015204) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11611021453) (lf 810742494416699403) (lf 13556596768) (lf 11611021453)) (node (lf 4228259887) (lf 8264961099116549947444) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906933904) (lf 1117021358502264916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056439) (lf 16443375696) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 136348502523988) (lf 104465416306736) (lf 46732801155093)) (node (lf 99517816152213) (lf 8486367065097252634678) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 131957099724906) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 747672307484590088) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 9150404799263056248856) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 125351037141050) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668560) (lf 1130500273425743892) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 107761535320076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 111055640723478) (lf 4630585349)) (node (lf 11879637129) (lf 100067101294636) (lf 11879637129) (lf 11879637129)) (node (lf 15906513037) (lf 13422461000) (lf 15906513037) (lf 15906513037)) (node (lf 62129856929871) (lf 1130500274633703462) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187975) (lf 100061195714567) (lf 999913472794427424) (lf 1187975)) (node (lf 16040452263) (lf 8855301945472603127860) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 125358687682646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 134703328313412) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 1053962168901124186) (lf 114361960628286) (lf 84022336846697872777953286)) (node (lf 135252682399910) (lf 1116992771199762486) (lf 135252682399910) (lf 135252682399910)) (node (lf 6107586587) (lf 1130496974085505032) (lf 6107586587) (lf 6107586587)) (node (lf 3293453) (lf 7969786148149640167432) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 8633941001194523066392) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 1080983764853276730) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442819) (lf 2007062) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 909808493555531796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 909831583300042774) (lf 13221798021)) (node (lf 129204361732267) (lf 109962706092076) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 9150639012831959007304) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 16845717546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731789) (lf 117653516009483) (lf 7969930278730879074340) (lf 2214731789)) (node (lf 12953460911) (lf 1116991671688134708) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 8634112174264247173210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924184) (lf 1103496271471706186) (lf 25233924184) (lf 25233924184))) (node (node (lf 10330573011789929414664) (lf 16644104312) (lf 118760812511306) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 8634085132875273601078) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1103503963624030216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 7674728314962298044424) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 1080947480969510936) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 15704342586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 1130500273828397082) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178821) (lf 90169885884436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490069641) (lf 83566776221707) (lf 738675005982015514) (lf 13490069641)) (node (lf 1351106279510409228) (lf 8855419034664868462636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716465226540187664) (lf 1026943867054456916) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177937) (lf 134701986136112) (lf 16175177937) (lf 16175177937))) (node (node (lf 1204243) (lf 981894678989979720) (lf 909818389160575014) (lf 1204243)) (node (lf 3557187603) (lf 131953475846196) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 128657893703776) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 81372987424776) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 7379508360984463310872) (lf 8781623061066245931070) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 1008911876090232890) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1071933684510277644) (lf 3227941) (lf 3227941))) (node (node (lf 11611185315) (lf 123155503644696) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 12885590080) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 2007072) (lf 2040037) (lf 2040037)) (node (lf 3342667) (lf 7453277320681902964756) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c09f52f984ee09cc70c52f78eea4bd642c872ea5b701a496d52f38c1e3932978c14f03814bbe03380bb25260512976c6e9099e136c2be8e56a5d721bc3e152e9874a112a973c0d506f54b963738c2aa5c747f436d52e1833e06946eb52df8f264a6c16952ad815e4ab296ec2711ae14b6e01d8072a3ff47fc36d52d99c9a176c76852d7a53a026a96ac86b0e71486e90d82d2a5a73b5421a8d84a5a30ca491052cf9bb6176c6f452338d2a48cc41252cd8c7a33a2965c08900d2074495882590f0e4b264358792a5234a443c452c780d24ac2962c19d01760264961c74310d21cda386c0390e3601dc113872b002e1c343f383d8a58303ac0738d34a50f116c22f8ed08e3f1fc405d871f0e991c6e3c2878d0e1a1c6c39587ef250d49fe3a380ba99c349fc15086e9250237747328e6b1a7e117c3348ce117b205d438ac0bb0e861d1c38687150e561fac943d28700ed4afe05d83d90e8e4af642c87eaa5770a1c13452b98f1a207c3f752b780d201ac72552b5844e4ace0e4826ca563074411352af8816020a956c6ef0dd61aac34f833d25570e541b952a9873e136c1ef52a7806209b293bc0690dce089491081c91cb6498615c826c815f0af4057819b24c902be75580af057a1bbc375839506e60ddc19481b5036239dc0448dc1048649da057c0af24c248c472f52a58eb604fa951c0ff020e490c6ee52a180e6001409f528da51a02ea94fc09705a24a7639c929b90d61ea294cd29301754a3e94780baa52f21643ad529589b63702949c75b252321643a352779a8e019c15080e71c02378493b814f020e4a3e3a491cf027d02be11e80aea51b1d2c16a87af8e361eba945d2891be206b46d75289834a06a46e9528780120f62942c06b1b914a0e3078dcaa503021c0448ddca4ff03bc0738d58815f0af437786eb015e483a93ece2104e2397a93dc8690ead02be71080af1ced49d6033803d01ca053c90cc07314fb02ec388d2190e5502be75582bd011a49d472f81cd036206d40cd86ef0dda0a3c1388a7d015e03ac07787111c1e10d4705527989b6051253ec2a7011229f43d3870d0e8649de6e08ea700ce118405d4a7d854e0b4c3348dc11d42019c38884351d391dae421876a8e230a9c04486e90dce116c3078a7d04b21e4c3888745017603ac6eb85431c2538a67148d3907ce38b293ac6e703be09b2939c5d907bd49c6355926f8d3e0cf2936c29d00d202ec90e874706fa1c541b987890652089291bd2370f0949ae0d2813ea4d30b448ea8224a4cf21a43c252658dde1bac907526390d61d9a930c6ef0dda1b9c92fc293052e024415c925aa4bb0a5c92dc1d904d9495e3748437086a3b747668ef100d611441cc83e324ae3bdc23485790afa15fc26791c2a4b321a43f3525788a201ac0d480bb0e861d1c386871510021fac23e855d07ad49563b3925390d61d12928c7710385491608380672489493e3c288690ee149361bb80d906fa11340e080bb24321dc2925c6ef0dd60dcc924c37b05660e52908c6ab0d3e01bc19e9210a48f1c343958072a48b1d0c3a287470e1a1c4438a87710ece1d6c0e1817b0aba0502921c1b12419487e075921f00d207043b887750e1a1c543a187850e5e02ec113807907a23b72920c069029e04fc91fc225247b1d74421878aa47704fc03992398eae48de434872aa46b1dcc4358750a46721bc42a52318dce488e0489222a45f02340478194a45b3bc421a8d90a39b024c8e6522b8ebe074411292298e361e3241cc86d1071489e07681c0a44b1e3405d871b0e95488e15c8268a4430744112521f833e375290ec2d1243702ec3d3921990d21d0a90bc0ef05a21e9c38687430176114476e5215848e0e52909c45d1db9484606680cf06f5213e061837a8e471c8c427520f872a0dda906c6e906eb023c0c3437386ea034c1b9520b8dce0b0433287c181aa0dda393c7270f8147b68f687c2a4130d448f147258e4a2192903c0a10895481635e86d89027204c3e1520385f6480636e91ff863247f642e87b590da1ed28fbc6b923ed1c8642f87210fae0e028fdc3550df947e636183d309b947de1848322a3eb1b348f9c6b50e021b923e9c1db006d1ca639487d2a3e31ca43e98382a3df0e0c19987d30f7b21bc3de51ed90de1eca8f5c2f9063147a609e83328ec71c943b1481390de216a3dbc86f10250bce43087b685c30bcc17080d8a3cf19cc37e51e5806200cc2e151e3814206528f0c6a70d3246b28efc2b904c9477616781bd0709476e15b82668963128c25883bd00321f7c434870aa3b318b42148442a3af1ae41a68320a3ab1e148e9c8690f4d47463f691cf90861d720eec0cb01a200da0edc1db03ba1aca8e6c469085d472e23680d8a393113c24051c788ca127a8e2c6e717bd470e1eb91c188fa46fe3f391bd90d22002276c2b50cc5139e27686a309cd46ee2ca86fc8aef35542a18d608ae715dc06a8572a37301b407c83ff010546de10c8207006d46ce31c91b2a36b138c0b551b38d521a6c8d8c3570df946be354869b235b0d4437e51ab857609a28d4c1df04c9469e36d85c9234b2174413c86d104d468e35886a3093708dc19e448b8916126c06c4cb3a346321427b8cb2a34713ec2838c70a3431b0436e519f8c7e190405d519d859619c28cdc30106b60d128ccc1df056e08e28cbc2cb04f1) (ReplayFast.packedGroup 6 0x4ace30791f11c2949ce0eb87eb10b21d1c9b181b10336397c11e80891c4a38b603282a51c02039405d4e2986fe0b5a0ebcdc103ae49cc11e80d5018e019403886e90dce38c42178e2d072e0e9426d8e2907ad49ce6e0806503620ca40eb927326c64acc72f527381aa034c06680c70dd21b9c759842f1d6200d41cb84db24e608e2959c0891b82066c15292751c01075e9b18173241e075c3078e5e83af0ca46e080652566075c2ec92a91d31075e06a80d3019a1b9c11c866503ae38ea959c08b26c637040d8819b01aa034c37393510cca022c9b180650bb24aa47588e09256639929a8cebd1c2a39cc959c2a524e94a862c3848291af035406986e71177179c33240b3836606c40cd80d300ca02cc46b8db11b86374c07282a9270222ec9c180bb0e8e21643c480d3018e1b9c9108225256636e245dc1b111ae370c1548db101ca02cc355869f043a0d040b9920f00ca1bbc37583911b7a0dfc45d938691af01c446b92a1269303949608dfca54302cc0d9819b00ca4e2c154875f2692053c6ca8e13031235b4042923b0f1a207c9a8523b81a6031c3739221044a4acc6fc475f80ca1d7c40f878d044a004c003923a91af02cc0d9819b01a6031c03286e727160aa49c688d71c26053c3af881f0f1a488411292b31ce11d7e03287330ebe4a829c6d38b055202cc0cd80d300ca039406e8d6d03124dcc6ca8df902960404910923d027d235e9c582a90166066c06a80d300ca1b9c46b88430e921e2c112822b001e176405d8665233f118490948d7a7160aa405981b10d561a7c10e834102e6483c0cd80d501a60194373938d270a235c9c782e70cc22dd470a863d233e4a46948822aa71f2c4c9978a3f04a637e29c6c0b303621aac34f821d06824e229c5c0b303621aac34f821d068206cc03286e9264e380c75d80e5029e01cc3988843270a2d629c4c6e916b14e163bb875d033601940a781430aba070a47cc74910861f32059c0b302e6483c0d880650dde1bac6d88dc301ca0aa49c2839126fe0dfc47c93879b6206c46e1837f0366374c9c0819b243a09bc9978db904a62e229c2c1b31ba64e040d88dc3055236c4072819b01a601949c180bb0e8621a439b93852606359a923d2470e854e160d98dd3270206c46e182a91b6203940cd806501a64e0c05d874310d21cac0c48d93007605540395383811202146dc93731acd4e0622e8dc8816706c40698065065a4c9c70180e5029e01cc395872d10d221ac3a187570e724e04059829d054639ec730932f26e609bc04b8d7ea70306c4701814f03663aec0cd806527023684080814109b63ac29c0c1b11c0603940d98ebb033601940c48d7f010a02ec22c845308ba4c14759537f9cf60cb46de537d833e1bbc374808f030e042c0cc80f301fe0a8c0e88089027e1d5c3ae886910861dc43a4878b038602ec116857f0dd2023c0c38025089a191c06c8579056a484c77b537b85664cc2929c0190176494c3874799903e1e6292dc6e71c3a396c048925aa6f34de46f9428183b20a029bcc3431ce51f8e42c87e2a6ef0abc71e53758fa21fc29b9c08d0dce0a141345371856a4dbe33c8660a5874b0c05d536d8e8a02ea92ac0bb24aa05e28ded1bd08f94dae05d8483237b46f43a1536981ca37da9b3c1011b6d4d9672d83431cf54d8e0489342a6c31f5c1c242818dce0244140826aa693052c9a44e11a5ee07026e8ce111ba14d7e03280dd012e01d49aed2f50e754d6e083813e84af0d0c12b535983620acc1bb53578112095a9aac10b03314d4e157826ca6871b9c9a153298d561a7c9948166a6a31d2c39f80bb08a6116422e93051c151f1643687c4a69f0194072819f038204fc9a6d2970ee94d2e906810b2646364c9a4c1551b614d1e3cc9345903e1cfa3ebc85f0fad4d0e0ef82b704d94d0640f8718a67f0fac388c0bb0e2201d2708ce111b62056c6964e1182a6054469a4dd19ba238440a78d5ca3e319f433047258e4a20423e1d1f10f85217e430885ea67b1d2c05d480f90da203a99dc2fb0631474e1be91c5a67647123c8c79123a60b4299dc6e726760d6c615533b8dce2dca394c3810e521f0a907d20f23894ce68fe8316a66f0e445c2532d89261a22995c6670cb9483e355869f26563784999920f067a090473b532ba65a4caa99ac2fb062d4cb699683291bc24ccc749532f811e1b9c9975333a64a4cc60d8837aa65f09ac134803101a64832996c3590dce4cb41ad8c2b0dde1bac1c7532d86b24cae355869f0dce0cec5b95329a6260cea993c039007635fc0c48da0a64b0b0415992aca41f06c437786eb058a4ab4160920ea647053c0a58d94a6431b9c1608467263f19dc330531d8ea221ac39652ab9bba183c6f545778aee34c2951c10725dd49c616286ef0dd64aac9519270a6371b9c988531988ce036298bc29b053a38f2951c2c5255a1bbc3758395262d49e60338e711cca4a8c0d69278a62f0dcc11b920aa62b117472553138216490a6cccd99029236d2988c6650be61982946c6e70cba1994333844d25194c3e705819f1b954b869708daf033a36c2986cdf9033e36e2985c2590176494c3c952f990d21e4296ed2f925ba35d2984c59109d54c1e0a78072a4db024415c86e704d209b413781c924d94c16969930380720262980d29124414bfe42c8788a5fb36e46ce8d3f25f7)) (q (ReplayFast.packedGroup 6 0x29062a08bbc91af136c97740b3836e035406986e711ae19840578e1911ae06dc06a86e701a6198405786eb0dde0e4471692e526c64e8405992810336019437486ed27524e8c6f98e7326f229045be8b850526487490b84131de210d477453a3816606dc9b19281033601949d153a9816606dc9b192810336019475e93a3a43a1b9c31f8c2aa5cb0b2c97282cb171206dc9b182531cbd38b637586ef036e035437380d311ae19840578391185a38661bf8e9291af06dc9b18e2d11ae02bc9d08e18a703053c9ad5287a50e3b7422b8ee89c334e8c33381b726c64e0470c53a7812a06529c0c065007a01cc39788590f560b4c71482711cc138660db93630166066c0328ea7274e36d47128dd91c320d0c9c053a7847a06da9d2c74301754e8e0a78dc094830dfc1a18a409c5b06dc7168667016606dc9b192810336019446b80af274202ec3a188690f4e38a474953a1a70e0a7c73048d791ae06da9cfd2811bba4e760e89224a48b034c06386e703920744922539b86862eda9ccc2e704d14e5e9cb82ab055a39129cbce5905523af29cac37f18254e462ed92b0a44b4894113534f802a05ea9a2c6e726dd06de0db8dc091f323e405d51d5a3aa08aa982c0d50dce034c9b751d5a3aa0b5a0dbc1b71c0149161368df890af21b442b8694a43f4d143c647ad8dd24e241ad8bc083af1ba460941b783ae06dc3d68e429c43053c9a747ad836a053c07280651c4249143ba877710b2210c397875b0f121d243d68073029e066c03280050282053c90f8e8b09b63a0290fc007000603940cd80d501a60194373829d05ae02ec11386670c86198490f5245829e03940cd81c09c4306d40a780e50166066c0328de11d4e041c9228e2126ce1cac43487570282136c74c524581663784043814f01ca066c03282811cbe070492282a30eee02ec421845308b2117439e93051d394d9e0329366836f075c0a780b3036e4e449c78de2a723066c0db9391029e0394154875ea72306dc05981d7029e376c9c7c107269d06de05981b7271e4e447225393a5ea1eaa9c8d3911ae602cc6ed81d7029e03940cd80d3018e019437381c127021ddc1b28343108638f43d6826926e609bc1688e3ea72302cc6ed808703ae053c072819b01a6031c03286e703824e043bb8343108638f439e826904de4d229c0c107010e4e040bc538f865a3a4a0ebc37d03ae390c059832906e60cb46f18107036e053c072819b00ca1ba49c881c30eea2164397875b271e0504267857327263adc2c88eb909aa3ac29c9c3eb1d614e4637780b3032a0ca41b9832d1bc6041c0db814f03360194374857f0ae6133c0a0875710d21cac9c78eb107ce0fac757843d1d6d4e3e0a7938d81ca4e160328078a7031ba43b4876710b221ac3ad87730282070c9b4c4cf0afe15ca9b3c03d00e54d2601c8096a62b053c072829d0ebd4a662ec8664a4e739cc1408e3a83af075c37780b3032a01940a7819b24e64d6c3ab88690e561d74421878b029e03940cd80d501a60194373875f00e60a7415182ab000e00f492d822926e617643328e72a4e7053c07280b30336034c3af829d0546377c9b98ddc83af1bbc0598195029e03940cd80651bb6021c083935b0eae1d743ad88691086216439587490ed205e40bd81d71c9a10d421b8e4b1ca2391c1f5803f00e9075e043819b0d561a7c2a18e57036a0d0472291d306ba104c05d40b38336035406980c70dd21aac34f86e7036206cc0598dc103ae4a641a093691c8a395c6fb921324e638f4997826d04de00d42178e4d01164c541bf93891c7e4e149b988431ae61cf404b5315829e484c9b481c1269e1ddc9b388431b361cf40c492a5812e35ca94ccdc103664d8c98a89291c5a4a62494c69f0dd61aa40448085011637e46ba8e671cca10d426d84ef0b3e39ac2c38928a5334c549b181d71b8206cc0d8819b00ca4a647308df901ca053c9c080bb0e8e4d2442c800525494e069b18df901aa034c34f86eb0dce1aa4156829f1ce6396c330867d0b3e39ac2778e650b0e136c65b53499b824d8c6fc814f01ca491a94ccdc125324ace0a78e00a5334acc0eb8dc10362066c0329349000a4c9c09f82a525314ace03880e5258203749598dfca69301c49c0934903624e049c3819b2717019490c5387854a0a6c73d5381a62a37040b9920f036606c40cd80d501a6019434f86eb0dce1aa49c092b3248e02ec15282a704aa380c75e86610cfa167c75b84ef1d622eb62c384db1759491e0329246a70735b40c48d94a56705cc90780d501a61b9c07280e91c1e35b421a92b31c154e060b9920f0336019406e938104a248629c0c0dd262a075c6e081b10336019404b873b0e722164435875b0e8a050c05d84db054a3ac298ac1b31d4d075e0d98ea71b8202cc0d8819b01aa034c06380650dd21b9c0eb93691c8a37dc0a79315242649cc71e932f04da09bc01a842f1c9a022c9c0886b0e72025c6b993731c7e0dfc14f921ca7031d143b980bb260f0d840e052738166484c98a8dc11bee053c0d88e4526d2066c0328089054a4862909c039007635cc0c48d9a83af075c716c46111ae484a0ebcdc1036201940eb87e710d21cac939803d1c5a4c1c7014e2da4e600f40eb87e710d21cac9b18dc100ca38b46fc930781ca4c1a9a8c2ad1ce538b60eb87eb10b21d1c0cd80891c59) (q (ReplayFast.packedGroup 6 0x96c766922d25ae15f416184cf07be176432d86670cee3a1c7148e0ea6e3391c1528087034e019405d874710b21fac3a2886b0f261d9c3a18869100214ec12d8ecd25ad4da629d86e726d23ba42369370a6d3391c1528087034e019405d874710b21fac3a2886b0f261d9c3a18869100214ec05986e904b63b3491692d70afa15e415a84cf1de20f5c2c88ef387da3bca96bc0b300ca1ba4373922d0afa15e426783d707be0fb42ec866525773bc42c88ef2a45b11942368ef09d9b019437483eb07ae4da423e4e47834e14ec04386e90dce4aec0498469085e00d41d28e4726864f4c136826b055e09bc7668edd1d023b0422a803f25a64b5ca124ecd88be1144766922d275200fc9ae809aa68705cc3778e6508a239ac736c4350329391e37480b308d215f426780930dce10bc1d28397006a0d640328e6d26864f4c1369397055e02ec3a1874710d2216439587eb2752391ca138e4a9c8f01941eb83df07ce176c7234e6d8dd202cc23485790afe024c373842f074a0e5c0328e651cc639b41f387e70fd621a442c88010e8e11f405d8e6b05324f7c9a852bb8a76503494392bb055a069c29d808700ca02ec3a1874710d2216440087eb28364d8c7338e6528474d8c03286e9073e39b423282411cd6396c33483eb09064da41eb4e6d81660194374857d0af2133c1eb83ed07d639b2a0dd2bb0a76506ca1194298a823b42a13c0910e8e21643c4874310d21e9c15680650dce3a04a12826f04d60724112832d1b91509615682d106fe3822a11c2ad010e069c03280bb0e8e21643c494211c9a4b64115832d1b955086043806501761d1c42c87eb01661ba41cf92a5283a035c2be8579099e0f5c1f683eb283f394c2c88e50a83b02443a2886b0e1e1d0c434877b0e56021c03286e704d209b41378021006207240ec8e17007a006403981f70206051c18a81351b354a961cf809100ca02ec3a388590fd602cc37486e70bb60f7c267857d01ae09b40e492249ae30244043806501761b9c157828126e609a4136826f039235c43a188690e6e021c9a48d849ae3021c03280bb0e8621a439b8d71007a4a949ffc06527fd35c63a188690e6e021c9a48d70a8370ab404381a700ca02ec3a388590fd6399c71e8e65283302cc03286e9073e176c1ef93e5099e39ac232857ca57714eca0683590d561a7c7398ee901224d0c72c92bb08260d046ea91d3020e0cb47108e14a57739cc048934306b24e5c0d3808700ca02ec3a1874710d2216439587eb1b223b7271dc4cf25dd364605986e9073e36441f683eb1de63bc423285910af1364604880b300ca1ba437383d700ee133c01c803d0afa364471d80d7257549ce3a388590f1239cc04893431cb20d649cb806524e6072c112832d1ba95036373846d281a505e15f88baa81b5024a07941328195056196875ea82750447688e65089e4f3c76a541188ae114473393cf1dc1503e14f82a91c7d503623681a7010e019437380bb0e8e21643f58789281a399495ad2b505764a6295ac0650dce392c732809105764ad2a06c6e9016611b42be84cf0af20194373940b073e0f7c1eb85d907da0fac33282bb1cdb39ac2c88e6ca817399c9e78e30a81311b4a03c6e726e150160839403865a4bba29dc53b1d4d4ffe2ed9224a78b4f1404381a706864ffa9e2c0dd01d24f129ffcef7054e3b6422f806501761d0c434873727fe3a2ca008eed086a4fec6c754018dd61bb423886690d122f829ffcef71db2117c153806501761d1c42c878904823bdc1538ed900ca395c0e885db045a0cb46e953fd8bb62f5a9b9c2af26e54fee13993488c9b19a432693f987d64fdc31e847ea7ef0fac03283dd0aba11f29fad3d91c1d4fce194837aa7b3024c37486e727b14fc61d293ef81e6112a9ecc46301f64f6421753a980ca3b749d48ecc8e2b176c38a47cd81ca382a1b4c74910861f3477482a703520d0c1b493ef1d060dfc70553ef84823ba4353869f0bd24fb696c8bdaa7d7019491053e9a5ea1e529efc09308d61ba4373842f00524f7c33053e5889e01941cf93e4a7cf01949f2c3eb07b14f8e91087850e364f8643485d90f4e4f7432e4e3980ca1b9c9a1826d1cae076415493b71c714f6e37486e727b54906059837b06523a0c2f3829b1c9a07449208e0a85c3484417053df81264f529eec66705ad4b0e9618096a7b7024c217849727b300a406c53d788ce1b9c98f53d5892e03629e9c0910dce0aec13680350dd211ac21753d18bb248929e7c4670dce0aec98f4e3180ca1b9c7058e671dc203940489343057609b41f58e4d03b20aa471893b7817600f49db53cd8dce1984740867d1da94f2e77b84db1ba94f26354869f09de1ba46dc8e71278f136c65753c59b1e10d477640b381664f0e0728e00a7830d0c0bf53bfa6c6397a9dec74d01754eae6e985431b953af69a88e61054e3af2757c42f27560e9475753bb8dd22f041a18db91ce2136c2b153b981764ede3a188690e5601da9dac3eb029601d29d9c14b028106de032814f028102ce0db824101654ec626d8dcaa75f483c9558df2a75b183c20e5351854a4d429d5c74310d21cac03293a9807e0f9c03b536b8b0e4daa9d1c86925cb200423f5217a5ea201212dc2a50686005400b817f082a096a059c0b31ced38b626d8bb48e2b019438a4e1986862e22059c0b31c01) (ReplayFast.packedGroup 6 0x1984332837d0cce176433b91bd1d0e0f7c3d8c7f105ae1f443d851bd872e0e7ca108ee09d733adc2c88eb88e9b14ec37480b30e7215f4267808700ca1d3405d87430e8e21a442c872b0fd64dc41eb474d9c8e067498d82c11c0505d68e186e90a7602cc39c85790afe15f42678e47010e019422883eb237a4d8c8e98eab015e398473d82a70cd2120c40587d10e9a02ec0ba9400a3a70afc95d51bd87d611448e186e90a7602cc39c85790afe15f42678e47010e01949fa8eab1ae2474c0ba91bd0175474e34f86a70bd2474a9fac3eb08a2019495d829905820aec7308e4503a24fd41eb8397073e508475953f58dce1f9c3f78869103e20043c68483044e199c2ec865aa38709048e153f382e64b82984d3630dd215e42be869f0d524c2473552bb88a21b9c33086650cce17649f951c38e72391c29d808701660194a038eab08be470ca0c92d30fd621643a380bb033a4aec7058e0326070acc9fa52bb8e72501c755845f010e02cc8e1941900ca14ec96987eb10b21d1c05d8175033a1f9c434873708224ff498192baa5a7117c37480b30afa133c2bc806525a60e5c1cf942125b250941ee54218dd21b9ca0fc093085d506614c82a705564e5c71e8e51012203ec908d21101b14b4e22f86e9016615f4267857900ca0f5c1ef83ed0bb6507a8e1c739280e3aac22f86e90a7602cc2bc857f010e01941f591c3237a4b4c2ed9419054e02ec0ce8df6a5a7019439c853b0dd202cc2bc857f280e3aac1f591bd08be1a7c35385e9010e4b4c5ed54198dd21b9c96c85db012610bc71e803526a54fce1ee91bf090546f622f91bca3870fac39c94071d56117c374853b016615e42bf857d099e01941cf91c2a7db200423e52d382ea02ec1558e428e733a6429d84651d42391c29d846d08d24b4c39c80af0a823aca969c2410e7314ec39c846925a63a7429d846d0d3e1a9c2f48eab0dce183c5eb85db1c854b4e723853b08da3aac39c82a708d2113406b8087016601940ba80bb0e8e21643f587891c8607442ed93e5045a4fcc75947398a7611b4723873925a64d8c0578e60a5a714ec23684650dd61bb439c868907d63aac234844d01ae032c0b986a70d3e1b9c2f48ce104d209bc6b9817523a72f6c2ed94011c7d35ce6b8808700ca50847418669243535c615082ab1c7d338603280711cb638f42ed8ce08e734efc29d846d1d5611a4232844d010e0194353869f0bd21ce49f68d731ae24dcc71e82ab28324c3438f4d719ae206746b64d738dda025422347398a761134043817523a61ce46b893731cbd35c629d846d1d5611346ba8d711ae5474e29d846d1d5611a42268e671c9a35c61558d708e7300e41cf80990e761ce442c886b0fd6200c7664e478a7602cc355869f0dce0d6472380db01ca039c06e80e91bfa4aec1a18d6d011a474ca17941725a6382c6fb9407068236c470a9431865a183c587542f88ca3b528e9ce4701ca03740748d6d011a039c6fe92bb0686036c05991d3282e4ff421a8e0ea82f01bc15880d8a3a714ec23491d2a7fb1a9c34f86e7280e17a47058e151bee183c9fe52bb9bf24dcc6b64d8b9b164dcc73551d39c8e03a429d84650a823b82723d1d31c8e4aea9d3c6e708aa505c76e52bb81261ba4373853b08d210bc1d28ec1072e05cc3779257007e01941f880770e5a21ac3f085570779495e9d392d29c8f4aec29d91d308d2391c15286e708be114492b9417266f024c37486e708d210bc1d28397266e10d4a174ec987da0f9c764542f8dde05cc0ca5337810e01947288ec503a200fc1f380770e5621a43858019020e373a92bc0b3010e05cc377925703294aee374853b0166474c23485790afe15f426780930dce10bc1d283971c8e0a940d3808700ca02ec3a1874710d2216439b88010fd64aec760803f266e392c9f78e8128524b4c139809aa8530fc423e53ef81261ba4373842f074a00a437682b127b24fbc06c5337a3a6024c37486e70a7611a421783a5016615e41cb857d099e391c1528087034e019405d874310d220043a388590fd64aec97bd4051b914aee0328ecd07ae0fb41f38ec90b223b128e9c53b25763b8c768853b1c8e4aec77186e9016611342bc834308b6113c20991d3250e0afc97b51d38dce11341ac86ab0d3e474ca038dd51cb20cb41a08b0ea3a70d6437786ab0d3e1bac373834123a64cda9ebc37f17094bde373866109263b52771c6e9016611342bc857f034e019422b8451250e5094770859127ae382c77182b502b63a0c1bf807925ee071a95dd2bb285150b63739416a8570ac49a253d180ca4f42a02c1a7010e50129b4c46d1db94aee72382a5010e069c03280bb0e8e21643f5874510d60d0c29d80b30dd2150495d857d0af2133ca12936907ad50961f683eb1dc6164477053698ece021c00a8178a577391c1528087034e019405d92bb0a824da43a18869100214ec2328ee107d60904741941b8cd211fa9cec06526e3002403b5369a576391c1528087034e01942a08e4d25af4b649ce52bb8a761b9c96b92bb1dd211b4a0b52bb9c8e0a9404381a700ca02ec3a388590fd61d1443587930ece14ec05986e904b64dc406b82bf0afa15e426783d707da0fac95d52d7a6d23a7472382a5010e069c03280bb0e8e21643f5874510d61e4c3b3874310d220043d3824f06b214ec05986e90dce)))) (q (q (ReplayFast.packedGroup 6 0x475412d4dd18ac63a8220dd29101750bb6151922084b7106c12d8eb702ea0bb42b18eb11d564bdc72245638dce0ad48f842ed8836096c75b8e4502ea1ba4353869f08ce4ff4758425b883605d4059825b089a0bb4a038563128705cc3779257250d158e374844d016615e40ba817308be4a1c77893d90862164424682af1d924de45c742ed889a158c8cf8ef708be0bb22b1c44d280d096e0d3841b010e019412d8563280e4e5c05d874710b21fac4a192d31c96096c20d8563034e021c03280b302ea501c9cb80bb0e8621a43b886e90af215fc2be84cf00e21aac34f94051b9e16441a08db11ba21eb40e34e5382b6070a4a1c6e9016615f4267857900ca3bc476e85911de648422b1c1750dd21a9c34f846508da48b4a1793bb1ca1096e20d817501661ba412d85631ca203ec5e08943128a03641a193768ac7069c043806504b6501c9cb80bb02ea02cc37486a70d3e17a417692a30e8a21ac3b381a702ea021ca0c927284b7106c8e19397269e069c043806501761d24421881d02ea1ba4353869f0bd2096c72b8e5106d3158c67184d107a6394c2038c5084b705d437492a3034e021c03280bb0e8a21ac3fc87930ece05d477b8ef124e6118c1b4825b082d470e06b81a70836021c032846b08ce3b847768e511daa0aa405d874710b21fac6b6cbbb2552373a5ddc6e70e71106e5dd841b1c8a35b40ba91c3280e3aac75892f78dd21a9c34f93baa38705d4043846d08d23ac47558eb30bb60e7c8e193e4a59b1fa4766c86b0ff1106e20d8bbb889a114422a94071db9106e6b6841b280e4e5c5dd4d8581220abc06c4bbb8dd202cc2be84cf280e021c0d3806501761d1c42c87eb0e2a4bdc725471580ca0fac908441b834e35b4043806508da11a49cb80bb0e861d1c434885910021fac20d8e4b1c9a0e7c766441b810e069c03280bb0e8a21ac3fc874310d21cdc23480d7019605d4373871507d64da4768841b082e183c0048d848e2b021c0d3806501761d1443587f90e8621a4395869f08da1a9c2f4846902ea1c54768939d082d1c5604381a700ca02ec3a2886b0ece05d43748715068605fc5dd81070bb6375238ac087034e019405d871524e535b66b68eb1259a35b40ba80b3280e0bb2a0cc34302f90bb637486a70d3e1b9c76e85e919c62f0467489430c7a0d0c6758e65055e0bb29cdc06501761d0c434872b00ee001c91242ed8dce024413482ed01b14b366b68eb11ada05d403292cd269d4e661a18bc0a69f035c06581750dd21a9c34f86e71dba17a45e08ce919c60d0c31e8e65273233aa966c1a7089a035c06580870dce11ac7688e4b055202ec3a1874510d221ac39b87670f261fe420b800904b63616732937304d23614137809a9adb05d437486a70d3e35b4a0385e9259a39149518eaaa59b35b4a03939708a2021c03281a7017611441f594070e8e21643f5874510d61fe43b3874310d220040d381750dd21b9c9cd934f012610bc1cb847f259a4f9a9a7c3eb08a205d4043934f27ce4b642ed841d1cae37dc31e92a0a73711c4375859f02ea1ba477b8e1524e6161c9cd534f82ea021c9a7521187ae0f741cb839f28424b647744d6d82ea1ba4353869f1ada391490893fd9d564eee2f492a38bb6338a908c0d708a205d404386e708d63acc1cf91c30e724f928e1c7e91d8b21ac3fc84169adb0fac228808700ca069c6b6939701763b1404381a700ca02ec3a48843103a035c06581750dce4eec9e58e3904da136c0e493ff1b6d3b163a388590fd61d144358767034e0fac2288175010e01949a783d69c8f01943a2874710d621643b387eb0a760f5a6b6c46b034e1144238808700ca1bb46b680bb054a0aa471e9373088d35b623580d708a21b9c3a2874710d621643b387eb0a764f9c39cc5d90cf2197229dc1a702ea021c00a839f02fe0d0ca054175816614ec723817501b6039407380dd01d2380c6fe8d6d056602347078465242105d637387391d8a05d48e182bd117602ba0bacec5254605d4059873902e61bbc76a80fb27fa505a95dc0b32575500606c93fd811a06529edceab24cb0b040599264a6e31d5c4349250a5471ce4762942d254602bc8e152a38e7214ec37480b30afa05d4762942d1d5611549b184cf010e0ac48e1837b06524fcc7328dc9054e4a8a762c0b31d8a470c95692bb8d561a7c8eac2b323a70cf41bd51c382ea391c75851bd81764a4c0a04ec582ea1ce4a038ec51d020a747254ec59c8e1ce4a0381751d623ae605980650dce0b041bb837b0cc219941be83290cce176474091d51c950f6e046844682eb14ec37480b30e7215f426785791c8e021c03291c302ea0f6ca168eab015e117c73d8eb91c060a841f6819d02b61d3605d87430e8e21a442c872b0fd601d400483d687b705d48e187391c8e14ec043806507b63aac22f92d31ae21fac42c8747017606749568e0287b705d48e186e90a7602cc39c85791c8e1b9c3f8874d08ae0f6c1f683e7284a3ae4049842f05820e9433093db1d890f6e39c91c302ea1fc43a684570a761ba4059857d099e391c0b986ef07b60b0475b87b19cda3aca1edc7f10166019437386610cca199c2ec86771d6e3a1c8de837707b60df43d847f18dce0a6433086771ca20a74743474d82ea470c29d86e901661ce42be84cf0af2391c03286e70e9a0fb475c82c106ee) (q (ReplayFast.packedGroup 6 0x1d6c0a28d711d4e10749d84d719c723a2a301ce711cce36e41cf927909b61d849ba83d685b311ac06b83eb04b6021c03286e71c1211ac05b936304b605d404380651cc2396c733829f073e24fa05bc3eb08e2096c0ba86eb0dda02dc344846f05b2069c7558ce10cd2180c73d4ce18dd233aa301c0651c7e38942ed871a85b3096c05b92ad04b602dc23782d907d6096c23781750c063bcc7224603810e4e6c2ed8eaa88df35c475542d98dda1bbc12d86e701ae032c0b9847107d602dc301826904da076414b826f010e019405d87430e8e21a442c872b10021fac16c8ce108de35cc6c88ee899c30fac21b847f0cd24ea2301c69f0d4e17a437586ed0d12338473942d99c7e496c74781cb27fd02de06b83eb04b602cc03286e708da0b6405b81a923e2395c745837706f60df4194860327c639c2301c0d701961b9c1368269039209bc93442d988da035c12d808701660194301837b06520b6472b8e8b053a02ec9808e3085b3096c16c824f1c1e4c5c1518e3e9c1f0b6405980d70c060dec194837706fa11ac1f5825b010e019405d874710b21fac3c48e0f083a4fac726441d810e019405d874710b21fac3a2886b0ff205d41cf93e5083a1764946825325ed383e0328e83073e391a16cc0d70166180c1bb837d08d6032c1f5825b010e01943738e0f04da09a40ec826f1c623b1414e8e4d1c2e00f403b872b0e5e21a442c87e70f564f9416c85d926553b1606b825b00ca3a0c92d839f007a01dc39588690fce391e1eb8e3989b636f2718c6e701ae032c1f580b306ee0df4707826904de019405d874710b21e2490e8e258166035c1bd8329019649dc71f4e0f80ca1b9c72d8e3d053a02ec9cd93e10e85180e23680d701960fac0ba80870dd21b9c3018e571d760aa471c939b1ce217641a1865d1153181c5c7460388d6035c06583eb04b6021c03286e71c1e22a413681d909b2391473d8e25053a4eda26cc63b07d611c412d8175010e019437486e7281e38c405d839f0e8a3b24723886b0bb2136426887f90cba10742d58613106e3144437860310b61b646764e0f88d6035c1f5825b010e01943738e09a70e02ec3a18ec910d21764400865d0cce11fa454c46b04b6021c0328e5b1cc20a7c05d8e4709b636e212dc0b3058a096c15888a9089a2ef470493cd128538265de844d0562115c70493d90ac64a1a704d3ef1dc12ef62268451089e4fbc76848a9a7e622a412d82b126c601bc162808702e602cc03286ef177a3b141bb837b06fa0ca470493cd1d56475415380bb0e8e21643ad8e0f01f650028eacdf91b72053c9c74e09810e01947328dd1054e02ec3a388590eb63822707c0651c1e4e046e74ec5977a096c9b181751cca3bcc7584dd19dba37062338ed4977b22a412d82b102ea021c05986e9177a0dec1948dc11ba23aac90881071d8a3a9c2be9309099e0a9c9774dc1977a096c05982b106f60ca4454936302ea021c0328dc11d5648447628ea708ca11a47358ee1054e4752762c69f0d52156c2778ec4a423096c05982b111524d8c0ba808700ca373c6dc93d9054e372c8eac0bb269e3b343a24ec58dd24f1a6e0c0870dd21a7c37386a908da119c72f84ef1cd6373c97b810709b632b412a92ee977b22a412d82b126c605d404380b300ca2ef49a28dc09cbf11b42338eec977b22a412d82b126c605d404380b300ca2ef46e0cebd01761d1443587f91b82398475b8eab27b24d3c7594dc1810e019405d81750dd24e643a2886b0ff222a412d82b126c605d404380b31cd64f64654d2731ccd2ef6043846b08ce3b8475b8e6b073e0a9449fc0bb1d8a1d12454d3f3177a4aa412d80b305620dec194837719524d8c0ba86e90dce370475592f70cc20b84175893f04a622a25decca904b6397ca168eb126c605d405986e90dce3b749f78e6506862ef4757c60f1da1397e654825b26c605d404380b300ca0fac72f8eaf1d7a02ec3a2886b0ff247547308eab269e4fbc75951d58e8e21643f5874510d61fe43b3825b26c605d404380b300ca1ba48ea857d099e4fbc1eb9211002a4f028eac175010e3bdc73893c5269e3b9a757d42b04b5397e654825b26c605d404380650dd21b9c72f8ebd01761d1443587f923aa3984755934f1d66024c75751d58e92210c40e825b26c605d49484e5f84b60ac49a28ca999523a62704cdc9270238226e0c08700ca397c15380bb0e8e21643ad8dc125664d6a654d1d504b602cc158837b06520ddc1be93f302ea021c03286e907d632a475592951d4e11a495482a701761d0c3a2874710d221ac42c87710ff21fac3ad8145099e15cc2bf934f1c16372c0a781c6a69f0e7c9d6414587ae00541cf81451b954aa69df825aa52b05d434f86a90ab613bc94a86e9195d32a62368ea704b611b49f9936302ea021c03286e90dce32a495480bb25ee095467452f78dd22f02954c46b27e601943a388590eb64aa47058dcb029e041c26d8140a5531d1443587f902ea021c9394ca98d521a7c27784710dd6167c3748df91b72161c26d8ca8a5231ba45e085610686161c6fc5273873e105a92bc17f000a01da908c74710b21fac3a1886910024d8c93994231ccd16062c08560a3e3069c0d48ebaa3ab096c9b18e5f1d26470e0ba8ef38dd24e62764c74710b21fac3a2886b0ece4f949f3853b1d65096e05986ab0d3e) (ReplayFast.packedGroup 6 0x397a3d8c0b701661ba43738de90e3e39923d6c0b701661ba43738ddb0e3e38f23b3c0b701661ba43738deb1cce1c7e95381868c0706ac0d78dd2883b022c1f580650dce0b6405d85d90e861974434866725c90b66032808b0e3e4f9205bd3c3016d096e42987dd0fb60e120bec3b918f905160748ea0816f096c05b92ad028a02dc373844d05824c420bac37f16f902de0a28175016e0b620bac17d028a02cc3b3841d00de0afc9ef81751d62115c75941758dce113433080b302ea1ba41a188e127a910763018eb104b61072301c7670c0605f40a281730dde115c3d8814508ba115c05b825b02ea0d0c3d693371dc51eb612786ef0dd21bb477384350526363c1398a488ecf05f40a2844d016e05d437486ab0d3e3adca1683431ca2373c1968341160d180e0a2844d016e096c0598e870c060afc9e693df08ae3a0a301c25b1cf610760ba86ef0d561a7c37583910682075e3d681d682fb051405b817d05b33aac22f894282fb05140be8e65268650420bed3d32825051612d8145255a051412d9264828b0b6412d8175010e01942f8814526c64e8405d874510d61d9c20e817d1d6217c43f8417d883a05f405b85f1010e019416c825b028a4d8c9d080bb0e8a21ac3fc874310d21cdc0ba86031d6e3aac9a78eb3086a4fec6bf4603883a17c4043806505b2096c0a293632742180a20ec14526c6399420e814526c639842f882d904b64e840ba80b30dde1bac45487ad0722075a454d363010e1ba419493c91b7215f40838e3a883b05149b180b71cd617c4043806505b2096c9d080bb0e8a21ac3fc817508c632a20bec0b70be2021c03282d904b605149b193a101761d1443587670dce0afc20e88a902fa3ada454c1750fe3021ca0c441d857e4d8c3738e6b02fb119c45d414582fa05148e18eb082ff4bcc72c414582fa3ac40be8e4b02fa17c40438065028a4e5c05d825b02fe509c76e417f85b2096c0ba86ef0dd21bac1c893951bf105f62f8808700ca05149cb80bb0e8e21643c4874510d61d9c0bf817d068639149c88eaa82fb05d4043817c86d309ac137921a82ff05d405b814502fe1a7c35385e90be2021c032939701761d24421881d0e8e21643f586e9083a396471e87f125a60da472b47f181ae118ca0e839f1c9910760a285f1272e1a7c35385e902ea1ba49518175016e05fc043806501761d1443587f90e8621a439593a9086249cc774417f8d3e1a9c2f486e91ca24a8c7784145816e17c412d80870dce05fc6e08145270e10743f88e4503a24f4429d47f1810e0194301c0bb0e8a21ac3b381752831107605b85f1010e019412d8145270e02ec3a388590f121d0c43487a702fe370416c81750dce394475b81d124424f44194865b0f5a4f720a2c5f102fe3ac405b85f102fe370416c808700ca0a7c05d874710b21e240a2417f82fe107412d938702ea021c03280bb0e8a21ac3b3860328323912301c74710b21e2423380650dce4ac42ec853b8cee196a20ec25b016e05d437786e90d561a7c3758eb706860ce41c687ad16f905fe16c80b704b605d40438065083a119c9e787f11cc2069c05d817f0e8a0f9c4358e630ece1fe4218853b082e502a20ec2d9016e1b9c7288e6b1d6e0aa404882bb04da09a40d381c904de180a16cc25b05b24ab416c80b704b64c8474342d984b63a0412d88a902ea10749b182d89153096c05b8e870dce119c45482bf263d22a612d8e7b034e021c032940f01761d14435876704b639ec0d380b71d0e05d404393cf26ca05f205bc25b016e113405c845108aa3b749d38eb9171e1154228844f1dba11340ba86e90dce3ac47688093085e4f4c9a183a506863b041f888a8971f114422a8edd0dce113433082bb1cca196c0ba86e91d620d0c5df84730bf22e3a301c08700ca02ec3a388590f1205d490e822506521eb205bc0b71d3117c60d381a51b85051673286e7256902de238825b02ea1ba4353869f0dd61bb40a28689016e02bc75585e909b24a8c71f40b788e2096c37586ed028a1a240ba80b726c60b6426c8eaa816f11c412d86eb0dda051434480b702ea021c03293970be202ec0d38eab09b239ea2f8c4710dd61bb434480b30dd21d1c42c87eb0e2a133c2be841d279613663348ce0883b1a7c35385e90dd238fc9518e8e828b02dc1f581750dd21b9c0a282c10cc219942f88c50828b02dca1680b30dd205140d391f10afa15e4267857f27e905161f5825b010e01940a2938701761d0c3a2874710d221ac42c872b0ece1fac3c4841d06863914910807700f200241eb813d1b85051612d814509b2503c14e8e4489b3051405b83eb010e019437380bb02fe4f4c15d92991d9105fe043806501761d1c42c87890e8a21ac3b3874310d21e9c39581750dce38f4730939b00ee176400280070cb605fc112866706b60b5a0a2c25b1cf6396c9e982bb281a136474540b788e2096c0ba86e90dd61bb437380b726c60514057868905b2180c0d391f11d56398423486691d66183c672460382ea096c05b9363028a02bc16c8ebd07d6021c03280bb0e8621a4400941b1d5510760ba808700ca495a16cc6e926ca2f020a2c46d251211ac23680b726c6035c1f5825b02ea02cc03286e90d3e1b9c35482d906ee0dec1be832909de180c0a2829b1ae232b412a8baa828b0fac12d808700ca02ec3a388590fd6))) (q (ReplayFast.packedGroup 6 0x2df45d584eb055e164428e8519028a4d2c6c589d107d650943078e6a9b1702cc9a580b7241e01946ea8e731cb23854196937c96fb4a1c05b80651be6376c6f58dc10bb60e7c14083df1bb21fbc0e5881f0f1a089a38ac69f0e721a9c2f493970b0202dc05980650dd21b9c3018715012610bc0198397074a48346f38df3259e0f9c22f83d912b61fac42c8747017603740a284351ad11c5634f87390d4e17a49cb8581016e483c05986ab0d524a1c38a8b7d17560d0427782af11520224704860f25b23b9c6c58dca9c131ba404780b3030e03fc3018dd52796396419692ef1ba3039470a4b7d8d3e1a9c2f480b7016637b46f98ddb1b8203ec2ed8091055e256406c47158e724a1c05b8603272e160490780b300ca1ba4355869f01d23744047818717560d0407f810b055e22a45be808901761d1c42c87eb0eb61c546b984db250537460749287016e37cc6ed8deb0bb60b625d5c6ef0dd22eaa6e0c0b7275d160612085809b2336e47108df88f6302dc90780b31bda37cc9ec92aa8b0302dc2c08d8f01ae032c90780b30dd21b9c3d88dd11bd2061c018826d1cca183c76893d91da9363e06b80cb016e483c05986e90dce119491684691bda3b840c3860f006209b473547b18d3e1ce435385e90b02035c05986a90f624f647788e511dda176c6e784ef1b17136c66247b1816e180c39c939701ae032c90780b30dd21aac34f86e70f62061c1a0803101fe042c1368d7f01ca22a470a860f1c1522a634f86a70bd2238445447b1889a035c06580b7241e1b9c6f98ddb1bd64aac045937304da35a40e480dd27fd160612085810f62180c39c93971b151ec606b80cb016e483c9b484691d5e1ec26c5c0e9089a035c06580b300ca1ba437387ad030e00c407f810b04da39947258dc91b4a0224196814b251d35fe22680b7241e01943b3808901761d1c42c875b1ae6183c7268dcb19c2369a6b9c0651baa36b46708e588ecf113406b80cb00ca01c43b38e3d1b72022c19680bb25264bf23d6c0b71bd1160639c8581048205fe06b86e701961ba40598187006209b408580ff016e483c355869f06821eb4234817f1adb06ac6ea8dcb0e1b183c6dc417fa6a203a422680b7241e019438688e1011202ec3a388590eb605fc03285db1baa36b4670c32d25f51c3634f86a70bd203a422682d91c9a1c346e547ad8d561a7c1a086a70bd2035c37380cb0dd202cc0c3803104da4d4407f83eb01d2113405b920f00ca180c5be87ad2792022405d874310d2200423f847d0b0e338431e8e1499c31ba46714b7d8d3e1a9c2f48ef71cae374c2ed870c8f5b4d441f580e9016e483c03287ad11c2022405d87430e8e21a442c88010fd611f49fc855d1baa500c72c48e19ce6176c71e47ad8d3e1a9c2f4935101d2019445480890f5922a671e8db90e1b0cb45b8458181d2113405b920f00ca37cc156870d26c64a0495584690c0637c405d87430e8e1d244348859108620043f5881d27f21602386c0b71be60ab41f580e9089a483c37486a70d3e17a46ed85db0e1a4aac234885319c51c3605b806526e61c346b44853816e37cc6ed85db0d3e1a9c2f482ad01d2113403286031be2256c3d6c0bb0e861d1c434885910021fac9fb4739816e02cc37786e9056a158c0a287391bc63adc0478187004a042c47080b71b86378c374808f0166061c0858da102964c9c032844d08d611b47598ebb1d620e7c4294739a80e1eb42b186e90d3e1aa42368b7d0e72397c4548dce96fb11b4301844d0196158c0a282b500ca1ec404482a501761d0c434872b16f91ce6236846b0f5a1ba434f86a90e723b9c6e588a989de4f1a39cc73926c611b4301844d01a2032c2b18145056a02cc03286e91152061c01880ff021622ec2ec93e505b21fb415288431ce236e46ce875d1953136c9d948bb8d561a7c19d823891531ce49b180b708da180c2268563028a0ad46ee82a508391ce605b846d0c0611ac22680cb0ac6051415a80b30dd21ce472687671bd63b9c154808911751ce62368603089a032c15a80b30dd21b9c4548187006209b439c82a5177b0aa471e47398ac6051415a86e70e7122a605b846d0c0611342b18145056a1b9c6ed82a90e731ce416c47ad8ac6051415a80b701661bbc37487ad1bc63adc0478187004a042c47080b71b86378c374808f0166061c0858da102964c9c9078065089a11ac2368eb31d7622a47584bab811e061c012810b11c3238406c47ad8ac605143d6940691af02ec9d187428f5b02dc236860308d6113406587ad054a02242b182b50166019437480bb0e861d1c43488590e561d6c5be88d71bda397c0c38dcf01fe042c5c7c4db276636aa5bec0b7016601943748de9030e37240858da5160f00ec4a1c14b00e5235e05b80b300ca1ba420e8deb1dce061c6e580ff0216136c9d98da69177061c6e580ff0ff30cb446b47ad8ac60ad405b80b30dde1ba43fc87ad26c639ac6ee8bbd011e061c08588bb282e23860798198917702dc6ee8db90dd2023c0598187021636740a5803b241e0194235846d0ece39c43d888a9882a214e1f584db00ea0f5c3f8d2590e55158e23385628e3f02dc05986e90dce378c730808f0e3d1eb6a0387f9056a032c235846d0f5a1ec43b3860305521fc23fcc0dd01d2362a3f8c08b089a0ad403280bb0e8e21643f5841d1ada) (q (ReplayFast.packedGroup 6 0x61c085875e82ff160403c940f01361b9c374809301661aac34f86a906d2061c1a08033085e05fc23184691b9e394477684ef065a136c5a84369a81e026c05b80651be6377c6ed92cf08be039c9cf836928420e946f383e727361c6c007822686d302dc6f9845f259e376c374869f0d4e17a42318469083a37b4429893c81371b9c05b80b300ca11ac9e9942100660e949068de71bbe37a46ed92811bba00fc1f380e700ee1cac43487430f0a02ec95884510bb214ec6f64079816e483c03c809b26c635b43888ed100f2026c9b18dc10dd2023c05981870216160438a935100ca022c1b4928701750da605b920f26c61c34032874310d21cac1b4860f160e36721b4c74310d21cac0328b071b59026e3a2858100f24e5c1b486e9011e02cc0c3810b0e2a1f9c03c93970b020da420d809b08b63aaa04dd32f01161ba404780b3030e042c07f871500ca02ec3a1874710d22164395875b1ae61ce404d92131b6e250c6cd409b8116019405d874710b21e243a188690f4e1cdc13780b7241e0b4c31e92250456001c0e5832d013636d41438d668e7301946de8d9f19c238fa20dc6e9011e02cc0c3810b01fe1d746c54369816e37cc6e08ddf1bd6376c045845b1176039c04880b7241e019437380bb0e8e21643c48daf065a106c112863d03920da2388c0790b0202dc907871126c61c543d88d6d1b821ba404780b3030e042c9a8928700ca22a439c8e671b96369c044803b029602ec3a188690e5601d41f594251b1e15e239cc6e9011e02cc0c380ff26a202dc907806501161c3405d874710b21d6c39c857d099e4d2c0a04739a6a2019404580bb0e8621a43b8872b016e483c38686e9011e02cc0c3810b08ca1ce430793231c2a24be1bf81c091533704374808f0166061c08580ff250e02dc90780651152022c05d874710b21d6c386892f0c1e4f2c9d98dac925f01946ce8ca91ce11c363868dd4915301947338dcb1b4e3b9c044814b09b646f23d8ce831cb6183c74747118e8a160403c93970f5a1ba404780b3030e042c07f80310d3e1c5494386a91afe1c442be857909d614642c8851d269627441f594251de2394404592a50eb91c4603c93970b021eb404787150dd202cc0c3803101fe042c6bf928700ca24bc05d874710b21d6c3d880790b024e5c3d6892f0dd2023c059818701fe1aac34f83410e2a4a1c38888a9265e09bc5be492f8d521a7c27786a70bd2022c7748dcb1dce4b6426d892e96fb1a7c35385e900ca382490e85db17b60d6c20d48a99d064dfc6de8d7101164bba388c7ad011e1c5437480b3030e00c407f810b1afe4a1c032871111522df404492d69aff1b9c06b826d1afd22ee0d08dd68f5b02dc6f0441d8122019437380d704da072491282270c061c6c1f58d8e80f31074a16858100f21eb404780b30e2a1ba40c3810b281e392c3a2875f9b921d7c6d24079883a50b420e80790e8a160438a86e9011e02cc0c3810b281e4c6c15d87110fcf39346e58da70ebf0cb40a5875e8e8b06ac0d08db08e2b03940738dfc8e230e7c22b808b281e1ba404780b3030e042c07f806501761d0c3a2874710d221ac42c872b0e1e1d6c3c487110e2a1ec66db8d9b25da4eca38ac6e9011e02cc0c3810b01fe01940e880190076364c19692208e231ba404780b3030e042c6ce8db90e2a38f203cc41d016e37aca16839f08ae160405b8ddf01ce02cc37786e90d561a7c3758ddb0e2215f42bc80791bde164428c8daf068237b41c88dd7065a0fac1bf8b1480f31ba4059857d099e02dc03283ed07ae1f9c434872b00f2056c6eb4711816e376c98d82bb1bba074422b808b053e039c03286e70c0602ec91287430bb221a432d88010cce19dc6f683eb08fd10762c080b300ca1ba437380cb01ae1134233846d028a180c38881870062042c1368767083a3b446e48da5011600ec0a59218883b160406b80cb0dd202cc38881870062034420e85e711751d9e9c393a11cb51ce60a280651b3a36e4735803b2769107606b86e701961ba405985810e22061c018826d021603fc236860308ce05142268065281e1d9c04480bb0e8621a43958739083a39346e587151b4d1ce60a28e511b9e36ac38ac14b25b510762268581281e11b43018467028a035c20e4711816e11b43018467028a113406b8ddf1bd637b46f4829f0839160605b920f0166019437486e70e7216046f18dc31d56023c0c393270066042c6d0814b0e2a0224153860f1d6610bc758844d08c611a40a28eb71d760fac0d687108e2b160438f82af1cc1160639c80b30dd21bb437385810e2a4d8c1588bab0f6237042388093085e4fc4a0b47158b0202dc05986e90dce1c546e88093085e37a401981869ba31c5439c93970b0202dc90780b30dd21eb40478187175603fc08582af1b163abc7338db903561d726c5c0651baa39cc72c81ab065a48ac6b9475d8dd2023c0598187021603fc05b920f00ca022c22d860f1c7a36746dc814b065a04fc3ae88430e9202ec0728df896fb180c374808f0166061c08580ff00ca39cc77b8d730112467c3ae88430e92374405d47158e724e5c2c080b70166019437486e70e2a15f42678b7d012610bc01a8033072e48346f98ddb259e117c1ef87ef103e1e349a980b700ca4ac46ee4b7d8b021ba405987150afa133c2bc8739272e02dc907869f0d52) (ReplayFast.packedGroup 6 0x1a7c37583910a7239347418e0b06fe0d046e5832d164514e605986ab0d3e0d0437586ef072215040eb422780d2089a26cc0910dde1bb4373925d04d111be03c86e71ac634fc69a860f06864f5a170c06d255d09463a480ba82eb01e43748d3f1a8634d42bb834302e90516081817881671b9c05980c701a6066c0a28de31bd6376c045806905524c149d78df305024dcc134845b1bb235a413780432586037c6eb414584a23a741709397028a0a049b9824b010e01e469e8d631a6a34e4693806908b6010c217c0df25890516355869f06820b840a2441b80f21bbc2bb8ef31a7e4dcc0ca42eb8a4e1682128c0790135051612580791a7e0d0c12840b39bc201e404d80b30dce0244157826d004e0a049b9826904de0b8404381a704964a1c95b814505d60da607d846501b10bae34f86a70bd201e43748d3d1ac635442bb92a285c302cc9b986ed0ac6111a0a2c0791a7a356469c8d270552010c07192c2816702cc0a285f1275d05160a28de32812180a0a2d40923e102ce03c809b0d3e02cc35385e9028a4ebc355834106860b847268dcb1dd24b641968b0c85c3051405993af0d561a7c1a083430496094603c86e71a7a34b4a188d62828b02cc9d786ab0d3e0d047308e671c7a36e419686e90d4e1a7c73285e911c215045aa40b38d561a7c1a080b31bc637ac6ed8daf065a1ba434f86a9281237a42778df109b614e45a140b384a202cc9408e932812501c2b18343089a4adc97b93ab05c2041c7268ed11dce05143fc42e1889a150c9d58e131cbe041c076925484a31aac34f83411cc2399c71e8db9065a36e4374869f0d52502473284ef1ce2136c2a18b4282ff0b7c06c41459dc203b470540b780f234d40768d58816702cc15282a31c8902ce5de8e608137092c6a54079816601e404d817f057a0ddc1bd837d065202dc12892e1028a11a45d54251816e05fc1708078816f01e40bf80b3057a0ddc37786eb072a094403c817f01660af41bd832906ee0df49b18bab016e05142368eaa84a305fc9b1809b251610746e0417f82fe01e412892ac84ab210c3aa40b7813602dc907930d0c1e4c3a128c07902fe49920a2c6e9011e02cc0c380ff0136051471081ad1c2505166d881a31ba5026e03c814504a2026c12a82e186d202ba12ac079028a094404d80b3057a0dec194837706fa4d8c04986e90f5a061c2c08bab01fe11ac6c882a71d55094603c80b301ca03a498187148137051404980b30dd21b9c0bf809b030e00cc21780d7089a11ac23784d8813705140bf8079016e376c6ef829d01364ab20a2c079016e483c05986e908364d8c15e837706f60df41948251028a1f3429d808f030e1c5407f85631b22183c755425180f2106c15e93630c9a1ba4170808f0166061c07f807926260dec194837706fa02dc90780710dde4d2c9948d910332095412880ab12d10b8603c80b306ee02dc90786e71b82377414d825504a2377c2b1870d0cc20b8417588a28e1b37b46eb8daf0d3e1bac354846d1be213bc2cf8bad1bd1193603c841b01660af41bb86ef0dd61eb41ca85818dd2023c059818701fe01e498982bd06f60ca41bb837d26c601bc0328bab26963644062844d0112493405d8d950076491a20dc0790d561a7c20d853b0e2a0cf49bd453b81ca02dc6eb441b80f202cc355869f08360a648e9441b80f202cc37486e70836023c0c3803124c205fc03c92ad0a761134374841b011e02cc0c380ff00f205fc37382c10cca0ddc1bd837d0652364475c84572482372a29dc07908364c9426cc6e9011e02cc0c380ff006201e403286e706ee0dec136837d06524d2c6c8808901761d0c3a3886910b21dc43ad81c1027e36c220dc17f00f202dc6ef8deb1bb6106c22d93da883702dc6f5808b00f202cc03280bb24da1d1c6e08ddd10b20b043c492d106f505fe95d8079816e02cc03286e90dce160403c8de31cf6370c04781870e2a00c401980ff021605fc759842f1d62035c226846b08c611a438f826d1d7a3aac75d8089035a193405d417f816e01e46e18de30dd2023c0598187021636840a585810e2a4c9c907808b02fe39149b18e610ece183c755841b271606b475d841d88da50b220dc4571d6105fe03c8dc302fe067c701417f8b0201e473d80b71b86378c374808f0166061c0858da102961c5496d872b10d21d5c3a1829d011603fc03280bb0282113422c84cf0afa3aea03cc58100f205fc9b1876706d21d1437386e9012602dc05980650d3e1bac37686a908363b747408de91cca039c0c38089006610bc226846308d202ec76a86891db213bc3a1866909b221a466688010aba120220dc6e70dd2024c05980650d3e1aa420d81870e2a00cc07f810b085e1134231846909de107429d864d017602246dc89291ce1193603287430e8e21a442c88010eb619346e78b8f1dd919361f5941a8a7701947398dd51b5a3bc4044803b02964cfa20ec0b7241e3a2c6de8d711b3e396c7438e2d0076052c04483eb04a64d7c53c80ab1af1106e05b80b300ca1ba46ef8daf250237cc073845f01761d0c3a3874b10d2216440f88010fd6211420d9421072e0e946f383e707ae133c26d857d1be1106e05b8df308be377c07386eb0dda118c2348ded0d1237c432684d886d311aca16417f8e8a1604a0786e900f2024c05b80b302fe3a046f48e4b01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x350e1cc83d68ca7194c06c4d3f838634f604c8d39a5aa1dca69ac835079534c623689289a5b0b048e54d298b661892693c3b703f933863a9873a9953485c23e4bbd817605ea41ec2751079210e97a8753252e210c03a483781d6010441b4bbb904201ca5d6c2fb06892eae1948370906f09cc41b4b8f862e1ed43ea838096fb163c0e14b558282473c38b4b438d0619fc37e4b0d8aa615f2583c0c301820dda437c10710dd290639887670385250e2648122927b1f7492849298582198a47cc12311c3095438b48bb8c4a16cc2e0821a91530ca497748a381ce09cc3f9486f8aaa05ea0edc1db04350bb603b923705d921b697a807690d70e641ec48698c5e0a3a148c041012d0a3614886fb0519218614d92df04b12166160837690ab18b437e48538baa0f2a428d2f500e51936139829b01122074003864c908f18bc1494845811209c40e6864c9087048c27a814090834fa403b483d8086073441bc2590f321cfc04b483587520e9c35948318efe1e52415c29d1053038402182771039208e02d813490431cb496a8098867f038414e8043039609dc112878725aa025a19bc3370d4a0cfa40fd2b907b1193614d864c903b021494f4539810a14e240bc085258512c60349224895f12bc25842d988ae0b6238dc06b0e3520460cf927484af022412b480d81d250a2405c45325411ffe14f8e288ff3022c9a7441d833e10720dbc19f036d1fde0cf93148feb11449f347f3810a4d223f5c2a3259515de03c857680ef019403b407380ca01ca03ac06500e905e60438178844b01a41124259811209620bdc08702f50f6603583d8812f021404b4419811610621ebc06b07ad0f7e03583de87bb01ac1ee422980d208a2115c0690455050603381408287019c0a1413f80ce04fa20bc08b082d02660428098813b021404e47e790c2205a3dfc8610f7d1f8643088288f3f21b43cf471390b21c4a3bfc8590efd1d4e42c87528fbb21a49d2470b90d21c2a3edc86910811f4643487f68f9f1f743ed47bb8fba1eea3d2c7dd0f491f3641188108f97208c3fa47b190a220f23d6c85110691e8e42887f28f272144415469590de1a523c8c86f106d1e3643788308f131f4442347858fa220823c1c7d110151df640f88448eef207c3c144b3908612ca3b3c8430eed1c3e435870e8ecb21ac3f0471d90d61df234ac8550d2912ce40684b280331c7400c47198e32006238bc71700311c4e38980188e1f1c3c00c470b8e1600622b1c0e500ca158a176c06905d91d7e083806724d505160ce81448ebb02448ed475b8122477a192c6b9064918863738620847301bc11c426d812209b2132c09104c9099e048826684d302441344757812246a2135c09104d5153e374854e8c4b1b9c31245518dd215422a9c6e90aa51536374854c810701b404145d78d6e175a311c6e70c45189e37386268c3f1b9c30f43238d720c8a193c6b9064d0c8635c83208dcb1ad4372475580de46623a8c0791ac11d2e03c8d5c8e9301e46aa474780f235423a2c0791a851d0e03c8d3e8e7301e469e472f80f234b238fc0791a511c5603c8d308e2301e46a5470d887e1bf2326c79104b1180e075819d0206055401d92db0e5a1cbc43588590ea21dd40918559038517c631a86fc8ac738440394145810e051226cc5bf006d11be3dc841b90a21e8a20ac3530c720a3a209d29b0f250e4e0d3838b269a07021c5c1a700d20cb49ad428191f20daa11dc81f0f9d075e1b5878910b21f2a0c3c3930dea0e2a0bac7d10ffd02ee43487648137026c74e40b388ce111a04dce930166026c05b808b02e61aac34f833b241e1bac377838d03ae104c05d936304761d9c0ba87671cee38040d5806701d60dfc93e921c82eb022c942846e817702cc04d80b7049202ea07fc08501c209dc021809681771bac3778391256e1aac34f8341011605cc907940f03ae104c20a846f035603fc06981751bfa37dc6fa832d248a48ec3c6881f0e961c6405d80e12706040414041758356503c95b81750312158a0bac41b09b205d41bf92dd243905d66bc8e1d1cb609d40ba40ffa56e503c237808f0dd2061c07f810b0be237dc6fa8d95065a072c023822500324d043c645f18dd2023c0c3810b0356503c95b85638ac603ac1bf80bb243a1d0c1378869265e1dc40e081491b3209c46ce4563a56e38fc6cf8e1d26fe072c91f841c88df36c46de8db5034203ac1bf921d04de09c49978db8883b04040a4813e813701e404d823f1a8d0ac604781b306d10a060238018845b092c05bc0791a8d026e03c809b0166092c0b9920f011e01e469e8d551a6a34b403482a90116068419680b71ac6116c3078d3f265e0a049b9826f1a72349c06f817580864b0a05bc08b00d201e437382b50ac6356405b844f01761d1c42c878902ea08b40e481d104da34fa0bac2b5177502ce6f08e930dd61bbc158839101664d8c0ba8e831c16399c1bf8e18883703ac06f8d7882eb02cc15886eb0dde0e44121936300f2350c0ba841d08dd0ac605980790c0602cc03c85f1056202cc11f936300f21ba43738d631a7e183c1a18a40856302cc15886e7083611b49b7441b816601e420d8603847e352a2f8c23f1aa9106e059823f0835160604891aa816702cc6f0456180a646e2059c0b31d2514ee421881d0ac114e613b80e1243902ce05986ef0d56) (ReplayFast.packedGroup 6 0x11dc44b52c5a6ce1cac11187dca5871b349494b8f85f22e3a6d5c3991b554aee70c8e44a5734e4c16952b78eca0ef295ad2b1256a054c0ad9038a56b4ac4959d057029e428a958d2a700da4abe7a581511e0d4aa67e892a91dfe01b4955c1491e0d4aa67e892a780da3c82952c02500360d5409a4fd19fa2053c0aa8fba9fa33f440a590389d5f3abc0bd52a3829e429233fc0d1017e19fa950c14b029e3f6a94fc559122d39461ab8e50a53b1ed418c529b829e05547e052918c124a4294cc06d20a23d140a7909ca52b224c44183d3110d385e70b8320a52701bc184833ca52300a400d86050bfe0f2c06880bf093e01b48aa8f4922960f9c947c8fb0ab22402946c06d20aa3d240a790a0a517222c2ac8884a51317fc1e5522d81a202fc91652878e621fb41f583d7001201d26e0c29d1b814a1614e84b08e371c6c11351ef834a069c8f7528387320f941eb527d83963ace155822690db11f44368804809b013407880828ffb031406186648edb0a84070927e8687151c1ba42578832192c3be87fc82f30d0c139825702f200140098eb284af1db43b587990e7a095c00380969d670a6c7595279896e49de1d686b28f1310842b742cd8116183c0e884b1044e1fac3c782cd0f12192a93ac1bf1bb21b7a939c357032a06640858374a4db1e443d9526b892a167a934c70309261682932c85d104e171a930c6d30d650c6e348831aa4bb0ee492dc5a70b8d495e21484489c27384c18c52558de6108c22352518c7a49362d5861085270d5c31c80ab0525352e04980911a95491e8a88f4f07ce456a922d0e321de183c87b484d8fc22132920c5a70b92386670c882ea47f02340488637042a0a5291ec209064d3e5e13b8f96929f024c0478550928b25142ae894ea4770e7c929522d8cee127a915c4490cff19fc24f4ee98a363ba2912c08102dd484604980910efe0234017801d0c5a4842313c6250c4e18a4331522190ba486e3da933aa427143c08f9200a39718c48e552118892111c24683caa41f17248f9c7930f7147c6046808f032d47a61a8922ea3bf1b3c27551db8196031c049808f20c215ec2a8464f88b6193c3be933ca3ab0bcc99a51d390ba1ed499a51cb812602342498446a387094c30951bd8d8e47a28dcc5e30d65467e1a9919ea3571c8c33547b184a60d2430987b10f911c9e19987270db546a62d385c8a33f082414a51998d820ccc36e87278e4e219a700c6b91c01422624f8446a0c3024c0479035896a154a792c35103293bf61a8838e9def1bec0ca4ef38d7247ea778c48d0b413bb6046808f03213ba636586e49c7b0d3c71e45238d96148c8f94ee783c2078c3594ee381120a6c99e4ee180d2072c3854edd820e39da76cc60d04cd3b568a683f122c13b460ec826480a301440414ce799ce327a764cceb0aae3292762c5cd1d83469436d4ebd80be34d2673c55719cd3aee42f86129d7319b475bc72310c5369e6d383d6803305d400c4eb384e6025c9a393569d63183c20c4eaf8ed61cf404c4ea7834a041c0bc4e618086398274ed35d012d250e02489429d33024415c80d89d1f18b43104e8b81ce01ca743c3f3099201d498e81229d0704441ba4e818e1e1cb273dc0730e5a4b543f94e7780ce46f2739c05f006d39c62dd86d10d6539ae06280c30cc139961cd83992261104e14d82d108264d5a731c29b039a09c412c4e6184ee397e04b929d05a5396e33482d69cb30c241aa83229caf1b343724e5181560662726c2b306f5391e72383949c9711b42764e4786d21682722c5a50b9138fe294859c9c7b0b8c1ca4e3b825e0c8a71cc209064138c638086fc9c5b12d42a74e298c521bf2712c46d0cc520ee3f0883a9c3b1a442e54e198f760c5a70bc6af0bad38562148d269c271a442e34e1187624762707c0850112375a705c6d309dd382638186fc9c0702040b844998e0612642d04e01869a1bf26fec34d064537e621485529bef1f1c179933a9beb028c2234df18b66187a6f7c3551bdb1c1c1c74de7885215326f1c70505e20e526f0c6b70be1377e1d885c68b6b16dc2da80368c2b022c04486149bb31f5c1c14dd7859609ea6eac7a504f9374e17d83489ba307641334dcf811602246e4485f90be20ea6e5c85f0db937262d386169b870ae49984dc180d21fbc95e922924fe003c1134dbd8116116c3ee4db9a4120d44a004db7a5d2507a6dacdb7034a36d26dbcdb7206206b48444db78356069c0d790349b6b06a40d390609b630f643f8c7f100ed36be020806701be025c20e927b0e6d36b62dc861e9b5700fc1f383d91b4f1fc403a4da587ce0fb48974da19b423c9406e8f8c9b43039406f8efc8adf15bc6cfc4b50a99367631c84489b37031406189290b7219826ccc67905e93656293859a9a73025c69c81c29b270dfc0d085629a5306ac196813e9a4f12d42b2854c8eff18ac69447538ea61dfc3898d270249364605581949b1f00f403b44d98b8213626c5c62d1aa135fe15982f49af30d54190438b865a0e2c91e82249ae7092c7a34d7183964d9c91b82249adb0c241904d6988a61f726b3c0390131358e01c83f11ac3208403a4bbb8c5a1892343c03917751a0634386810df935762d285ca9ab3037401c807286d30acc0da83689aab06d46964831839a096441881fa9aa3198c3308d4b8b7218926a3c58f08f9)) (q (ReplayFast.packedGroup 6 0x164c4a383e31292051c05b8f2f1e0e35147a18f210ba61bf40c58f17020e3c0c15582a305520a747a78f391e823cf414183871b313c0e1f1806d1e860f84947806f1e5e214c79481cb01da3c1c0cf84511cee0f4c258494980da00a400d80b712923d0a6d1c5d31b45251e0fe806d1e91243e0368f4503fb19fc0fe83e707e20ec4841859122b107f603c867f04ae07f41f0806f00c600a400d890f128e16442c98f0101ca3c0c1e585d30d6e1bf40c58f7322aa415484290f1010e041c42990d1007a072c9b3872b24f61c2c1e681b69ee70f8407283eb20a2067c4298fc5219d3c0e967914a9e0342841f5909c929742c41f590b2928f251c8524949879618d46d14947a2b2243c1f083eb128e453c072843d0d0e3ea24a3c0e5231241cc0cf88531f8a4382487c07907c200a4012801b028e243c1e581350d6e18d48fd85970b26251c0a7906f07d641ca4a3d0bf07d642ea487c90f07d64bdc832490f921e419c0a790b2921f1644835814f216d1c7e8a58591229d19fe0fe894c874717f424f43a190ba1ed48f5425784ae01b478183a1203a03a47808fbd03fa0f847e9819f029e214c7e28fe0874301b412b8f0320423ef41d08591203e05a40a983f320220e8c44384f511090e8e2b283a2874307f412b847107c2034405f87651296127c2fe85f3128e25241d0850b121d0e863b2894b0d7a1b6443187a307ee0ee4487425787420f9c1f08f731f7e19fc036871f04ad3efe1f5900a9ee70f841d083e707da0fac0fe8fbf1ee63f0c7e090151fae03940cf929b10a63f8c7e2ca4126cd3f0e0368591202e3f0c7ec8169029e4a54014801b0bde0f2a7b9d0271f8a40647ed92a101ca10f43438f729f7f01bc0318fbf2052409c7f88fc5203214744298fdb254210c47f280e526ce21c46939023007a072c39692df073e3f34083870e9f7f133c2b28fbf1f8240544298fe325be3f5c7e580e52536041c9b39239036d3efe2c89017074710f496f8190874301b477f432f8bb60aac93f92bd07be00541d183a125de0cbc1958fb98db23dd634a885a9ee3054426a888691571fb495e91cf24fe00340a041fd8afe07f40368f4508f207f41f080d1017e01bc0368f491e5e127c91688ab1e9d3dbe35686a109d53da60f3806f00da09326d1c02500363bcc09a48ab8bb617cc94f47cb8f962192217c087085d1fce15494148edb1ed418e467f8052006c35b83cb1b45095e06880bf093e48b433f876d00de3fb480d85db0556117c33380cf004e1fcc809839f04ae1834307826d1ff11fce0378fed0d0a3ff4073901b0556033c013843516863dbc1ab82651ff209cc963921f0fe51db63428667086210f45a188ab06ae1db2455c06f1fd23da41ab88aa9ed7067c83a48ab80de3fcc7f780cf004e09943118fe704e6183c455476d80c61db47e390011fba40947ba80e7053a053c0cf808b08ae368601c92188edb01b4031845f1ed636847ea8fbf1ffe3dc40a7819f010a00e43b64f6b8bb60aac22f80cf00c6009c045839f04ae183430782671f723dac7fa8fcf007203740a7819f0edb01cc97a876c83fb11e41f080d1019e02fc037802703fa402c8038feb093e0f9c3339005086248b4804900f08ae0e7c15585db04ae1834307826d1fed07f61f0876503fa051c289853525654b66827814f213507f623c83e10eca034405f806f00da018c0fe816f113621c4288915720ae43cc8b090a307ce067c24f80e5229a199c33b843122d2457c15585db0c9d07f60fe83e10eca14aa8a9c06f00c60f9c01f90ed20a2427415580e5033e01cc395872d1b7a4b548a9843501323e82841d15512370f9c8a541fd88f20f8496c806f0052009400d8027099e246c1f390831d3e458c87890552142452c27284e301ca067c1e588530b8a173c86881fd0d65420e1f383e125b2034405f849f0cfe420c96d48538052006c42952db87c2034405f849f07ce133c014801b25b6034405f849f00de018c875904f213648b434280e5033e4544890807308be0aac2ed92f524fe37066e0801107bd420e01c803d21063a547cf8683031e1bf2841c02900360f2c21e85d51f25246e26792d922aa414484e80e51236420c08381b7239e1cc40398039007e3e8421e91469237062c06880bf093e3a5c5a1447987c24b643b2806f00da00a4012801b004e11e448d8e971e8a43b4828915907ea4b3c8ab85350a560f2c0a384cf09ca138c84e85c50b9e17540cf86b3219e07f601e936703961cac396927b0e3a050c0fe8329062a0c4a97bc14f21614bce93286dea5db10a430f52e98a9215e296ec6390156112a48dc47725ba246a972c1cb2509246e2ac891aa5bb0f8c1f5806d25ba3d0a970c39f082d3b760d28edca5bf03340128374a5bb00a400d83e125b717f41e552d981a2033403686e90af21d4296bc7b5062d4b462d285c6a443488436f529183e21732670c09919c2048a947c06d010a022c77c84371e8d4a26155829d1e9e19e479e4765a5221d941f0806d0052006c9478f4525124b3a947c3e100da00a400d83eb07c64b426d8d2cf1e891d96304928e802f005c0038db0877f0efc3b2872ca5a712848fc52d1a5123d0a780cf0107d60fc48084f0180da3c0c1f18f00a55301b495452cf87d60fc48a352cb8e5649641eb45d38052006c2e983ca912f18dc37e488b9116) (q (ReplayFast.packedGroup 6 0x6dc20e819f079a136c1e7870f21ea1c7e10f87dc8c971cac93d828b07d60f9c1f6800d229a413c080864b0e3e426c26d81b68c970a2c1f3806f21d60fac8a587330f5e1cac3ed926707c2034406780bf00da009c24f922d0cce1a14923912108be176c15082d3258e192c1378ed922151f5e3eb86de8f970b2c1c2428b85164272301c1ab0fe50a2e3e580e5001a00ec14584790c06414223cc57f08f119be0cf856285170a2c8aa4603833e19ba1b8c549088d0b5e0cf887285170a2c0cf905085171f2c006885105160b5c1b8811703310dc606880bf07c2127c0aa8063087a10d41b886b51b8e3afc76783f301163b5c29586850cee133c73f8edb08b63f021b8c06d0e8e2d0a16bc0d1017e0f8424f806d0e8e01bc7248b4285170f8406880bf10a2127c3e5800d00de0a2c87686850cce0554072803b019e033403180730e561cb4399927b25aa1ebc1978f7d1f3610743ff829d05ae0ca47d6837d06e10a2e06880bf07c2214424f87cb001a0554072803b0036009c21e843500e61cac39887330ece1ebc0e0860305160d542fe821a8c071a1433380e5007601bc03186771262180c87f9103054236f2301c0e5019e009c14e82d304de06341328602926344c404589308c070df40aa80e506fe0a7416989350c0641fa49ac29d019e03341388d711756444a498c06f21ce412c89690c90202399477048518f9600340aa80e5007624c44288774926315fc3e5800d02aa03940e147cb80da3d1223cc58708f1146e020832f81be0262141c04101be338203cc6d90f960fe2006c0d1050602fc1f08931093e0cbc006807900de01b403180b71a8a3bfc7a28f2f1e0e3d0c22e81ad09b60e649168685248e3cf42ed83df26ea146c77c818f168524c6197800d00da3d147a183e31e91146e042829d01c24ef2141c283065e4a9a141c51b065e0034141807900da02dc6a28eff1e8a3d0c1f183991e92214c4988ef9031e1c32498c74101be011404c485380da3d1478384db08ba0344067937507be17642ed88531e9d1c362cb870c924f0f8c78748898ab60344066806d00520094354869f0dd21cbca10920d09de136c2bb892690a719dc331451b865e01bc0368f2e865f146c01f832f00f2214c2bf909d03464144439c0e50cdd214e42983e10a360cbc94c922d22a6456a429c51b07e20cbc8aa4785865a1fda337c14f1481146e197800d228d129e43186de865f00341f392d907d60f9c03c845d001a0a0c1f080d1017e01bc0368063209e06b426d908321d60cbc24f922d0d0a491c89085db01ce37047e0432f80de43ac26d81ad08ba13c40318493094e426c28e852901ca24c44398fc3126a0cbc36f8eb70cdd129e44381ad09e215fc28d889b110a1b7c42e880f099a129c25181410abe1e143b0472583960892371c25323350e8e39286de801b003421e83a31f4201b47a280dd25321a1a1d1c00d07c210c421d806d016e252414180790ab60e8c77f8f071e8e136c37185970dfa368c0c5851d1e2e15442a189268dc701b406880bf093e214c3428f691e510e8e371800d07c200a400d8431079610ec03680b712920a0c03c855b0746165c44486fd07a6136c0c59053205e15442a185ef12750e8e06880bf07452226218843b1292165c37e8da3031614742a8890b0aae249a371c00d07c210f4218806d00f2034405f806f00c63eec7f590091eda06b426d803901ba214c7ef8fbd1ff61a1424f81672552221c69392df1112150c7e4400d80da01e41f0806f00c63dcc22e86e31e92415487881ad09b6214c868928d214200f407280730e56496493d8143036e003400a92c507bd1b8e03c8f7307c2006c03682830ab600941f58eff1e0e214c26d8f210b0e25342cf86f50dc63f4c09a85311f9e0c827e9c51d126d3dce03c9155213a161c0368f4525323dcc84e4fcf8d621a942774fcd87da0f947a14fcb819e033438383789f87117403181ad09b621cc7e0c0e7053a1f7473b872b000a01ca6d2c7030b3919fe383859c850701e42ad84e700da0a0c7a28f071e9605bc7b88f208507156c273806d0506455c82884d302a605bc44342838ab6139c03683ed20ae136c0b792b3110d095e1f5916083fb0fd48aa40798cfe07f41418fc307d60fb412b916107c20f9c1f68da51f8201e406780bf229a10ec37e868506ae0d4417a490f83a212c212bc67f03fa0a0c7e18257121d290652080729f8f07c418e8fb1a3e6173212bc1fd04ae01b40b792a4921f0f841f383ed1b4a3f044878fc69b4b2524763490f87da0f9c03c80cf00de018c01386fd087641a487e8da50866039c14e90b5230a067c31c862d087e115c1338fb1121e44627e3c3ed07ce0fac03c83e11dd6461c2e986fc9f8707f48ab867f04ae07f41418fc100f20f8403683f3228e05bc6d1490f8072243a7e0cfc107d60fb48b3859522c13f068ab915907ea16548aa428383fa0a0c0368f451e960fa47a442838cfe07f4141806d0b2a3d147838f4b1e4205bc9588f711dd2226c28588848f531c743d44fbf8c661bf27dec29d039609dc40b809707a21cec97f82269f53353c1f28d4c9e7301b411687449e071b046ccd2e323d52526014801b0d6e0f2a141c06d1e9907f633f806d03fa0a0c4a3c5911e99243e1398816850707f40368f4d04ae19fc0fe890f07c2033c05f806f00da) (ReplayFast.packedGroup 6 0x2406480855911f542ce2d5863d0c2542c636086bf1539429628a84fb0a22271a841d0830a06145c6215083939213fc4f3507f818a15d2839c6c10d7e2c62837c477233941ae1658380a0d3048c91a81c29ee73dcc3d04cff99fe156465050538c7619b2814d029209715642aa8c78a053334c641484da52221348ce4b8f859607c45c74fd99fb20c72762c1f11d8a4a4470cc68d1c3116f636885bd0d65336e66d855519e5409e576855515ed40968d286d8a04703ac9724b339666155459a47218e421b6a80fd01f18f94086760925a9f9b3f345f8501f8aaa322280ecc770aaa31fa80dc11f1ee1334e2ab855919a540662498f68a02f017c1e5501585f23ee266bc5590aae335a809c5570ab23362808c55715d940261e984ff20121b723c6c78d10b5402643187ad0bb9401e0f885a52003483c7f24fff83e23ff62d286bd234d1b1617c86c50d293fee2838af09ff321743da83170d22469a7fbc2f107193fd68f9831c9fe71b4419e4ff18ab230727f7c55919f93fb60f88fdf9fbe4682498c2f112613fa635e86da9fcf07c47f2c2f9062d3f8e1d59276996313dc2838cb09fc30b1414743ad875a170a480c00d12013f7e17c933888c7118c24f4fdda6760c6417c8b0a9dc70d3c7714fdb8dbe21743da933b06320be45874f719ee21b727ecd1fd0dbd3f5e06a8378920f00344834903801a240a7eac031006609b406b941e9f37034c06a8f9a9fa705cc6e94fcf8066008c09a4fcd8aaa2fca7e4c49101b13f0e35a86ff0df93f0625b80369f7f4d8436c48498f22212238fc5ab0d7a1c7a7dec4710b3d3eee3e6882c9f4311ac15d8f9b84da00d4a0f4c558a0e142c62a4f87909619aa7b9c2f3063930c627d851118611f5e3eb83849ee31db442e4f6d89721aca41dc5a71076497246bc0ef11ad3b5676a8f4a99a3155c6684f698e06167a79ec6970df9009e01380cf04d93ce617482969c631ad47184f179ba647b499a483b9076185a77cc63d19353ba61e985dc9dc70b8c14b4ee180be112a745c7bb06310e861d091a09cb70f2410b85d69ca7003445948fb801a23ea625c5050a0e13cc6254e3b89f6274a6f9c2e5052d37ae15d86609bd31b045524ddd8a0a141c567486d81d221b20bcc29f02f1376e28a92749a73037c69c481d81c220721e7c0df079d358e07492869a5b03bc72d494781ca394a1c5c2a9071520de14d88368c9b038432642d981d20b62454c6bf1a592226046894690e3038c04c480b81c6358a3ffc0ed10151fe607587fe8ebb115c3fc4751889e1d7239cc1b310e11cbe1aa8e3a8e2b021c0458deb1bd202246ee93631bb64f4c6f986a70d3e3a2a014c0270dce033c1368025019a4834940806d0e5e1c54083874700521ba4068941f0e92115c79c806f0e720a7444487510afa133c0d2809b258222a41bd4df18c5637c2089c1b302253b6e1a9923e9db31bfc7744757825e396215bc2b70ead015e02b821a802f176c00b4ecf810e02246e94eb388da0aec06c4e8b8bb617a44ad4dd583e209f241fcdcf03e2375441f474d8e9a000c0088da69cf7007c01983ca9ccb19c475b86de9c931ac419e471b88d60aec30e865e802f005c38d4dc1900a506a6d1c46d1ae306d42bc4d2d89ee12842704ce19fa23d2a5d5c6c30d7e3472520cfd11e0e3f440a88f209293317431e8c6090e71b4c19e4343807221ca089c1130685251e03680f11a5924ee0e582a9044924d62de803692631c14344475d8736105a170c0f905c1077e0ef875c90e7037473d487188d24ba2429c62d0b7e109c30f485186ae1c0c7df465d80763a2a32dc65b01ae19723edc71d0f0d1d4e024875289fb13e427e8503190d1d96029840501051d8635e85a524ca1b6a38fcf750db519ce2ed8eb28c971bd40cc44798d361a5c277441d81a2033c3398660879f010469f432f8f0e0892145c7210dbd09460cf80eb1ced087e2cb86fc817f4d5c3cc8ee280c71a8c3588340801b003408b92a9079e01b405f8f49051611440068f070202045c03181671e4221c40cf80ed08f2094494b841d02820f3449e887100da3c1c080806f1e5e018c14e821f1e7a1c4c02382471e5109460368f07033e1dd40e140bf80da0f3c0378f2f0516003408b832f1f9a3d0c7a583990c961d848e781671e4221c405f859110a63d3205fc06d1e0e067c145806f1e5e0f8406880bf00c6127c91692890d0a491c79e845f01d60942325c06d079e0a2c1978fcd1e9600347838101022e0f840b38f21033e0504267864b0eca14ca197c00d00da0f3c783806f1e5e0a2c031843d1df210c47a38457073e3c8402080850202067c19780df0e761cdc94b87130fba087c09f464b80da0f3c783828b001a045c0b38f211ee2221c7a584db128d0f3e1e780e501ba0a2c1f3864b1f0e10f484d464b879e039478043cf801a00ec039864b0e5649ec396800d00760a2c1f6811700de01b4031816710e20f3c3ed90a320ae43cc218841d033e04048af8457073e1c7a1e7c06d001a045c0b388710e5649ec396828b07d600ec037806321424154878841d033e04040a083cd079e1c7e38f870e8fb701b4006811702ce4a2c39887670afe16443ed903920b2068c0e147db80da003408b816710e21cac93d828b02021f6c85287f3835a136c0a047db801a0404395927b0e5a00ec145806f00c6)))) (q (q (ReplayFast.packedGroup 6 0xcea9d2c5b704064dfe11881e4a5570d440cc456f8a9a154c2b781b301b12cb661f855718a12b3e5968ace904706640ca810b104549c602e8134a387061409381969fe34dfc6174bab811e0dd4066803695eb2eac57a421984323fc2862c5ab23853f461aa8199032a04ac8624e71861239c213cc25304f130f661e84f70a162f9a716c5651c593bfe7e88f2125563bfa936d26d0c251d169388744a74709c41c053a18a3a441e2b2859c9edb1b3c7b650c5811e00da7cbd1071f2e43129cfd10f225209cc7d3536981264da29ced0350aa24e6e232857aa7330d6c5525349830a4d229cbc2af04d1498625a9260a72b0abc15a8620a7230abc132538fa23e3e7413b90ca90e30114438538783620dd2921c029032a0664047924302164c4c02e809b26d30e9401b4b91a6d22e442858b9ca6d3141c9b4538382020502921c03500621ba41ba924301aa444ea10809a965b444c2888b2ca60b03049824ff186aa3fc2873d0e70aa54e060c481708ccb0b04332534ba6962a629bfcbe306b62dda9bec30924c14de621284429e033c0479053778306153a8dbc30115651fde82b8f4b225243cc3fb90a2965b2c94593850716593fc68db8c5702560c8a5fecff117f94dce1ad8bdea6df156462c47918f22184a852cb8904a630aa841d0a521054da62888b8aa6cb44a48698271221d4d2e690825317c5440e312865504c9321e095803698af0c2c186803693930c3c4e44c3580de033c9a549c9862200da4e2c9c9138a145461a49c98a1e141c4e442cd85560b32289cc572206144c6435361830a154a25cc6d309720c443595153a6c237766ee9152a6c72ea499a8ae0a23302ac2234c1d9e960d0c7d34beb825e0c9a567d119167d14165678beb17fa141460e4acf959e142c2838be8a6c3319465385051a092e362858b8ca6bf4504894837f21454d761ad89ae8e9b01ac3a6535b8306154a9a9c10d021e1aca9a8c1b303294d3e17d82f916114d360858194a69703341bb8336a69312f42a753478a162b8257ac6bd19892b7e56f855915e94d1635886a509d54d0e53784f714f1319e63384f70a1e27b299fd33f09ee143c4f953418a06277a99fc9e30a0631d2986d30d088d4c3e9878a6ea673260428b8ac2a66f131481053318a1e155c4fa532ba656142c287896aa657296c28b896ca62b4c54285850f13a14c5661f90678a2e278a4e3d067138e274e285851713a5271e8338c3f0a1e271a833c4f709fe30fa015c02b2629419683284f70a1e25ba832ca610a0625b2633cc6f0a062772620ca6109fe296a61ccc390a1613dc6244c39987213fc6374c3d97ca13fc5f749cf939e142c27b8c40939f319c27f8c328a0314044e7850d09f23132280cc7313c2140461e49cf939e13d44f84fb19f620c5a785d0671e160fac83253298d822dd2993c24f264d395e37f8e56a64f104430b532584620cf2308c5a70c214c8e246840ea64342dc36c531f827a415a98ec55719d54c6e2ab8a7e95d7155c5754c01a5b60c82251c4a30942300224cc52709313bc628c8ef0a62f10fc2cf5315803a04d48f84ee98c7a3ba2988c7030b414c3e2ab8a80a5174a2c13f530d88d236da984c5251de14c16062857ca60748cc72242eb891a0baa980c495090e036297ec4fb18d54bee2ac8a6e9c3338642e452f78d9e1acc49ac5bb126932de27b8cb6a5df16f401b44a7894e17227fbc7051fed4ba627d850718cd4b9627d850714c14b7e165919d0b1a0e1296dc201041e00da963c1e723ad33ce318844a992333cc2ac8c90894f1e4c25352c5841e0c92959d2b30dbd02fe14d80bea02b1b0480a52c18db24ace8d291a893cf143c27b89e699ab33542ab8c8494f729ec2ab8a64a56308f419e52a7814e0662907d20f1a054a862ac8c8ca53f0be408f8318a5371564570529583ce0c820dfc2cb037d298e2aa855914c512fe01a8031097d3dce2d3861284fb07c47b9827ca51f029c0ca528d83e24a4413e928b8f4a20ba627cc4f0aae30da93bc55924ed31ee2ac8c7aa5130be4943c1f12481096e12d86709f0f18f47c34ad58ab22b52940c021006204d293bc55518ed49d623485749f9312147e45265806200d425f8ee6a48f064c0ca805580aa04d2870c6bf21c1412e062857a9907412c64145138a2630f23ecc7230fb148fe25b83aea45b10441d88442a43f15542ac8c7ca4330b2c336520f8c7a33e28fdc8630f5a177a8f9c173032506fe0df8384a3db0b2c39051898786175a62bcc5722054616283850b0a1e272275dcebb0db52d4e2ab855916a53dd635e85ab1eea481280fd01115c1335e66b8ca6a027404c80f4c578a12143462b51539912144461f5131991214544f1512d848e061a88ccb630a0a2cb26eec5070a1631621d1c3a309992b3e88c8bf295932b245678af50a0a2b7a564cac91bba14445614ac99592142c56b51198a222f92889cb350a162c9a607c5590aae303a881c9fd139e14144f050ff994e156468250fd981a2fb48fc8c28a1cf11a42bd5089811a024c05e80cb21112b562aa8ad4a1c316ac31e9008a19300344414c7b8aaa31ea625c06d02dd310e6218c4b214a278427e8c729863310c6258c31194d310e6218c69190e13fc61a4c439a0a13dc2858c42a17f101c0b750bb85f21c7a85bc6c10d7a2dc285ac5b70406175a0b6c24902d9) (q (ReplayFast.packedGroup 6 0xf8c43554d38b66175aa68c1a106fe071a98cc0fb2631533e23285910ae948e691c8140a99b0cb411245458afa15142a48df8a99718b46d6536b83464daa436c03f10d9532622a82ad24fd531e22f85db07b1351e2288d46a6330ad498c54c581ca056c03a48ab91560f5aa61c3e31a8553062ec8662a97f19f424f5239a4724e12a5ecee704d90f7626d83dca97703a49dc54b9889e0e6c20c48d78cd2235a166c45b05994dae229936a961b06d430e8b0ca96f068414f87dca96b0224152927ea46f089491b93849ce720d473940138026089203bc0e900ed52ce13882d2875711a41d5490f8112243aa58c2710fd546e607784550cd212028c2c5e52371027e1ab809f03313d868c28f6107d6461a8c2c3e307ce3d9a289c513138b27148c285170a22275aa57c50f0a2a31faa56cc2917b60d6c5b854ab96da30941ad8bd4a953296451f835b14a121860778860a6bb26849ae89c2a073428c790815320714bc68d08b6c95130394978497192e22a2296cd2d91e85050e0cf84d502851e0612a8780a5af4b5c77554a783960e2aa52c0e907ea120c90b8074a9470e941e54e779cee22aca50c01507ad527e54f8a3503e22d6a67ac55919e952762bc91db01b1526e07c93bea9332d045d4835b17fd2ed65da8b5106b63032a4bc021006a0f2aa4ac2cb2875467e8d08813233524560468091233d2246448850f12291e762dc8bba8f2309e412987910f39524e6a88622a92342640a7904ca477115c91d50898c6a42241e293ae9c031c1470046278196032404980910c4d523e8e58d50862700d401983129d1708245f54d85a4b64084417868d1d15009e14a8297004e3612a46d02524b5522e21085670a99522604880930efd521e2b3859ea90b1bc428e85a0a9071adc34c86970d6a182c12085e8a90311ac494547f8d6e1ad411b860aa8fb17a4305474d88a21d32a3dc46b0a994b5e1f58ed69c3b209c70e92d6a8f303a40738e84a8ef072c0e98316a8eb1b04971d2e31fc951ce3488316a46748cc2e3547183e24aeaa37c1cb28db0a74113546ba5aa146aa34c45108f9519e11c824c9ac703a46b154658de206d42ce54639d2a0f9474b4dd98d823762a30c4250af13206640851513b527e6283850f13f127ee283850f13f5517e28789e8a7df01249f7545d8da20d02a2dc2fb04a60d2275dc5ab0c7a3aea7f0c35b23360e041278fe087570eac2a2941ea8b34d4c01b545786aa35b2a2ac1f11c31514e0739366a8a311b42348daca89f0194033806b1e195136073829b039a00f413882d10f5207daa25c587038920a61bf829f10514e4e9c99366a8931b4c27554478dd21bf2834c101033e41a2889d113074a026aa22d25d0a164092a21c4131ee550de2369436a7eb11549fa4cc38f0e4b5407f4c998926110a506ccc3141a13e464c54418c3a099a00bc45f002d50fe06e8076a87b068407693bca877466c1ad8728a8731a4c2704eb79d6e19c2a1bc2c10cc14abe957815b029e415aa1ac107028150ce7738264a8631e0c23e542f80720b5aa16c5d5281550ae773875aa7274e4c1685031834240c2a14c39f08ae0f62a13c03900e950961808346a847498c3b94413839a09c4209541d806a00cc18988348c9b183c326521d81120a6c138921ca8370d5c3178fc2a833182402654178dfe16825bec0ed16f9505602781349a8f0fa46a353e98c564fa2a09c06700d20cd2a08c04d0499503e94b871309564e0a7fcc11f253938667fc868b1c313fe67fc86daa573039c95c8076a81b113c23f540b80be086aa04d3530269501e62b803702520c8a4b8d40712e2141c4b64a8994da2a242848978a80f14542878a649ce31ae473848198abe05ec9318818a80b1b9c3168e30a8070dbc0c35401869a35b29ffc34d27fb08446b6442d885a15329fdc05f26d14fe660a93f78ab22fd29fac0ef28354ee603293b8a507117494153f388ae0e7c1eb53f1820606740bd41e384d209940f1861e928f16140d189469d0f00ec74353ef87320f9426483bca7d718746f553e98b6618829f3d0f3065a45029f1c0e700ed4f8635f920286bb0d741c048cb8bf2232a111c2230bbd4a8e09a92a89e9b41649518f4ca7bf1b4c49b53dda28a176c89d481f88be072c40f53db85f60d1a26ec4a109b94f663048906923f25342ac891ea7af248c9eac55912994f4e0f38e44a7a31b4c9494eb79d6e1b6a9e7c06f279b1abc350833ca7970bec34a4e819d0201da198c30106b60cc29e4c6d125254f1e36885e88cf718cc37a867b052d4f16380838e9a5b0a846964da78292369a6cec0ab1b392fae1aa8bea9bc70d346f153c38e0e167a72dc6391cb53e8630e8fa0911306d444452578c5a495a71fc6ff1c7d0a4606f8290a7771b34421c6ff277505360a688428c9f022c32751ef833a47ba7e2c0e51f8922ae03388aa903f176c40f86729b4f067c9c14d6387e200fc03a41b7829e358c1f591cf036e00540028da69dbb021c76e42e985d20b7406c53c186ae3f0a1c8c35107214efe02780829c730d4c71c53bb8a521b929dbc6310d1146c631c91b09bb3376436d4f39813e3ce29dac05900ba06429d9c0d301aa19829d8c621056e17a2415d12921a63e9c41590f2a75f02340498448a75b023c0498552a7570d446f1417981c205e29d4cc290b5630aa9d3c6af0d42) (ReplayFast.packedGroup 6 0x48340199420aab70ec4a78c20d29e1556613085c126fd555e03e824caaab10a4a6555538c764bb23e1c35b0f865092aa8c081253b14840b7468d8d1a4a72409cdd310261b62aa7c6c1060247fa6d6c6591b5955360ff820b006d552e4fa855713c54e669cc8ab2a9f71f141a454cd81ca180aa12c35b2849530e89f911f0cd24512a5fc2fb2481400e801909902924132a1fc10105050a9615482a521c550d616d82e52939509e14d8830a8371a9434e86ab0d6252f29f5c6c116a121ae0ce886aa6fb1b3ca8252e1855253321eec45d07b9050e0a881429e730d4479c4179834e05e2941c45725c149ae07d94bea4c31144a61417d8afe05f233ec0fb0cf932663188c98a4871b9ca0d51cd81ba509a8dcc039287d11ae23593ea89a313449414af58dae2bd28c1c40929f537060758dc0829b04040a6456f896a15ba8c0c3110679440e3149102a20f1afc8044e6181c23982377c6ef24853d9637a91069c771ae49be49c78dd24982280c9c70a0116f618785bc9a5b1c1c9354d298a9238ea3e9c05b0fa521ae06f81c28feb0694a1a47ab8b421bcc2214013a52e4bfc0098d2883771eac0dd8fa68f57072c33992670e56010ca6b8f4b1986092c89441bb839619cc3c793750bb621ac8a681bb086e457a0ddc1cb0ce61e3c2ed8f6525fe1eac3c182ab08be0e7c3fa912901de34b48dc84b10376428a7b2c1cb0ce61e3c9ba85db010a022c7d3915f086a4584435843722991fd62ed927d0f1e4dd43fa824b1e953d8e0d88e989ec30e1c1c486fc9ebf15248e64e5f81c2397a7aec6a31c910fbe1f78f6107da0fa41f28f5e87df3d947ae83f307de3d8a7aed18107ea3d727b2cf65230536c66d89154aa9318d424683c5088551ce3809472aa8f102c20292dcaa8b0b24322866caa870b142388670aa830634223553f86b654f2a7bc13d29ed4d569aa9386920f0d44483553d860246f2723c70706a2391c77e553b891a110a75cceb90db554e62368660a3e7045c8f95537828e3f3aa9ac237066d1b2636486e4827704ec09b9252912f1adc44b55338a064c7aa98c51d09cd463e0b98e2c9ecb3d948c7552f87960164223552d9a3a348c31e8d20a92352447a0552ba14e416c0a78f4eaa5318d421283c308913686042806501ba3682a5fc467297d549e2b89376aa3f189430f951b8576198a4e9c4ff13a54c2e044930aaa3301741e54e9da87e037474e54d3a11e411c0a78f2ea90b0af411c5473869a0c8435286e4a62718aca6951e78602215a18dc1f1063546ae0f888270f6a51cc2e44679a9d21ab46fc4371a6be20aa1a5c34b0de21bdc33c951b058206d4a8c951f06a20664047846d06e246ac39c844701f60e528d5c6b70de21bdc35c93011de252147e7844a86e3023c0da94eb260a4c041b8434b858206d41bd86792a36547c1a8846d069653ac6cdc707120f0bbc1ca434b858206d4a8c951f06a20664989834b0e0a479a1a5c6d3058206d4a8c951f06a2066408593870aca044c33c951b262605cc047835908da18ec69894371b3646149be82f7061e13ac483816529d2093c3ad82e901fa11c4a90952523560d2aa92cba9179715645e64ba7974e15645e551aba3561f22a91cca30ab23402a90cd030ab23292483d27124ad19e69eb951f06a21c1c4838d310cf20e52483c5f9120d547e16081b506ed19962368d311c5219920dbc451036d54760cf81c2aa3706d41608d55011e546679283768cdf053c3374fb185f63ec2a8bc701069a0e3a758c45b1d6154561aa8fc29f9f01747e783caaa2702541398f96aa2304cc0958934aa1f017469a550d80b234d291ac35b17d9055e0ab8b7d246a250a743c1031d0d1fc61f387f0a597535c22892ca8fe31fc49f9523b811648eaa85c23110e53f0612990b2821f043c7e052ef846a0db419b4e71861239c497755098b6a0854a784e298e0638a2634c6cf18d1541e35884eaaa0b148427555038c4a10dc14a55018ad24dda976c62d25d9409681285cca9ff00d4132826b0576214aa7ec5c129d13abe02280df1d5d53ee0b2949aa5174a2c2e4431b904e1ed418d85c8a9f318c47044e298dce38a2329c6550ca54bce1a98c57064949d61a68326a3ef0d34a00805b23ed468e08b8e5082fb1afc35e86c10d7633646578b5919c605f44fa851d18d3468c275417da4ea1af467185f918d233743458c5102fa4bcaa7bc6df02ba1d8c43252758a1e31f2640c50b18f931a635e85ef19c527c61a982091ad913f627e89f10a1e145463449f993f2320265ac6f30df60e324f8c4fd13e232d2639c48d089527c627e850918e5275e4eb89fd13c213cc4f84e3b836649d2520c1b306e9279e5208ce093af38ec4f389d69c77141c71d4efd8e0e3bf27b2cf6107e23d927fbcff70c1553d637394371d55243e151890ea0734abc81c446f88de0c5aa79c63d0cd553c631b85d6a9df049c72854ed8b4e4052a75c1b50af553a62148bbaa23318e488c47918c7a16ac3c854d581d653523b7c45301c6150c0bd876f0ed605d439e84170012026233ec2b50cfa0bd26b4c0ed1ad1539e1a691f69d630e6c75854e580b24da2a71c65b0cc611ac31254e18846532a04fc09f0eb52a260cf8a88a9bf13ec2838beea9bb0b1407e54db900a11f2a6cc03f07e201daa59c29b2965535e1f58076a9ab0a8493f486b88a2))) (q (ReplayFast.packedGroup 6 0x3b8a442c529282d220e2dc93b090fb0d44a0247d98fb246a243dc1e717d521e631c80ab052921d612991968fb339dc41745d3a72a03cc17a44d9aa5e4762252c84b243110b6006905d085a00da140c00d09b105760068c00826b003410092db0b7e417a068c7cb019f1f6490c40cd8c5e1bf2037c1a11d723adc156845501da0a0200dc00d0266321a006c0cf003600349eb93e725860332006c00d27ae006c47e92b51139003600693d7003655fc47e92a5110501b61f390fa805316ac77440258e020d3490a401b9202091c037801b094a057401280d1026a00a403685d309db100481c40d181a201bc1d880cf12020b8c0ae92a9113621d443c84a51d8a2232252c06f078a00a2068c0cf06a22294480406f920201bc459824700da4114794814f211901be25281e700de01b401486010ba60f84ac180d129a6107494c40d1805201b42fc952b019e240417880d109d903360668e4d1df9174e06791d70d4a1ac401485f92802057444d8885111a224c43e887b1196174c27884eb110d174e2d2920510ba209c8f384c125a11296459801b02ba009495141398e0e1682014c15d00da04e429a903902ba04e429a8903138a240406880cf05e25574014806f00da220c44583ef220a41c477585d311aa3d848bb413982ba4324481815d00da009400d92a92072045c09a84f10a624f44267800d253223ec45e91a10aae217443288ff101e1d8c2b28139094922ce0ae889c914b091c193481f855655b220ec399103d0c6e28194f682bb4f5c7e5815d083a312c27888a512024f7c08b890b063623ea452c6d90d7e24da18dc0cf06a20bc4383802910ba218c413880f0e460c6c266868f0942171c49588d10be10c6e431872310ba033c17188f7077222cc18d88a491ef033c1a882f10e0e00a446886fd0c6a255a468c2c50d6e520c8298950883b01b420e851d02dd10769ea88f711f5057648080cf05e200a4037891f12163bf448888d1279e05747b086350c5a10749e3860a9223240406683291c9924069f3890091971aec94988ca92032404036895f00de4f5430085f9049a244448b81e71ff9232e36086bd1195240648093e7a7b2033a9efc06d02cd4f6638393c986a20e5282cc11f240538063188e0082bb01bc34e8697067904e609c905903460572252c57f00da3d3422e84a4a7470f9c85c4fcb80da23a247ec5291895221e47e8fcb110d4a960a38025003604d4ac0529d82e650926a1c63d2431206e933872b27c5157e1648c34894b155c2af881b257a350c1eb84a5099940ce045808720653f2e27b88849ca70d6c9d1919a9c7718c47794c358d7a30d2705c2e711b130d631e8eb892b321743da894da34647aa491c2c511b30d5c0558639052d033e0678923110a23649eb4923819e22742ac894d11b32364485c527189523de036929c91d304bc0b348d580de0d64196833710f5033e067814700da009400d81351dfd19969f39056819f248c03688e91e9a051c95492a520724a6403794d30d724f6447b8029019e033446a949106f23d749e793c91c76256429785db0cca54aa46ac06f06b20cdc46a48e991ee051c036903927b2156c485852f1c16167c61a8fcb2922235646a835b11d1382e0a3806d20724f64485852f091a2362485c06d2072236428c93d491fb143c281890a91b34f6447b88fd11f64f5447d8903001a01b472990c92072143c29884cf27be21743e2855711fe38b42b284b502e62364705942511794f7e00691a1117a4f7c9494e53825e560247ed581022e4f64481800d00da009400d8e5311f604d40b784f10ab2253428e88fd27c22362ac1c06d25b1560603681671dfe4322abfc52527ad55f62d2923389421b0c1dc9232aaf711c475b51fb8b4a47ea7dcc4a11f7155e697686ad1bcd55de1d884ccaaeb08f4a3e541b8c3e189415d9432a5cb0ae4a0d4fbf81ae0dea0b1c1bd1f7e039c0b14a718c7e11cc3354a65a5ca29c427b8a64aae706649f5c6fb08954646378859881c7038c7d280ef1f31038e07080e3224d3e4e37886f9072939de3d282789a03340462a8c84815f02bc04d445b88aa118422d9190915709c47c940119cee004445552bf818e0dda6e0c4551b81275e35f93ea89fb13f44eb506380d6117c95f44a989522fc282fc6e90d66417625e84bb006d412631c8c728ebb418c82e90490eba417a8c6c45108aa113c8c654f588aa19a424152399b5a547a83cd4f50135184e36d885d10723ae413886129d771af431e8fe919963ff475c886308261c8c077866a99971af475d4ca38d7a3ae2279ccb31a02332c2798ca2a07707441518258a05b0dfc4224f6b9ed606740d290369ed73dac81650318c5e17041308620a057054c91c41a7834e06940cf81ab20f1069e815819d034e40ea815d031205548f61a9923caae311040cc414b82963682ab7c2b724460ce29a0c4f72681045625e81149d670244759556d81ba005aab5c0c101aa127a8e9d1d30db1217e902885f21655166036804f28b113a625a84e8aad32ba427b8ae0aacb10acab24b4faad22d3c4cf84f713252d3e27c850f169d55a64c88b310a062cfaab3c45511ad142665385091a0955962b38550aac70f049bc5561807603940aa8072aabf022414d927eaabb03ec24f41bba2d2434c8b09157037643ca966d283259a4fcaa10c1b308d2) (q (ReplayFast.packedGroup 6 0x1b6442e8867104e1f1441c87cf177240a492e8bb716f626940df8b9c97734fe48cf8bc30aaa2ee2641c08111d12d464eb86d910ce1f3c432876310c61c8c42e879f0596383c8ce921908aa19044d08b1311a62db45a88279291a1f2c1c091dd03e607ac26583b7034252ec09d815e97e30b2c9b98380976f0c043718253069241745f84b9b94a62914530953f12d92d4e5318b5319a6094c5db4b539906094c5cd855517392cce5a98b32a58f168c35792c70b9150e609e9439237955fe92d879310c62d0428786de895312a45f7490b91fe242a955d2ab02163c92a2dcb3b153628c4a2d8b02aadb2d6c2ac8b36a9470464113c7bd027a46f419a81cb0552089c3c3870f0b5e12ac34a4dfdaa0e475c6fe820f294555366508ba917fe1b8c5374fdf93b60be44ad86c113d63f7c1d086dd008e217442d87bd282631b408c813d237a0cd40e582a9044e1e1c38785af0956215a5b0cb610ab22cf2485c90b00620572a6fc56529bd550e0da8e4c92bb25746e78952aa4f061471653418e0e0baa4f7d34118e2143c4f74997932e141c28a8990968b549c5a28b34aa4f141c27d8b30aa23149c701550d953e141c54d4ae38a0e13dc5714153a09a054c7a0466188ce1982658c29d25712c2e99a8fe516152d1627b8b4495572bf455b8aab14461b8c54e4c7f996231fa9f3c6bd27cd265e4cb850f16695426649850f140d53de64d850f141d539664d850719f13fee7fd8adaa95f2d742838b38a6df1b8c5e651e5a6de2db24fbd4af13ed32de8f28559196d42968528a58a86b517c107820128692d7e5af85591675537e25a84eea947043c275549d96ca141c5a0545f86aa35e4193813311fd50d61aa801b11fe0c8aa03c1b509cd4fee36b85fd02d94f9e35f86c116914f8610688d8a7bf2ce42ac8b5ca7af4c142cf53d584222faa9e8c1b30af5306e9d9837a950f33ec60d8b61150e4da45e453cf887a1bbc8d653c789fe142c63553b18d721cbc1aa86ab29f14e861b994ab22814dbe6128d1115222f549b4c253233d4c665508999166e047c7ee520185f21b048d19200a4271b0417c921299e3323c2ac8cf094f7145c28589d894c7298c53d5303875e23ea8d6c70723594c066aa854ca5fb0b8c9ec4c85974a155c5df49fb93f6321428a89dea5ef084c1018036a5e7316496dc38f0b3a0da42d04d018a223402704c3551c114b0e00d8e5889731adc37385b309714ad61b78336a5671afc63a51e5991213ec63a4497a9be300c27b8bf28913125c24480d8995731ac2ab8caaa20b47949a94fbba20a517c63549eb93d631b428189da93d7143c27b89ea93ef27dc28389d88b973eec2e552a999f2156464d4af195e2156456d52a5982e15645fb52a3896a549a94ec1e30c4515e606080c50af1412e060904a98ff4bf463f52998af606cc2a95293a0aa053c7a44c45888654342234c37988a13dc61b4bb78aae15645db497f8a1e142c4bf527597fe156460f4aef95de26042818ad295df13dc287898295b32b645775235836a0362579cadd0ab22bca912cbfb0ab2306a90ac5192449441628184f713b104560c2811495b3156456c50fb91aa5002864c49311b2446496e805f2945257e25b895e958f2b0c2ab8ac6a0d30524834508d84122362491c1e71245417e0b68c6489d315942744b27964a1564593488b8822349a0b6cb2f111605b27f6c12f02d5222e5cb8c5b187e222c9b74e3b86ae3642445c7031c762b44360905913a2155c628888b27423132445c4f727c23fb444550598a1e416271dc7030aae31443748e3a87231c1c1c8416d82da319262cc707072905b60b68b9718b62cbc56886c1060247fca2a888b822e394452f416d98ca222c2788c59211a144c097816d24e931664458b97165a2cbc61f8bed22a613dc82f8c4d10ba38b43e2929c91172e5c59690c918b60d5435c86e9165e30fc36086d910ba156462c870710aa222c63050c9972e2de46318b2f17da0c048d0885d10ce1f143e783450702093c16282cb0526297a846c4f10cfd300621a859a8cff47a4600867ea0bf1b6c3608b2e8cb3195c32c80d896f3417c5bc8b14a0e300f416b4b79a0be48d45bc505f972e0d6c5974f7384a63dca52ed53f233629741298c48a0bb15046e450538032105a7e8c2531b913f2e16d82e501b13f2617d92869ec70dd47924ee9aa864b72762c1f11f612126129863d2166212490c4eb3a5662bf243cc35710f13a6607b80829cef09240b34e738362167c21f8ef69ce306c40c94e479f9e06620bfc2ef02fd36e60f38e0a801b00347594d55801a41723e9c00d0fa5321e006954c98af0034a1a4c4b801a3d8a600c00d1c8d272600692f2938b0034a84410f801a043a49ac00d1269257e00692f692af0034a884951801a39c2329c00d0ca524de00694e492570034739491f801a4fea48bc00d263116d600685b492230034a4e417f801a05fa174c00d05d1242e00694068adf00342b74903801a4da2480c00d1fa10866006821891ff003462b48fd801a4c0247dc00d139123de0068fc891ab003496d48d1801a3a62465c00d1b7122f60068d5486d300341b442b1801a0ac206cc00d01b1122e006848a806f003401b48b3848e1a22452c4272a3122760f391a891371694361930291270e04446c24f058a0a4a445c5a7291a13048f3488783ce) (ReplayFast.packedGroup 6 0x754298882703f217bc0b686132a662fbc92e8c048c2726cc92e89ba83f31b5c83986d910ba075429888630e461eb4413864717ce2fbc603925d180a184c18a82110bfa302c0fc90d28c8f41cc36c81d510b61edc43187ad0c8e26cc4de89b109420cae2d5871f07a6178419588a88c8f075436b85312a6512be5fb8bfb00522f920eac5f9095e2c6458b84a107c241cc36c88630e461eb458f85ab07aa1c7c3038b21199618f461a94f3053607542ef80ef044a1e3c3c1855908f912be2fc83e120e61b6443187230f5a217441c8607095e15fc3238c07181616ac31e9251186a53cc2ee844f27e603bc8e046478c0e41cc30086d910ba191c5fb8c210942169c8f38b828c8f1b6442e85ab0c8e1ea44788bf50942479c5c048f18db2218c3d685ab0c7a177c034872329e630d40778ccb07aa216c3de92c11d7648741b3953c8f531b6442e8bfb0942479c5c34613936a484c55b4415841210520fcc5ab0446332c31e8c3529e6073430980ef05a21ea40fc44af8c0e0f8483986d910c61eb442e88390c024a942d58d0111e630144788c0b2582523475d8ccb0c7a494402581cd23ce177425792cc9a03180436b852f20e61b6442e95330c8f16ac4d989c1137612843234c478d72382251dca3b0db12a366808a8c8c8f479c75d41bd827a0c6c0af81b9037a4ee21eac5ab0c8e0f542ee42238b5619241114bb38db221943b1885b0f6e04f418d84e102be06f41cc8e80972b420c5954ae7968e51545194acd8fb6496a52ec3b119e925ae42d87bd10ba1f149b48a5d12d5290e5218d431729287e50f8d43159929de53b86e3176528a639187ad15ce350c5144a7394e6350c65e49cb92b62b2c4e58615188d2236665888d1869185642e87b510b63f9430a91ea979f280465c953f179d0a3e14782970eaa50428c3c94d15f944be6608a092a7e2f5a4c1c9890052260a514ca23005228a2841c5ab199618f461a824f0bbe0b14146821d28212da65b58b6716d200a45a3416d8dae05b2833c6e910a9417607794f49a8f03b46a34df381da37ca0dbc0e5036d33ce2498cf28277019c09d41098212503a740c0651d013f6e035923a92a31ae44a84b0d88da2c3240cc2a12acd06a60d48818829b00ec0a64fbd87d64b2a3f8c03f0fe13a1e01e8d929cef0b14a89415982b23a1a6b4c0eb296d28360d18d688edf06a43b749eb93d6283271cc0e7272537f6918942a802f0aac00b4df38346512a4e2cedb138900a6361802884330864a2f4d03822a17bc9008d029bdf2fe47fc89be9a071b7c42e8839104e2bf44f48af89a03394c5e84a578dbe216c3de945519ca295a51dc85d1072209c4f4c5a724b624b68d487db8762089e0f38cf482332da4a2a8a3a801f176400781e905f2219c3e7885b0f7a218c391885d0f3e04641138a070c2b011c3de82f92826528a113ce0f12a504664f4892d197a29c48ee92190f9619040dc814909620cd2007c97314e6011c42d87bd05f2504c42e8839023204f41138335001e185493e87db03f533d643c93271b3933964bb8a3b14ea54fc52643b5876a16a42e34cd39fb62bf2659ccb30a1e142c4d84cb39366145c5f24c19983215645fc4c118c72028c6f94bbf858a55ea08ac115176f082471c830b16ad2a1e14b8a8705292d5e43c88d9150f0b6c13649efa30e44bc334918a822b17bc2f9811480c30f1c053806093a71ae4a8792c51a6904560df811492af1b5c68044b79966274a08ac83b022a1b5c25b89ef12ad281612393d893df32942ac8d030cfe17e42984957a65227bc5ba86d910b61ef44ab46958b4e4084260869492af285c6168ccd2a7e2f8225bc6d70d9e255c8f48a051dfa4f64a1a8e4d096e15b42774a05a3d21b3ca1a80350bf214d46fe4957822a4ca43678a87194a155c50294df12ad281628784c5142240845024a8793f6274a53fc04b044d274e543855917f62cf464e8a6b26d22e924abcce518222d5c5df936914fd235606492be9117222c62684f7187d045608a883b8612126e368849a822b17e436b905f022a20ec4eb88d5069a222c36c885d10c6209c39189570e0e31646f782c51c9a19c40da8fbc92af150467f889d913a2faa46ac9d7111647944ab8b41288a2dca445c4ff0a1631d241dc1150bf2222c41d406f80de0e02445c6d720be14c44e9867f176d20ee08a85f90dae417c841853313ae1b6442e88270a8233fc92e8b4113ae1b6442e882724ba31d4a9989e28a8333d464941158bf21b5c82f81150a82334c44591e511aa255c41d8b7299a7142c46a488b8a3a222a46ac51d175232845378b4104a652545ff888b869a31646f794071c99150608a85f90dae417c46a8bb70a822d045b98b6d10772c4c51f855704a62d64445883a8a831b0436c885d104e1f1441c8bb90a8232842ab93d91dfa33a49518e4c8a8349745d48a6f0602094c6e48349082215046938c7c9773324c5488bd51a22155c129830119ba463c1a44bb7a3ca255c5a08b7313420ee4abf49578d821b6442e886712ae1f3c54a8bf11855255e3e2882724ba553246ac50b20cd045608a81bf825e39dc5f541158d9e17e436b8535022a47a4a1a80351bf904562fc86d70a6a144c367905f037e12d4a8386e906aa48bc35c86b30b76255c192811511a9111624f8444973b083c02e8326837f2d4c5998a630d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c266864911520ecc09d4223965228bc6a18b2a82c317bc9f385fd0b8a1b7c43187ad041a18dc0b08b4d21062d220b0c6df10c61eb49f381610dae14c4869826f04460d5c1474223849609047a590f3007a072c0fd877b24ce08a439285ab0c92441a0b0cb95165104965928b311672438459e4077801e01dc05f86df10ba1ed4413806f02da497498c40bf95362cdca2a8a3080ef1b7c42e8839104e1b5c0378531001e05b403b925d154226645a3811f1ff21afc7b8900d0d22079c7e78cf480ef2cc454d8b370d7e02fa007c06f03aa46844318077024a003c08a816104460cac6668cc50e46350c53c432ba342216c3db88630f5a0c6c5ed91a110b61ef49b4953f12e90c6e25086c10655088e8d088630e4625ac5218b9282c32edc007c6d700de14c40ea800f0bde049403b816104460c6c57d91a110c61eb44c1953314510c6e8d0885d0f6a0be48f5929f09863dd45074223a342218c391885d0f6a1b044e585ab143e405426191ea82c31b5c037853103aa003c8d088670f9e09bc10680ab11b20b141258385255e3072007c6d700de07540928077234221743da86c10c1605b4a22816115f23f9400791ea82c3049403786d71a06182a092c0770d821b5c03785310bfa417ca2293a080ef07548d088630e461b5c037853100ee045411181252a660582181c15f1949088e03b8223022a07548d0885b0f6e1ef442e87c50d8201bc9fd8b9b0dc62e845cc89a507a65264a1c422380ee073e1048e0a80ef468442e87c500ee55320afc5ab1a8618f452d900914c101de037815f039e468443187ad0d8201dc2f7820d21063f7c56d41cf8dae14c44ef953318e101de03791a110ba20e441389e900ed057e03781d50bfa01dc8d0885b0f7a217441c87c50d82089c5cd86e328aa2aa203bc6d70a622764a998c6a80df181c11181d500de045403b83030c024f9c36c88630e460c140af81ce860b2d345a48d431465073e5b58a371a862d9a0afd3e70db2155c43187230f5a217441c885b07c24b042d3948d1b9e0edc1dd8695039e132c0af830516a22dba182c3d51a8623345888253060e414c30b415f8db2219c3e788630f5a259c51e8a39145a47741ea855f060e3a040af430380de181c08a93e70db2217441c80770412180443c8227049e2dac8598b6682bf219c3e788650ec6477409d815e84470754037811500ee2ce49f386d910c61c8c3038b3d1a862234518406f80ee1b7c42e806f13262a74598811f0d1a480c582406f8d7e01dc037897d044618044cc42238dbe217441c822728aa259a037c6010446128435f860703aa1b7c43387cf00ee0c0c1828b6b1192231c51b8aa10f960b2c82c806e860b0f841828a1b16a22a8a182d05928aa28b2181c6df10ba20e440780ab0ab2089c5508b5b023e55dc8244227a582169c3ed948c84471afc03b8a9b017e180459b40bf8dbe217441c92c10b4e5234a2a81e7076233d4518407780ee27cc0ea91a110c61c8c03b80bf022a181c09286012342218c3918223197a32e44468a7284474684431872310ba20e43e2885b0d824b042d3948d03ce0ec467a8a770d2a0c045d78d43148d07de0fb87770fdd04966388c6d1a86332c61a812514c108861808694817f01dc8d0885d0f6a1b0405f929f04421804572422190721f1496085a7291a079c1d88cf5155502fe03b91a110ba20e43da8ad31fca02fc3008c6a817f079c36085a7291a51541d88cf514c101de0ea91a110c61c8c05f811500ee181c0b084a10c02468442e86c1044228042d391e7135108868d0885d0d8216ac8f389a70b564684431872310ba20e436092c1291a0ec411389ad1a8625a20b0c9db13be350c6658c3512da049612782c5082901de3038125017e0f8430081d52342216c3de811500ee256c5e784a12342217436085a7291a0eec42b84cb060a0c0c5d940778d8207548d088630f5a217441c822300ee257468a86c1027a468442d87b70942137c454845d10ca1d8ca4683bb099606f2092c1d5017e04541f086070c024684431872310b61ef4a9f8221024a0582110c353148a2e946a18ba082c3468442d87bd2a7e2e84360813d2342216c3db84df09c21174432876310c61eb411180770e3e247464782f7258252340f3804b064a045c0de4125862a468442d87bd0d821a4c2569413024a256c64592c114fe5232092c077191e1b0409e91a110b61ef434983350442218c3d683d5237a0d84a0984ab095a21943b1885d10724b04a468dcf009606f438b8255024902fe0ea80bf0942181c0b085f90c0207e48d088630e46135ca7984710635135e4c394ed14010c6e8d088630e46217441c85ab1a86494480a8411223225920fcca0b217626220b0c607017e07542fc91a110ba1ed494f885b0f7a54fc1f08ab100ee2aba05fc5f903aa468443187ad10ba20e43da86c107c2181c05f89db13be26042d582230c7a494461a82f91fca47ac80a85df0bba0b3c0e58047095a135c7ed8363233102fe8d086c1194a01dc4ad861515b501de09e91a110b61ef4a9f88650ec6218c39187ad0d8216ac11183d51a86332c31e8c3529e6177c1678069044202fc9ab81b90f2a0c6c0b092f5007601da0ead0730db2217441381d503f22c5c58a925d163a17bc58a8b1920e61b6443187ad163e00a42fe8b2083f31b5c83986d910ba) (ReplayFast.packedGroup 6 0xa3a20ac00f0a1e2ffa1eaca4d17e22f721ddc36312790ede482943128790ed629a84ea87674b744819118860b3ba446c400f801e0c145b943178762045c7094305801e0c1408a831707664c8442e883916ea2c4c51f8fc116e10ece5db830486a72cf48598b38862f003c18283171682155c1aa86b9271253e219acb33015618e43c48c112546009a18bc00f00de0c5c2ac8b64862f264459a94991bb50c160078aa516822c4c4d0811f2441058e36f885d104e55b405f91a900ef1564a4f406f9636156458b400f82c6003c03b86c10db2219c3e7806f1a3e2fc454a4223974615645e3406f82c6003c36086d910ce1f3c42e87c506ae01bc10482230c6e3f845ef422380de082408a835702c6003c03b86c10db2219c3e7885d0f8a209c688863911b23f841628bdd1d6e11c496e83b103f34b4468c41f787323ef2037c00f00dd058e0078c2a80ef003c03b8cff06aa1ae4a7c8373238a3a4a03bc0770d82003c36c88670f9e21743e287b515fa0be418b816303ee394c4d5929f174507de4bb929f14d1058e57e89bf253e2fe203bc2e7211a0d5c360800f0db221743da8afd1fca079c2f98076801f058c360800f04461b6442e88630f8a20e439181f703f204541828353066a15642ab83610766349c716841102e64944a128bda87672a046a18ce286c34dbc545435382c6088c0fb81f9022a0c145f09369152d0c1610883550d821b6443387cf10ba1f1431b8fe117c222345ed41f983ee088c0b183050bde1b0436c88630e4621743da81f9066a0d4c57d8d4314550d4e17c91eb253e130c38f8a0e866b29bc6a18c9a83f32bfc8f58ca5253e130c0fc43058d82088c36c88630f5a21743da8163041a17bc300894d0d822bfc8418afa83ef088c0b181f7022a0c146168c29214a217a182c21106aa18dc48a8e17078608620fbc22302c6003c0fb85ef0d821b6442e88390f6a2ffc1828d2708220cd49288c28866b270455f9059170d0cae32d916883ef1b0436c885d0f6a07dc5ff43058aae2ae494f89b683ef15640fb8aba844717f40b141f7a53e26e20e7cb7b04a6294a0b1c1cf0d82058c36c885d0f8a309454886e317a9058e0e7822302c61b0400784cf0b4e0c148d081d52582523442e88630f5a1c8c19581150982479c0fb8be11a862f6a0fbca4b03ee293a195d1a110ba1b04a4681d50b4e13048f38ab2860b169c0b186c10db2523442e84c123ce2e22147c301154d088e0e791e502c61b0436c885d104e4974303816c839f04641118115039e34544468d0c839f073c11142298dae182a111c119234221743da816315f24a7c50341f7809618f466594f30bba07340fb926083ab468442d86c103a901de303807683ab0be434a416382c646840e9c85d0f8a55320deca670dc62e820b1c1191925058652e925a82373f9c08d413b97ea294c7f38ab4826f25cc37189a68237012c6e785a70d820be48f581ed202a504c1ce81050e321c5c3cc84b30a7a14fc3088dc9284a0a9c9ab41198d8228ea03bc2e70c660a3a007c077001e2dca03bc00f1992003c03b86d70c0214c4a998a1280ef01dc08a93e7001e1b6443387cf10b61ef442e8119026e04ec0b1811b02c21b5c9f386d910ba219c3e7816310b61edc3de813d1152417c1e9912e82c71f146608a75197616942538e531761046e0078077022a4f9c36c885d10b61ef409b84a10236282450185a523ce26aa08dc00f00ee04549f386d910b61ef408c813707c204ec18a86071a224f9c36c885b0f6e04f445484a109be1174035885d0f7a54fc43387cf10ca1d8c4318723104e33948978bdd11ca4b447fe95450f960b2c8ce921923ba0eec0f581bd03720e04a64811b0ea504ee36c885d184e302461185a50942479c5c2413793ba2fe4637953f1745046603b8115001e046465081371982312409d8cba826f003c03b81150232328409b8161939a2824501813b87721d8209bc1190dae14c498f4119801e33240078a13027a046482b4125891a166a08cc6d70a5e18e4055840118e501de0078afd00ee2cec4cd8b4b023e1afc9018b0e80ef003c57e807702321b0417c86d910ba218c42d88670f6a37bc39187bd0f6e1f3ca0981250bfa17bc09b929f139a22544f68a09142225dc1e995450f96467490c84dd0ab2068c22a847b127904de36b853113ba54cc63741258c0204660078afd00ee046457e86c10db221743da8a57191a4a7c5014077801e2bf403b8b3b1336047c6694077801e01be36f885d0f6a461a007c1d500de003c03b811527ce1b644318723026e04ec2fe812504464f9c36c88630e460c145b884a10db2216c3db88630f5a16ac1ea910707a61c7c8fc86490bc222a40e981ad044a15643c585570a7504ee5db8076826f01dc08a93e70db2216c3db88630f5a2174413800f0dae01bc298813b039e05b409b925d168e2d9c25091f90ab63694ab64137a7ce1b6442d87b710c61eb442e8827132222fc4608b31166e2ce451892c10b4e0ed488383d303e607ac32485e1044a1e1c38784ad026e138209dd3e702da2da4a22812480ef003c03781d50dbe218c39180770bde17f49f3812502c20c1411181631546267409d901a82c71b7c43187ad00522dc209dc4a10dbe21943b1885b0f6e218c3d6885d101e2a8c4ce88cf16de28f408f85ab07aa441c1e981e903de)) (q (ReplayFast.packedGroup 6 0x4c436d885b10ba1f140a38129044e2ee434a82f9236d089e01381d282531b0436d885d0f8a089c0e94027864a0d5c00781290d821b6c42e87b5129a02ac0078105064a1adc31c8357051e12a437492a30f1212d48309529095e1474a9385651ca20c0c2cd86cf092a1f4c01344af86ae1ba444b86d70e1112a636086db10ba1ed44a6901e864b003c74586c10db621743da894d09662be2147c5fd09820d54007812f020a12a4098828f0d821b6c42e87c5095e0c942ac84b6864b1b0436d885b10ba209c8d481e7064a0bdc34a44c1801e0414098828f09521b0436d885d0f8a051c25782278ab2089c25bcbc30dc62a0a113c6c1266e089a257c28f03a71b040e986da851f041400786c10db621743da84a9129a12cc7458ad8826304c429d828e82630a3c082800f025e04c410ac51d02d504c6007828f0d821b6c42e8827113a4fe2094cedb042a04c409489c50786242a10ac2150c720c9425786af231112be10a8edb064a27243578e5a851f0a3c36086db10ba2ffc3da8ac123d6131c26190150bde4ea2147c28f15822964a2a8c24851f02ac1ab8199022e1b0414791ff158112b62d3892d204112ae6078fcc8953147493443678a3a349c2b28c00820b003c082836709e23fb2251d1a703ce40841d886db039e21721ddcc9309ee32fa1d0c0ed08f90d9e082800f27aa0414007812f1ca213048f24119a03a49dc668410582320414ab4415f82be142c27f8ad282bf2b1427b8ac2824b2e2c27f8b98820b1b0409286db10ba1ed48f5811702320414007814706ce25341d0857f2a22131c0af43a18dae1804618415f82be06f4620415f98e213fc61d4119823215fc08286c1024a1b6c43387cf10c61c8c007814702be17f430083a115fe28ac45b88b915a21f2c90c82cb233a29c4320838101da0eea1d0c10502be17f42f7830395fe223457d415f8232003c082857f0b8a1b0409286db10ba1ed40a382f923d60d9c0af811d0986405438f85af0b6217bc36086db10ba1ed48f59475008e216c3de82f92826256c38c877703f64da40de8bd882bf0d9c00781190d821b6c42e87b523d6045ca8881050afe17bc36081250db621743da894d10c61c8c00781470606057c0de8a6686071b6c43187230606325a0dec6c10db6216c3de82f92826219c3e788630e4621743cf8e0f0f964864165919d01da190431f83bb0e4104661b38105024a04641d08af3111a17bc5784119820a0d9c2e286c1024a1b6c42e87c50f6a003c0a3894d096e04642f781bd0ab22a149b48bc482331b0436d885d0f6a47ac431872310b616ac6a186c5098604621d0c1d526d228842ac8a2486cf17f40824119948a51d436086db10ba1ed48f5804705f2216c3de87c526d20d6ca12919f0666041c0e681fb0f02048a082c00f02320414ab4411b95c62b4c27d8ad6820b1b0436d885d0f6a051c08291eb18fe045ca8893c7186d046608d811915f10c6e17390c88233046c36086db10ba1f1442d81192a9a08861108ab28237003c36081250db621743da8147023625348f2422782361b0436d885d1072216c11381d506024da434a8a2083ab2aa42ac8aac82371b04960948d00961b6c42e88391b9e169c42d87bd0f8a1ed417c91eb03da40540ea9413023612ac25688f8839f20e467a413b85ee4a5209bc4a309510496007813b27aa003c092813b026e1b043008c3d0db221743da828f039e1c7c2f78c28839f130c25091eb156d04de9ea8bef0d8204dc2fe8c3d0db2218c3d685ef095d04de3609511026e2ad209dc00f024a04ec0e786c12a2230f436c885d104e05b492e8c24839f045c09786c10db621743da81cf23d6137c55e84a10b4e0a3c42b41cf8d821ed441c91eb157a2adc27b82268277049400786c1063604ec1aa819302e654447288c3d0db22dec0e7885d060253ea09dc00f024a0c6ca888c3d0d820c6c72886d910ba1ed409d431b8d82045c0978d991569049624b81250a7a0d9c5f98c030d821b645f4885b0f6e218c3d6831b0bde305a1b3c125001e156424b86c10db221741d087c50f6a051c1b393d515690d9e7f291eb008e39440e78b7b175a374c1b381030246155429fcbbd0e9d14f630081248a774f540074125824a1b0424b86d910ba2fcc6018c150942169c8f38b7e824b1b0424b800f0a7604949fb453ba7f21b0436c885d10721ed4113855902750e8608b812f0742156455a44c18d82049636c885d104e2272007c1251426003c28781251941105657e8137822e3662092c00f026e10544c8850b131e265c36b8b4f09e2155c4ca856502491056007850f026e2d021cecd85154904de20a839d0d82003c26086db10ba1f1409b89e30a1625ec3718601134504de007839d082a130436086db10ba1f14413853b098a496c09b453b873a105426086c10db621743e2896d0dc62692260c9c3082b003c287841509822ea226fcab714aa4a2460244dd9366141c4dc41058d821b6c42e87b523d651d442d87bd05f2504c082439d801e13741ce89e30c02142c4e8439d89ba0e7450344dd801e145c28784dd0c0230fa26ec00f0a1e324c1cec6c10965041602386db10ba20e42d38dcf204207b442b8105073a23844a144d79302141c4c244b38db6217441c84b289831b0436d885b0f7a0c041ad833302a23762259c5a720421f6c8d3428f85f2) (q (ReplayFast.packedGroup 6 0xd3429584df025e04ac099949b009a020c06180c105de0e540c386f30896111c103835289bf04541a68327048a0e5432584c182d601321a9d40106f505c60da8e72822b04540b888e90a5a281477e93d923d25004a2f8d790d621aac357951526f63c942208439075d05c608a88e90a61045608a802528e504561a98de30cfe04542ea83c32112517a08ac1710cfe310c1a68353173a378c305883b23d250d41d383a9074a13041049039022a0ea4019803529fe16ba260c67f02e240e426f862d022b045426044dfa07235e4352874b02e21ae477984df05c609041c4941b0cca04544cf44df8e9635e4352905f0cfe05c41be86b9062a061c12688d909be0adca0d84fb0c2e045430a8a1508ee27f230bcf3f226a0fac89946159ece513488d435386a618d41a682111c2d05c6097817086a7378c3058353107618541f7905e8c2b182c41d91e9286a16ec3838c312ad6185411e8617022a137c3328621967e15645b146178de6109c42984490142196230ac707069a475c35883af0c2755ac0198425086a0dd40ca43538cfe23a4280874b1de6378c305883b23d2417ca1a8ed50c1616ec1a6835307aa119c35186b12aea0c82308cf5307c63d5a2dac5e70499095e0fe82568acb159479744a99e1612a42da45dd84a6332a2dac9271e1916c61e583a5088d16be4818bba84af455c12b8f4a8acb43b41f590f08abf538c310453f8576099229ec6210c46024c140453b869a1c041ca44fb9e5a437c1f590dc89d3430c7ca827521c512ce61c8cc7193e13d462f406d80da12ca26fc32b2ad6213c24f44dd8c6a0f0c70b41158dae045430544c193c215644fe4207923e0e9410383ca896712cc79b44b78582306a259cf3307c63cd2036c06d07e20fac87c406d80da4402257c94918c512a61f883e720d911ee3a2838c882b3e3c1f58f8a87ab10cc1d743359b620cd448d8f48873b45948ae860f221907f60fe8f4907d23d120fec3ed03f90d9e0e58cc328d90d8635783ae851f0a3c8a64353aaba0e5219ad2cf07c63d0a195c0d725cd0c960da8fbf29d50c0ea96832a851f3d2c1f39156844f33ec2ac8c9c83a731540e942158da6147427441d392ae30ea0b1c78d0db504a6524855714890426413883924b648b4308410599ba155c64940bf884a061401b407791b20a4c96e911903b2247c9a48fd4804f137428a850f17e5003e007802716e5003e05f85ef020a01dc0078027021215fc0a390b70db6217443188670f3e1c8c3e78128820b02fc2f78077001e04141ab8e51025a049c91780270a3a074c08480bf028e058a0e9c601017d058e2da80ab04de42dc36d885d107253c41e18037040a21e446c824f04960d4c60e850b165d0416082853b017d041605f8027001e041408489d70db6219c3e788630e4621743cf8077001e15fc013814702532c8c5ba8a3f1c1e0b2c90c919d0f960e04320863f01da0684469893c821317f405f41059ca20d5c08b8127025a48bc2da89d70db621743da8b41020a2a7499d8b04820b13dc250955b074502fe0078077017e041428e8fec820b009c5b68109017f02fc0138b6c817f003c0138077020a04a405f855716b214742b28f6506ce166c0cc848d022e05b41dc839c825318e40558e51022e2d041ce83b9076231cc597410580ee009c0078129020a2174413925b076202fc1dc816d0a4e0204991412993ae12ca084c00f0212169c43d91a680ef01dc00793d500ee009c36b8163159e04a42f685fb295e2d844468c35059628c42ac8a3482c7009c36f885d0f6a074c10a855902c5085654d93351605074e0138077001e085459985370dbe21743e287b5028e074c2ac8a9f16124d3c99d84c30bde1c7c5ae41d394622c5c54d8b0328b607bc17d933b04a60d1408181d2842b2ccc0a385fd06ae02ac8449529042a085c10291c3006d08562fe8b610dbe219c3e788630e46236418282c5078a39943368b2708e611ec3208477163623144618385070206f60d0893c82c72a7c99a8b0880ef009ca4e800f004e01dcab685a710f6129a03bc027037a058cab6950d017e01dc70c4163837a009c0b141d382460d7c29f41bd804e06f4ab6950d168a0d5c70c81e7066906f636f885d1072209cab685a7159a129a098c1e71c3104a658d8507162d042608a93e6820b1b6c35f8ae72161009e007810927aa0424082802715fa04c42e281290d821b6c43387cf0bfa0f52094c6c10db621743da8fe510ce1f3c3e28e530251042608486c102621b6c42e87c5004e003c0978355032605cca128bd102621b0436d885d0f8a0424007812f06aa064c0b99425104e009c08a8beb27a62f5a084c131020a009c0078afd028e51d436086db10ce1f3c42e87c5151a1b0436d885d0f8a216c3de82f923fe51d4023941328aa07b44568a4d06b650948cd83310e420ccc8f7829b04b21fac3ca85a502124f2a098c027185504a636086db10ce1f3c42e87c528ea0be48ff804706b6466ca138380820b009c360800f1d1610547284027801e04a49ea810503a6003c28e8027051e1b0409886db10ba1f143da8147037a3d941b38e2d033205cc08b942523d62aca0dec57f042a4c742ab8a81037a2bb210ac57f194a2b840de8a6e825304140078129025e08540e9c1310d821b6c42e80270f8a074c2ac83608253003c08280270d82) (ReplayFast.packedGroup 6 0x19d600d837310ca026c3d486310cea3bca3d4c8650f52225c2fb865a912f17fc4468b9d112e18241e54897806a00cc1d483c10a7e08241d9926b11b1223631693af1b3a21eea1a885f8b7e1436a7f850c8f53006c1b9886501361ae438487631de6003c32d93b31fe21ea4220885f025e066242fc865245e50d40ca8033074e0f041ba83b510bd1ea63d4872f025e1ac435791f1075e50d23d4d22f286a16ec91f852f0f5121964328605012650d400d8427001e109466b48658036024ca1a8427001e1094019865b276621ec2fb801b06e63fc438488651de521ee1ba84391ded21963558711049235e242fc54d10ab154c23693d08b9752aca4c94ad176a12842d285cb0999213e5e68c1f06b62d9230cc0c3018a198a0eec65b0502186c30c80c903b91d162df8744901f0ad417a43ef84920fba29dc48d0a751fae6528ef919411f6e7ac917107d645e23e9c52b186215cc2ae917c895f196c2578a5f21b6445c13a8fae8a7f18b45dd853f0c3d1d4e32d875282a7054c8a047a989fa45023cac0d30182191a3c6c4af22891e061d789350c151dee7f891408eef45d488a860f22fd1d8e37388548eb73fc43a9d52d22891d3e35c8115009a03dc06180bc869b23fca7f834c8e8b18a4881861e8c974d7c332898c8c8f0bd4a33453b878219321a6c6af0a1a23fa00dc01b19060092146c5bf0a1908e6132855e8037006c502801b069a1ae48eb8d6d0d561c1c77e93d9235a39340d881b5262e065200dc025069a006c1918609047208248f4820f11fe1abc10882010a760a343ad85f90a1a13f429781e70492279c4ff86470ab227822d7c9e7133d14ee1a6801b064608e4a7391e9041e23fc0129345051a0cac29d84010c9514ee35286b1036a13ba146d12d0471006e0128607004a006c30485af09fa14bc41d812b04720824100912d0eb614ec32d874506fa023404980cb29d6253c123828d128a24e23a2c239003604ac2d780250c1214bc896836f06da43ec1e088f70c99191e57a86d910ba209c3238a068a770824100875b06da083c29d820904021d6c1b686908c9b092420745af8472006c369831f256114ee31681dc867308f419c41dd8b7e14f40ee86628a1b109c5dd401b804a181c00d43258a1e27fa087cffd29ed006e087823923d2080400d850d0e8a0c7c10786b920261ba46aa81870a760c9436a8fe30a990a3689b91931f6e4654326911c821f0a3411c91e90402006c0128745021e3dbc2128762821f1ba410791e90402043c00d831f069a1ae421290350a9a06242728395106a1bcc224451f8c7a3432146c0250c12335c012851f0472084410491e90402006c7b7850d03ce1d4c3a7828c8a3f00942d7851f19ad16be01284f1047208248f482010036143410887532642217441385af0d4213c4146c28d0ec70f0491f428da642217441c8411051916be11c8201041e47a40878745063e08442d7832b1ae213ba2d7c34d0d720e3437585af0d651d4e11c820f23d2080409582810a1a1d14104818706561d6c4948e8e8a9f439c2a745098a1228623a7c9f71ffa27e23a5c9f71c8a27e23a2c2470471191e9608e45141108e60128607047115766828ced0aba333a11cc02523ae1a94304874523d2191c35c834d064e1aac357830b0472516403d807f0d6217e412182e10eca0ebc27e852f030e107c49481ba8e8b00948eb8239081a4d12323c24b04710a3608c8b531b9240a211cc0250c0e00948eb9401061608e412685f9290a061a11cc02523ae0a34a0091e90616517c35c860909fa14bc16f82e30bf208e435786b10c8e196c3a283af07fa06ea3a2c6ab074a103c2198f61207219944d0464784ca1abc348428da8020b7c1a6802523ae47a4171945f0bf20bbc16286a50c12180435786b1051a4d142788401075e109c20f80d9254613bc0da81b3071e065437980950e8a4c84323885c8e8b54b466d95230cda212c0848ce68a1b17e4012447ba63629aa146c6a5080e541a10cd0b70db504560288083009e0c9a05ec28d052e18bca5e4025804a02f41249400817b009405e824917d502f68f494350046009404180c301820bbc1bd8186804b045410c80251dfa0db41b7850c804b0864a008025048e1bac1a6847a804b380410c93ff04320454369830923ee1ae469a80bd00491a46316855e804b08648fb8309022a539c0959401004a1b122d7d2c70231086608a82190cfe3bf4348924b0ada16bc9e1469184323bf438386b9235a05c410c93d91dfa0acc08a850da3d20d346cd80d9064315ac47e93c284330864355872f069a11140128320888b14d42864219a3d2111410c834d042213721dac6cf07691116700834d0d220c8c099812b088a47a408a853b0d8b1ae4305895f28691a4647486a50d62111408a853b0769192e35786a50d6248fca3084ee888b091c22246478f3e2d4c13d8a62888b35e4352811517d6191c358951709de06d422246478d4a1ac41da46158dda444c22544458c2a14ea05ec08d012602f406584448c8354e43084617a0aa44fc19690f08c2b3934a8b46118d9e24d42f445af8d3e1aa42c884ee8a1b144c3a544fb89f618441f383f122dd13ee8b68f5107d645aa26fc6e70b720d4e7b6895f006d081e9958a6d0a1a25e208ac115040e092c29d4207822a081c33f93d9048a2fac2984207822a)))) (q (q (ReplayFast.packedGroup 6 0xfc61e485d6867308c411a823884231d5426f41bf8a32166a019c03313e200b2019c0330422107a0aec03d29ad00ce01985f3006600b40df815d0da618c4184801b0e06124c6bc8c471166482c19c415d805a06fc36980330c620c2436b86b90eae39641aa812b1af248bc0ae8607088a3bcc34183f0888b092422243f1a4f231120dfc0330dae06fc27892690c0e30c20dfc0330dae06fc231853124d20fc401683091af2079c2a08af509b9118e303803288b708f422d4105820a077222dc30910e5077614081dc821f555c06c410591aa4e9c3134033805a0c2424d802d020a06fc99f83f106121ae472c812b1af2080422d810f13ee29ec44894350066313a087c02d020a06fc1848d7903ce043a22dc1e70da61b5c27886e9138e418449583ad1a4e27ec28989f90e9619344138cff08e23e1a20fd457005904d6206824c820b00b4184849b005a0c246bc81e7026a0fc420f8104826b00b41848d7908b604d423192051a19118e42e88391a1a34545ea8a911f82344209ac02d061235e41008e59026604ac09a86a30d424eb423141358612006c35c813511aa0cea22dc1e7095e116c26ec6d9258221744138e451a3112be10081e71cb204cc09583090d7212bc35d8af520c204d2257c6d910ba209c2e485a30c4e118e28692c2883f107c22dc68b094d107e36c92c110ba209c7228cdf0aae325220ac46d2a3d0fc61aa922f10f50e9ea1283a723350f562ac8bc2876b2f242ac8ba4875f31ec66a43a7849e05cc33c436192960fc49d143278f1210a4a8f432381560f04824431faa020362185c0350e890b0e0298082805b0d5401641158b820452107d39505e90826481844683bb143401b41538772526209dc5b91b5a3b44312412f88c6112208ac28103ba024429e402d874e00b49d881150c0a49a43038530822b00b4303801b074e1ae40168e29001e3b647f8837327621c0c31894f92396124ca23809b0e2250d420f804d1b6d00ce28c853a805b00cca1a802d0eed00ce00d8209001e00cc3048ff106e6054c3a94033874e1ae426e86ff0066511c08a8323084a55c41b04115841200d42dd801b02a6082426e85ff074e3b6435c86ff0066511c08b812f027612eca808537072e008c01a865b06e615fc13584252916154c0c4820f04960b8408a80db227e463489e84170fa22004a6191c8841f00bc32d857f2922083c6bc8247047a0b0c47e80fd01b1083e32d86af063e0c2c257820f21b2435c1f58f2a841f0ed41078f3b1eaa3c8c7ab8efb054e183c076883c841f083c07280dd1f11083e01e80730e561cb43e892d50eba026483884148277083c09d84f8806713741d38033025e14a40b54033874e1374019832303321aac7e1843908820d82185c43b07a900ce35c83a709ba00cc00d83731db21bfc1938153041217fc08b8d7903ce083c3888fc308b60c2c37286a30d420ebc21d9416861717fc76c86ff064e1c447e1857f0dc2274c2d7843f061516be32d84fb0f19116e7f184330dc2505a019c3a709ba3b6437f8327006617fc01a81530412196c00d83730d560bdc18f8fc30b7653fc3ca837523c6191c06b82990afa36d427c94910bce0e94220843b095e0ed43ed87eb08b616bc2ab8da113ca3eb426d8f7a8bcf1abc35883d506c213ec21c84ae8b5f3d547848f191eae3bec083876e89f35264a5594ad176a55f45bc44dd82a6082432d801b001e0dcc3ad4209874e1b9c104862d1f850c9e08a949b27ad083ea4c94ab16f20ee427c42098412054c1d3820f064e1b5437386b9106a3f8c446420f874e083c193d2112869083e1d3830d041235e41078323025600bc37382110d8908260a986af0c4e50d40118209064d0d367668772864f054c3578627286a008c1d3832724860d32193c1530d5e189ca1a84dd064d137e9c8824c864f0e9c0a986af0c4e50d4186860a841308241a6430d878218b4213953a86173d0484c904d285e3e720a9c01b06e6054c397830b1af2091c124823d0bee17e428085310c25054e1d3801b0bee06fc0a994352422003c4b14153861617e42fb801b06e6054c91e8327049208f4186800f0a0214c433285ae861b008c017834c82a70c2c00d85f70bf20dcc280853102a6214c007877a82a717dc18585f90a62140400d83730bce1994186800f1cd63fc44cf811502a50c362f385f90bee0c2c00d83730a621404332831f004600bc35286ab0d620d343a7903913410c2e1858323025635e410782010bde0e9c76c801b0bf20924186802f0ce90c361b986b909be1b140078ff10e210c2e2fc85ef0d9e0e9c18594df004600bc76c830d0d561ac436784eb09de164c2b68ef306ea3bdc22084390f010c2e18594350eef007433ac08d1201192e06b8fd68c2740e432543a78f520e9c33a801b0c0a214c00790fe876b45cc8bd83eb1eb50e9e33a8853074e0ed400d8373228a172e3f58559241e33fa2ddc20916ad0ed600d94990ab2213a1d3c01b0cea214c00785f71fe217bc2fc905f0e120dcc35c85bb074a0e9c04d8ef3236210eca7f9523076a30c4295877722ee11dc67e43b58bf217dc0118033005e18441da823d17d516ee2fc85f70b76008c01780350b9648fc1d78d550fa5172e2fc85f7004600cc01784250c261f4c27d82430c2113e6a4c8bb526ba13e42e543618d620d823d4d22f2869) (q (ReplayFast.packedGroup 6 0x8840078061061a08bc32a85b90c5a16842cd86f528a21d6c119856d07de214c74783cb0896481c2e988d113de054c8a043ef8c5a352c31d86591d72028403e94dc8467018422185a10dea1d6c1868221001e18b42cd945103ca006c11786df10c61c8c42e879f0b724c142be820f036606540c98095024e0884007862d00c216e46a585d90b8a05b400d885f03ba0f2c11987ab07de11ea221c221001e018418685c503ca05b400d822f0dbe218c39187a30b7218b42218471092a19ac107863b1d1e12bc03883fb07720dea257c2b70b8a006c0b3824d025a076410d444380c214742e281e502da0884007830d0dbe218c391885d0f3e16e42ec862d0c9a1bd42cf885f260a5144107857d0366110c9da83ca88870884007801b0c5a110c2258335012a12ba326c221001e16e42ec864d0eb608842e2800f10be0f2a326c5c502da006c110800f0c5a110c22580950ba60cd4257c249048611ee1108655001e183423d863b08d619ac75c84af219a43aca58910a895f0dcc1dc83e3293244ea23dc22106e6003c74794c3049e5264a54855728aa09ec1658ab8861b171436b860b03cb0184110800f091a0bac6ca86f524221d6c0f282f78c5a10a42b38569088e028406c92390d5a0a040c28df883cb17e40f2422f88f6515425741e580c20bac36f885d104e1bd43ad8221001e48442468d950102149c31686bb0ada1ddc140841506ea065421b864d0442003c030848d1b2a0bac37a875b2422006c293830d01021b7c42e88270d761ddc14080370ad615b432a80a101b208bc13181e502d60bdc08b91ff20220dea3bbc1271c051aee316840f0762171c2d18415084610dc9a8857c882b105430f40618036018229ec427006d018603082210d7602ac36b800f0eee10a492b91190a7a0ff441d47778ef61aec3bb887a8ef7018411086bb001e1b5c3bd883b8dce14d4751870923611dee2fc86bb0ef6079c427477b87c202ac137877b2a8e434c7d38f4b00863a72030c87300c214f611086d7001e1ddc36d887b0a7a10a483087892546367c81a8c57030a23648a9883b190d21ee36d8b3312b2409a29ec85d0f6a046c4a68b4480c321cc6ee80810bf2088432a883d0f1a21743da887b001e10a481a818523b63b046ee853d064e079c030828090f7046c5a28fe714c921ce0a38221001e1b9c36b87090d7609bc05591b11d4635ec1a188651a890186096806090cb0594728484f9ffa3864578483d94c65154813422180360882216d349085920ee21383c10b7e48fa192c325226120d6055862d1dc60d4441147db8c5a035c21187c125391f4e1a881991e4a049c9c347c18c5a108c23384428f534a8c3c4817e8f2f49241c7479588764f3a193c62d064d1e460859270872703b41c9478d8dbe1b6c3bbc6c12939088611080ab1e4a1ddc6e182e305251dde3bb82208f030084543477b8802101c96e477785c6061a110c2210d771aec2ac837a8edf1a7c79e475d807a158a3adc12d254d1d4e02b88228e9f09343b284490886102c02644d789ae143c28a8ad68e8b18b421492ed0d2a1964a8f46958852060c2a845e78bce3b5a110d2fd0b8a08842788139091a0e460b6850b06f72b84a2a8a6e84430dec11086df10ba216c8d58a3f0d820be43a2869514dd08861bd8de915fa2b8436c885b04422a921bdc3910dbe21748d587c50f6a1c1c31691e106f61c1c31691af06a2379c094874b06b23bf21c8c7070c5a47846f486d910c61c8c1c8837b9dfa06d41bd82b905823a3a1c8c7070c5a46bc8f0874f06a24f0c6968de708e2121c2578eb70cd60b1431d83911d1e187c6258e6c8e9f4064249863123d20bc44988391117a02841a5474ba67647cc9ed46bb8d762bda100c1ff04011cbe38392f28ca71c141a78652805b1b0436d885b0f7a21743e28f0306b60cc48cd802d1bb21c8481d814901d61e5c3b3951c8cab1b043978de8821318ec08446538c7210a4833869b0d3215342a992ed0366195432984891be91d16a2a8a948e5f515451f4727892618c421491d90c0e54ba372c0a9078e495a199d06906651b16560945514b11aeea2a8a8a8d0725fc99c46798a4e05ba33ad0651f7651545774013865a004a323c6e72835076e00d81da8c4f4cbca19462581da4daa0b8c6f302e110b64a7842c80270aa40094613833a3aba0fcd25b03f1179e1f38ec68b7746ac42e45af943628745138a2314420c042d284f71f710c7e8f4948b063d16663608b408a7b3914a72453b86a2511a092c12509ee2e32286c903260113be06b87c086a70d4c35884ee83bf488c0ef826b03c25172283d2ab1ec513e6278816f0a25137e85b86db10ba2a9490d8b1289bb0ff42008598895f2bac56e4463976a2de41e994ac88b70a8c4184445880214aa20fc1cb198619ca192c50706490d563839446861312fc132420184c2540a099cd5512a104ae060907e80330e7c00c9282805b1b0418087268037006c41d802c8037006c1aa802d06121b349588d6c820b0f2c9d7403391fa111a00dc02d083e0d54019801b005a27c472c93fd1ada04cc09581e704020414222863108b648bca1a8cd71aaa10942a9854d26b606249cd844688b718c41aa8d6d0612311c11e926e888b348c617844526963474722882f0f4a465c54c444597a6342c5478d0f05961e4220fc45b28ad) (ReplayFast.packedGroup 6 0x1ad49ec8569048205fc2838487014e4f0c234822d235a154c22093cd26060cf22b3c70727b215a416f88fd0e0e521c0bf440f8e0e103a23dc3510036482405081850332208ca0a824c846718b438393d90ad2478416f817f11fa108c11993c2881f4f6433f856905be103c0bf41158c5a159c08a847a878f0f1c05392568adb217c1a880a70452495a2b4c35106de0e3a2b3c62d064e04566fc81850229154e3668e48899b128426692d0884f109c6ce45198622126a28bc1f1113513fe05591190b3615240ca44cd899a20b21a9c3510eb507760ee864106a5041617182371fe61a7435593cd0da654d41868523020a236226fca5f03e22b42266c7cd099912fe1d28228895f186440744a79e463e2484890a9103e42ba248c1ff2ab111ee6f392ed29d237e482581b30019110e3168de708521052207d48b0ace12d49e1848b0a610fbe36b8ac926fa3fea02dc05b04350f6e211929c874712d4a82427fa03e4c3c0f8827f25161e843458dca87234bec5454371a5362bda186c30f2a150c26340844682671ba409942f784c210b2108c491079507f6355869d2361033637380cc815302a41e39048820b182c10583532aea22f4051834a805f092c12488d8803b0074017810482530db406c41258c7207fc48f83db190d00b61879324803f00b4055835704de007c110800f0dce0b9c46c8373024a199c33b8b4304923aa473a8d451af63a4415680391cbd0496016801f05ce23640f385c525ba0ec430385f3049205b485b81fd204900b6110800f003e00b4249878d10ba209c09284290dce19dc97686ad0b461a642a98b43031a377c92b41258036007c0168493107900b600d802d003e181c10885c50442003c00f801b0c0e217c107816d06e61954333860d0db2217480f87c5235604a4a5491d3175a44fc89d81ed10c20fac88f824b1e8100b6092801f24d213c4110801b001e195436c885d093215fc30685c510be083c80f91ab02521b140168a3e845f0a0497642298796546495341538f6a1f143a5412582a60884007801b0c5a171442f82290796029c09242298442003c8ec883c82a7181c00f4125888e10a441e4061814e3b8200fc15304de006c00f80610afe0884007860d0b8a04940af848d02da32cc341850b0a2e264401689a482bf006c96e813781560d5c7288791032904960308221001e48440a980ab06ae006c00f84f10b8a1d6c7288195022e049c1408137091a05b428584ff024a385493981b309cd04960af8b312a9e0492108d32b28aa1a0a0a9c153003601842e2801f0cea08840078e1526620dea100c0df1a7d054e030801f0b8a054c246816d0a16006c1bd4153803e006c2e2839100c2007c27885a10dea1d6c110800f245e166c17b808102a60a0431685f9082a103c21b8169948206520a9c12702d104d61308878803f04d400f801b00c215fc110800f2422054c05583571ca2065441190a3021650548698f4b20e2415a0a9c135003e02ac1ab826f00c215fc110800f0c5a1b9c2e281470eb639440ca810b050204dc238848d090e12540b68ea323761b7c3a2886306ea1e8c0cd8fa7214634e41a1804507f504de1ab862d25ba08041d94135803e02ac1ab801b00c20884007862d0dce17147288195021604d4a0a927125ba495c9c3821f1d2237fc6df8d45029e4d7209ac0ab06ae09bc31686e7028e149c4328137043e35ec1a18d4481a71964a70401f8442054c00f800f01a6171409a816c826f18b4223844b114a066209ac5c510be0dcc8a0949926ba0ee48a683cb2a32014c670401f8036034c0a9801f04421b5c007806102a6034c09b85310036195436e88630e46385411786cf0c5a11c4335863b1105007e110800f10be018436b85311c2a18b42e28211089604d47e783cb0dea064400f8a410b3d0846110800f10be17140b680a7009a0f2c19a41378b8a182a09ace470895034e2fc85c50442003c316801b01a610a4030848d23b20f1c09a8153088e02841d886df10ba209c2e385a329d2174c3aa874e826b086c0ec88ba81a717e40698061091a0f842bf859b22c2428c076905722ae067c228847d100e1d9c0e181c5255e0924121824b037634c49af40d380c214642468221001e18b437386d7026e1b5409a86f50df2167c20a84230afa034c2af8309286504d636b80610a321b5409b8221001e054c00d862d0dce171411486f1026a31cc0cc83c7281104d636a801b0c5a1b9c05385d304223a3c34882bf026a086c25f81da8423499400d8753081a0842114c061091a0884007857f0c5a1b9c11486fc846718b4223861f17760284006422987c23a7c6ff8e971b7e03b4228819f08fa201c3b381c3029e10346a241378b46018428c801b0dbe129c42e88270b8e219c3e7813703cb132c1bd41378f8a08849f384df1e062acc2d78e53026e479a0a9c0610442003c2e281e502a610a4908885f041e121c24a82290b72532c3a285690cb108a62e28228841f10a431684d882a70884007830d0dbe218c391801b045e054c238866b0c76083c367862d1105083e0308153090e0884007801b0b8a07940b6830d045e1b7c431872308e219ac31d85b91d1e532c21a862d092a083c22182330dea16741b982b70afa034c768837084671b7c42e88270332045c1bd83b907461a3c2e341538886006c2e281e502da))) (q (ReplayFast.packedGroup 6 0x50a4a609042861b0df49c287310ece070439580bb24f64bd484e909f20ee16ec3af83651d4d01b6036813b81ca03a4850406da70a1cc497a8767038242641548603207e16ec81e4013828e0d44178837d012611a40bf819b036a06cc77e93c51e4a064c9478437086a049c009807102de091c12092b500da04ec29085f90ae6392c212803703920c3413f830f0c06432c3ae9098861f039432a80e9071641f213fc27f01ca03a4849427f80ca4e1439892f50ece0704848909320ea09fc84a430d861e4e143988767061a070481b430f81ca03a4820430da0b64114828841d209d04ee036852b099e04ec1869055208e414407482a90e990c3618690ed211e06dc878413ba19600f409d430d865a2cba036c07106c201b425494cd09f5004e125837d012611a40bf819b036a06cc77e8f25086a09040a3830f069a3c1c1868f111e323c5491380130ee90c3618692271e46529c78f434d9e6e3d5c78794a71e350c3e049846902fe0df40da81b31e4a10d412081471e92091c7958f271e0a3c4c1c98f1c861b1dcc9318775252e041c3fa817b099e098e29b8572837f023c06588ca80630154300948900361b9c018807b09720f24a44801b0dce00c403d84b90da6008401a81be806317fc31585b3291201f41be830d0bfa17bc19c836f256a080c18793a504c6043c315830f274a098c01885b3028e0d342b98375070e3e841198c310a564584851915f210e459c2c3854319b10e1e31583da869b098c1a68632821f05fc087434d8a6e098c2358663046610542268c310a56455c8b090a322be459c0768587073e068c20b834d038d0dbe2fe85ef0c5616cc11c836d272a061a186c62b0b6617f4977830d0bde08e20dfc03711f64c9209dd13b227207dc89f407d80361b9c77e836d06de01f48f4807b1db24f6417882ef02fe15ac09d830b0c16122c0df430b9dfa1b9c9ec83870a0104ee36985b9046e154a03ecefd06da4bf403e809302760bc4185862d25390c2e06580930122362a09dc0cb012602441ca948f253901f697e8efd06de0db438385450d220e5494e813b0b42167c28e846d0afa22f403e849d0bfa0c2c393449d9aa2198c76885b482774a7423380d900fa127430c813b0b691a4677e836f02fe151497e836d0e0e18b4348929c8a8b3bf41b7870706da23f42d0859f0a3a11a42a24691922e11b42cf468f89ae27dca2a89708aef10d42bb407f8d6e01fa284c2fb0a1247cc3d8450984a649b499d44a5a356129210bc6db0d7a3172102c217040a00da192c3250a111a2e54f85591535195607480e5215917ee2ed845f250916ee035808b08ae49fa2cdc29d0e490a3e14781988af313ac27384b50af114ce70c8eb28a5f088400741d983b2006c10d4519878a16cc2fd85ed0c6a547c3e08df08213124c381863102121a22286c1f11ab9141e1a885018e0e378227ec3591969117636081e725c5104e1f5913a881f113c40643bfa4f6496426d845d29421fca19fc03f00ea358c0729092852b097c14a431186e61c4423187468607118422f915885c30ca4026824b04923e9c894833f21a50ade4e88a0f07a627ca147d34d282909fe04394c88467119c331407b805a180401685ff046601ec01685ff06fa14cc621827f009a092c124882a84ff00b403d85ff188614cc7a585c504fe093489485d5229a00fc8ab828f07320efc9f1427f8d6e0d442f88389066d08ce298867e80f7090c03d407f86a217c203dc02d0c0208dc11a802d0bfe0df429885011e9601ec2fe8241047a44a486980e70c6a236457a82b7221e4d9432a829b289a104c32d8e3920b21fac8b4407b8bfe14042988237046a08c42fe83030b6618ac11c805585c64f82016c02d0c1201ec383807f05c20cdc9d592fd081e4f642868569120e0db428382c5091608cc04a80552786146445e824b0622552ca9587eb0aae09fc66e43118b762862170c07b05c2092c9ec42e1805a182417082e30a1a3bfc2fc8a1915ea1b642cd897a85c34f6403d407f80fe01ea0ddd0711b7d01fe12093d880f70c44125802d06221a2c7ae81870c1213f4297836f202601fc1b680d900f60df412482e1105606ec444947a8d17090c18845bbaa5a54aa188c02d0c120df419484fd0a5e3d2c82b868b2145029e23685e8805b00b438380a727b20e1c18892da8b37281c2dd898a814f029c0c382f12a6a182a188c0a70a6100b6053853318860d442cd836f2756182c2ec86d1046e00b4347804d1fe60c44a0a81988d1f428c34890f31e961a3c07282e3272205fc887844d121d1a460cf90568d1f0ca43fb459baa6a3fda053c0a70b350746215854c80d301a40e8450d89e219fc27e42a390aa14320e8c1d105464c2a345ce21000a19ba341c4312739159e31b9313150d0d3e1a79403030e497c1b685668b6f18dc2db82050bad1a0636991808ceb09242eb432185be0c840bf40a78cfe029c29846558b66157a244c489088d193631d86410b9512ee21284ba8793217c01b92f707924c4a320c5b325d918ce215929c8c3f0f0c1e488fa897712ec9bc939b0a9916c631983570156124c3ad85b119e5174e1d892568b5f3fbc64f40a3814603f22b3c0a301b1029e2b380a6817f0a4c05588d91b3a07640cb820b017d166e29691f4872b1bcc37d839489230c3c24845538cb217a2053c7070d9a) (q (ReplayFast.packedGroup 6 0x44641d8842924b62fe2013c505004e096c24b418591b20b142ac81fd030a2b7410684f303a627ec12dc6d30745083610683b483ff12ac81383af1c32248c0ff411580ee0e44114825b003e2ff408a862084b701dc87f825b17990afe00d81d484b701dc12d8390852717342e9853284b708a48098c8904b621743da8293041a006c57b4293a0260c9426384c5196e1d5c99d876104bb12d41f7425b8dbe3fa427894e5196e12d48ef422980661502106d1a3244107fe0c281fd8b1a16243eb41859cca162c12d412fa6761ecc97582fb06ae21e4127834902e6364208acba7022a006c56f411586b60c3205fcd5526c200da03bc077072102960c284bd1bf101de809860523b617dc05283570dd21ad401986390156045405f9563223210840978fcb11b207fc64380770b8606142bd81970d964d4a097c357025d02fe8ed8357017e04be0c18d90817f121447b8fcb0526236412e80bf0d060f040c28c86817f23641058d5500660d5c37486b51b3a02fc21283ad190e06149a986cb0a9d0456055863923b602941ab86b5022a07f4ab5939b2692081409784bb190e3042102c0ab0c7200cc1ab86e90862153435186b11d7a1e0469a41fd80660d5c96e84bf2231045601991db014a1ba435a92a3096a1e243658fcb0526236477394bd0416030c24f92dd1cf60eca052c5ff0bee04540fe80a5041607fc21640a58c5e0d5c14b8869014a0bda0fed1db05ca07f435684292af21d14233911883fb15349bb842b1f9504563178357015610a492b84150d5a045437285bf045104de27a92d2803301ac04580188167108c0598df0826b08b414b40338c6e1adc1ab80ab006646c48d981fd0ede1a9c377820d04ad00ce15f83610dd639441ab8d91021604d404780ab0d6e00cc10283c32a5236747f18f9b1d0500ce2fe8e5106ae3644085813511b200cc125831a8067236415783571b22023c728810b06c21bac09a80ab0c6e09bc35b818304da52f42db84b50a960f141258033003617fc09b84451862051c60e436186ae364404786a3057e083446c82af06c2060c1b784211f950dbe88c82b10a990d862fe82bf06ae3644728810b041a2364125813506370dd406080d51f36006c88c831b026e165c0b7413586c216cc72d9489040a04d401b43618786109a1a6cf9b241904de1ab80ab026e16dc2b3431ba23236741e2849e861f0a04221430d9ca2045c99d87b30f6a4bac3ea889317590afe1068878855717f4303831a84ff23dc88c42578d6e175c37686b2847f3fc400f94aa837f352c32c41a58cb60afc3aa855e8227119491a40b182ca49c2036c6bd23f63fa2009c2df05e201b41f080b10026092c780401384960bbc0df81a500da0bc416f82ef07c202c411f9483037e0cd412b80b70712004c1a887631ec211040ca87d3011e044c18f856f0a5617dc2e541bf85e20b7c03683e10162051c1be81bf089a11b413f806501ca0aac0d081c10ac61dc400187dd055a08fa155c27f05e20b7c03683e10162104c89f427f9e8206fc1be801308da0aac07681470342489c3b8944f1e9e3d1c13f8dbc85570bc416f806d07c202c47a4427f85560ab41208f30837f0bc416f82ef00da0f84058801306a20e3c37982e31dfa24440d9928f02de1c0429584e309ca064c09380c70de209040df823f1c964ecc2f18646847f45947a783eb22b506fe31d86110c1637c42e540b188ca02c477e955c80db0bbc16f82f100da02c477e91c7010242fa058c1b5037e0da2036c0b100da092c79040b180da02c41258f44827722241a540b1816201b416f82f1027608fc134c24b1e9e176c1208f2e847f0bc416f80b1027601b40a3837d28521fb43f78767245208fc1349226847f3d248b2823f048a43c493e90d084d3067c1258f068277392c2ec94290fd23b3409d41a5917a02341a5413b88ae0e7ca9c80e98c1a1062058c06d002635ca036c13b00260b8c03680b101ca037407490bd1f1e02340bf846d217243041cf81a50fd23b3420c860d0c1e4e5c84b41a5a98e0904849406d80e2059c0a382ef270a1cb496a806d04fe06940478189117a0c346b38f8b002e09047c141a584fe01b40a393850e5a4b54395801305c60b7c1348ef70696427c1a681a5061d0d366b38f80834b0c3403281a51b7a0a9c0f18d671f0909a613f806d028e4e1439a87830e5602ec09d801305de02340bf88bd089a09a485e907b207e11f40d2886e84d30b8c0a393850e6a1e0c39587d124b20b7c84e90a7073e50a420c860d0c7a183c23f8269212d09fe0a393850e621d9c1be81c1151206748178147270a1cc43b3837d151201b439692d500e2059c177808f031222f46b38f7f1efa005c1208f7880db051c9c287310ece1cb496a807102ce04ec17782df06fa3bf4488846d00da069c0c4827f151206846b38f7a84ff09fc0d5830f9ace3dda13fc0710482129a036c2df02760bbc77e891108da11340a393850e621d9c39692d50e561f4492c807102ce0194009837d038201b40c4830d04fe42ac8548dbd073e50a43248418861b359c7c8427f80ca0ab46d08dbd1f1901b60a3837d05be04ec1778efd122211b4009806d048209fa09dc013028e0df406a819b036a06cc09d93850e621d9c0e0909906fa4e14398876703821cac92c92f500ca0b7c178830d207e40cc820903d2992) (ReplayFast.packedGroup 6 0x3dc872803121e2114403580db018a0e7c12490c3008603fc13b8737102e1f4414d841921c618346f5405f8bde34d2018c0f501f23e54797805f006101861f690ec80bf03e4a6940319ab21cb496a80f91e5e03d47ca8039005b036c04c402780be02940188329005a01bc0078027020a089a013c061014e5494052802700de00c4194802d001e1b8c3e382f31fce034c6784061814e00c4a928301005a01bc0138061250e4fe2082c6050b5d034e3028c90814f17f40528031065200b4037800f0bfe548a052c0a5057e00b403780a500620ca40078ba70bfe00c417c802700de0294111928702350296013806f00620294165943b04a633fa052c02d24e901be018802d004e01bc80980a524ea15041d386410f9218ec39192190bfa5482052d01300de00b408d85fd0bde029a037d013006200b4013952524ea0e9c3e382f31fce017e00d837080ab0b2c1ad8729074d00c601881d3004e01bc018805f16c20b2c599802d00aa1884007801f085255b46f885ef0c76328c052405580aa17dc05240558062009c02a82fb28e217fcab6406f806200b403740a580624f7a02fc0310bfa55b400f86050c4100c602f95212026476c013826f006218b442f8429014a08dc2dc85ef29d214fc01081e101a60284223821124ad034eaaa86570b721b4431681bf0e8a06d41a040a5a026029401840b3885218b49768443082a547c34d855108ce55043b140a7885218b435b85b30bfe1054a8f87090aa202cc0c68762814b009c00d802d24ea54941b892a905960beca3885410b6619342ff832721fe2bd475c4031804e00b493a8cff2a4a00c442492a8806317dc00d85ef006101860168c1880bf18142fe801b0063009c87f854128aa0dc2016c0310be6029401881050da2017c194901323b61764013826f0dae006c11b8061196e00b40a38353256a46042fc89350a5643cc851810f018a108406980a7023215440ef8249048e4e049cf410f8af605fc8b391290b06068c14e80eb0386493c1154061820a00c411b80a52026476c3748351004e09bc95184b50f121ea434081290de216f4030810f254e24d2094c351120e04a41c64061806204142fc901323b61ea43c484b5254608dc00d80a50da2017c013826f0dae1ba42de81330d1e14d423d90f301b2127c170836d049a32d403081da826708dc34086d106a64bbc0ee410f8d02006c02d824d282a4bbc087410580be088401885ef0a8102962f78031a756404c8ed802700be00c4099801b014a04140ea94550235041602f8027020a2bc4a2a8540820b009c35e86db10ba20e48628027020a3ffc57e41198a9a1ab400d86e90a9a367c35186b100f655bc1a9937f1aa9029601881850036404c8ed802704de017c36b86e90c5a10a4052811905020c9c9768443082a547c03d860b235e154423392550102065e0c481668063017c01886c120261934013801b06e2065c36d947510c61c8c30081fd04e219b4a9041fd8d821b6c43187232a4233fc665866b19f211dc62e41978062404c02f83290c6a1b5c21485b30c820c9c28c951f034a14ac618832b0cc900c60cb803103a7006c3454031804e017c018801b15e62bc40ea85dd15f9065e809864d00be1b5c0cb80310cb6074c300824903ce13e47ec9169022e059c29a41d3a026009c13780310cb619348ed860121aa33fc0fe81d3222107f6809802700be1b5c138912b04a61ea45c8852b22d1074e9119397030d065e809864d0c6a017c02a8b6103a6065c0138b5f04a6332c5b841d380aa0d4401385a30b6614245af4197885242dc19394e9082a15445a2824f02e6204a0c2c05f04421502099d013004e09bc31d85cb014a0464117405f80360dc402f90ff20261ba435b83510e0217c202fc05f0a8104169508cee80bf017c0824119878e15b2082d01306a21ba471890fe80ef09e48ea87a080bf009c0f8805f0c5a2e9ca5f85ae80bf21f402f802703e201dc3dc87932352173408285f7192904162ac83b919ee17d46294077862a4cd45e5936280bf18c467f802703e2391441292eb00be0ed417d82530fb20d1416284fc80bf1bcc01381f11c8a209c425863d0cda0b149e44055960615645844027803601dc02f8cd7004e0e4402a8119015618e481388871c31017e02f8185004e0e448ed81050d361bc4055863906a215a409982dd05d21e24210836f0a9d04ce92f838c820b009c1c8863906a2511c8ed805f0e0a041406b80c501aa108413f91191b3a471c1024105804e0e440c2805f23b618e41a88d91069e060c174405f830a009c3748391015618e402a83510852029492b911923b6194c05e846703fa065ca74951f03a6098402f81331aaa02fc15183c1020a20d20fec6f11c79074e31c8653085248e488c80ab11b23ce479282b10e89065e35786a10b82186c4958878817b02ac92b80a508521ba431c92ed2062188c35686af0d321a8412f8df906de24ac05e4185804e0e4402a80770a82088487f411b87aa2e7a08ac197049e3f4a013c07721fe045403b8391045202ac00d8027023636e470c818515a9046e2aa85590a22145408d92e9186655444ea411b9b7238647fe811a804f08a405581ff004e079c70c8ffd030a046e26b825d0235061636f91a50525009e1148559003e07fc46c82c5030a489401386df1cca2174238882725ba))))) (q (q (q (ReplayFast.packedGroup 6 0x27c879840321da01ac22880a51fd6064402080d3012e1cdc08787dd21d20a841a590f6813f027c847806f006243c45be87790f06351c876409f82ba423a02fd08f208e067c03894d300ca002401890f101b643b4228811b01e6439402f92f52abe438c0f0809f0116021c8779081022224da04fc00900e2423c876811b01e643940329047033e00c4878845101b6534c02f92f52abe438c0f0802d0d6202c487494d521ee4b945868189013d02c6038908f21da046c07990e5006243c422894d300ca35a439580b0820b43bc0458d6881a7002435286b101863904137827301a500b608290ed005a43ac0788f95008a00c487884cf24c21fa496a8128820b133c01690eb006243c479790ed007e07da016c03121e200b422890ec81a7189c87140b19e5e017e07a938c805b133c01890f101a643cc823802d016243b407a80db01ee100c872908f033e0044150805e81630024a6980b1211d034e2789345001102c60a48feb014b006c08680b0805b3cbc847813321d9002601890f1005a3e5406990eb0012113c08c4009814a43cc0048f2f211e00c4878858f01ea036c0828ca9298904160028105099e423c0048f2f014a43cc07a80db208e067c8154105814a43cc0048f2f005a3e54847815b006243c42c780f321ca019407a80db21da114408290f7054219a482e94a51002000c01d87dd1fd606740c49080820b029487980091e5e423c0ad80f5271a00c4878802d1f2a029487980091e5e423c0ad858f01e6439408280db0e621d9c0df94d121d106fe06280c129d61684383885881a7029487980091e5e00b47ca908f02b6034c082402d805a423a0dbc44f21dd00b60048f2f0072029487980f5298a1cb496a802c82bb05448234009a1da00c48788451211e029487980f51a8e201440192bd25aa04a400483d709aa411a094c0f1005a3e52052c10521da04a47ca815d036e43ac01890f101ee439407a81bf21ee4fd440192d5014906fe035803121e211440e990e901ea036c0df8da3260a15fc267847d237e49820e9d08f01ee43940428d690e6e02920dfc03121e2114403580f50a6e074c840854921de4b3426781be83a7011484780f721ca10bc14f813b21d106de0ae840301ee43940948f95006243c487680f5036e430c07f87410f064fd402fc05f21ed06de0ae81291f2a43b40828e411c8606dc0dfc03121e2114407a80db20964c142bf853708fa200c9318ecd25aa00b4941800521de15248408f6b02f506de201805309ca138c35985d11a6905760948f951e5e03d406d91b90072208208dcf951e5e00c4878845101ea036c08d880508fa00c42c690f0825303d40788f2f211e534c9c6803121e243b422880f501b61cac39a8783025211fa099c4cf036e411a094d259020a03c4a6980d321d6423c07990e51e5e00c487890ed08a201ac07a86670cd243dc200810f21d234c42ec93e5023310dc877410f86b20dfc6b4818711d9034e84780f321ca03c4797803121e243b4228806b01ea036c06280c3007e36ac03a85d90e561cd497a87d10f06034c333866921ee34c432f90e90c1a0684a5a94b921c6187487740d3806243c492c9261099e423c07990e508a201ac07a80db1c82390ca06848321de15fc6949081010e06746b494d52abe43a487b80d321c5041608290f5006243c42c3908e820b43d487681051f2a423c042806b006243c422980f501b604a408c803121e2114c07a81331e5e03dc872829b21c6043c4028803257a4b540ae90ef27e6061626d904682bb036c061861d01fe430c6e8826f013904ce01890f108a603d406d94db023701c407a811a823343dc08c90e501ee3cbc847806b01ea00c4878813302ba1ffc402811ba5ea046a0aec03121e2114c07a80db0c8a536c07a92bd07ba411a099d08f010a00c4878845301ea036c094ca0d27d90466042806b006243c407a82a10cd218948474105a1da01ac87a80f5006243c407990e5211e0414877808b023243dc15086690c4904660788f2f006243c487a80f502520464875412988a621b208cd0ef0116423c0d180f321ca03c4797806b006243c407a812921c60a6c16c81190c4904a602c90ef01e23cbc01890f1025204cc14385d503b104ce797815d218504a601890f108a603d406d872b0e6a49643c193e5090604662ec86670c31041608c87350f0603d401890f108a6041208cc0f11e5e00c487884370231046ea6991cc82335364875410f81ea00c4878810581b611f2033c067208d03d61f0803121e2036c2b290ed01ee03c4035845107c643947ca908f21d6021405292d500be43dc15080a7a6da01be0cf904680bf03dc872806b006243c4228908f01e23e5404280a50e6e35a487487410f061f4406d805f21ea01bc877839f2506106429b860d1b4650dc2bf8667239101be07b90e5211e03c47ca80851ad243a47208e43074a034c87180a700dd017e07b90e501e23e5401890f1211e02943a0878308a2036c2c381a30902199c02f40d38c3a4b941d591850ff9029e02192f9010a00c487880c50536398c2178a0d0c1a420487a8549283d029607f806f8492430a02fc03121e21144035806f21de014c0788f95010a423c07b90e501b60924861804304ee017c39b809680bf036c7208e431ad21f74874829b21c6187438d92e50bca017a037c0f11f2a) (ReplayFast.packedGroup 6 0x49ec00890ef21da115c035808b21e204a47ca90470202067c09f87dd021a06cc0da908121d20d940a2410d811a00448778457073e49641ec806b011600043ee829901b211b487b864508fd02c6053810d013e046c058811b02523e5487880ed013e029c037810d002243bc876845700d6022c09d90810366050423690f702560a8446b4141811a03b400890ef073e115c035808b000215d406c8537053224fa09dc44102e643c4038801121de0e7c04580052232064c1a8814121ee04ec8318299054e078c8714141911243a419b8b7882770044877806b011643dc134881921c9046e0538113802243bc21e811b1f29029e04f801121de43b41cf845702820f640a880a70226039407590e524d609a2089c0a7002243bc8768457073e04340a8813b0ee61d640028feb00d6022c004800100de4db414c9047020204fc0ad808d02264c1c874415b8002029c2328011013e054491540a7802243bc8768457073e04340a8813b100605041ec806b011643c4076940d014e199c2ec82990c8a389487b4151802243bc8768457001215fc2c890f101da11f440387672a3a411a0a0c10d002243bc876839f08ae1fa495e8805027615fc2c883a121e104ee766801121de098c20b410da1da0044877800502763faa04fd0ed002243bc0028feb07c21004086809f0277133c9f98141208d043620090eb002243bc004857f0b2243c4050840d1e5d027e20390eb002243bc00490f1081a3cbc6b1872b0fa2098c3a84031a53215ca008c0111f2a423c094810d013d0046876908f002242040ce80870062054421a90f10276024c004800125ba056c14c80d9036a43a415682a521ee18742c0415b88a201ac076858d127900460188151086a43c409d90eb07c6114484780ed0872027c04980090002390472181b301b20a640c686fd0b2634a42679047033e0042018c43521e2423c07680090061054621a90f1211e03b40048469006343d401881a30b0e070a0a0d1d11b4d00c687687710062002487a83bf208d00c609d803121d504ee21b813b1f29027e0a890f121e605047ca843721d6001404f8fea82af1f8c4028d4682a3050421a8f94828343cc0028feb0012423c094843121d61324a1f9046827710c409441339e5e04ae12590e4825343c40028feb0012423c823819f0b1a0f3a08dc0051fd60024823819f0a360f3c39b87d10aaa4a0c8764111800a3fac6d3946b0eb104362188435021a43ac7ca873b0e7a4a5c3b3811b0222420208dc0051fd60024081886b0aaa184a088c0051fd604440d98549299e133c08ccda7208d044687680051fd6002487a81a3030a4e0c823410f800a55847f5410d800a3fac21a81058a363e5207bc0eb125d03d60008091117a43d40028feb0012119c8478c4b01d6068c84085430386508c9f840f3801220a41bf8f95038e10dc0828770816343c412590e501de0924861805321da11442bf8c4d030a43d405880f301ea17642f783cb072e11f48df83d881eb15fc22890e501ea199c69890e92a36439407790c308a201ac87181cd04e211f4044829f1006202440092c90f5e1f749ab835f05a103d60778483100e1d9c05240f3a1ca43c487b866918c61c0c9db40b1a1ca43c423690f70cd20a846318e610e063e542208688814b002405290468143358c90b840e813f411c080908f033e055a02fc48d004d005601f94c4800b002400a90eb00be43c40028f95211e0624840819d004e15fc07681c30ef21e0c018946921d9017e00a90eb000a3e548478189210206740c780270afe00247208e4300be3cbc01f80e503861dd497a807507e61c34879405f800a3e540c49081031e009c8c190f3208e041c2bf8e411c8610d421f90ef237643d42a184d308b206a200ac0051f2a10f40028f95211e0624840819d004e15fc00490f101da070c3ba92f5002a3cbc2b2938c802b43c48768451211e009c2bf800901da000402f90f307d2005204cc437036e11f2002c0051e5e423c04c90f10aca027a04cc0b12102062c84780051e5e028487580271c82390c04c90f30876087a04cc03901ba3904721843b013246ec39e90f50ece251a058d08f000a3cbc01c80dd004e15fc0048d3d10d50056823819f2a3a135400a8770800b43b405090eb208e0024013857f0162423ca8e877325aa1dd494b819f0002017c87984d50282001404c40d3a1ee0a8487240a1814202c606f908e8143009c82380450afe002405040a5aa3a423a050d08f1a7a547200ad25924f60f5c00a8140813f03b400480391ac102760b293be80bf05943b2403187c643b2016d2b70e5900268479047028e05247f580091e5e013c000815121e61034041400980e2534a000c09f001243d4847803121e2161c22980f501b6021423e88031002201c96a87671be602640008043007228348618f2f048a4394163809c80130024018805f005a03c477b9206805b017c840800921d600b4847806f01ea00c406d8f2f29a60cfc395873101761d9c0e1857f025614dc0bd8107208d017e00490eb006243c402f8f2f29a6202c04fc0a11f29017e00490eb211e01bc07a803121e2036c07b80f121ca3e54022887101a61cf439f87410ece1ebc3c193f521ee04ec874837f053e071416a847500ce205a004c009211e01bc07a803121e2036c02f8f2f01ee03c48728f95010a)) (q (ReplayFast.packedGroup 6 0x49a463a86bf0db6217441c888b091a4d04175800f0dea1d5c27f810d2ad24d0ca2a83ba820b142c27b8c4d0c020eec278802709ee142c626848d0272003c66484c7098a3614082933e81e703cc08489cf0c0232ac27b8c76821303cc445802709e249a42ab810925661b6a084c1090aae009c42e883907760436aa485ed0822326c3f5924c8213155c36b8c8d0c0212ca079c0270dae14bc07984b318ce1d5c57e94550212155c5348639015612349868d94821332b427b8c7881e7009c07984c50aae05f481040f38b4e03cc63a86bf0945040e0f381ce81e703cc00d810281e714bc28186bf0db62174413934301e65154082c7572ad1040e569945514c103de8d48afc81eb46ac3ea884b25bd03361ab80cc81e746a400d81f1131503a6173810881bf3b642fb89d1141e26bc4f989e30b4a0bec91940d38bfe316a05dc60518c502d67fa850c81671ba41a640b18c5e0a5204bc909012d029601990c881430f84103409f8a5219fa047c08f18b5026601e881b0b35023e2ff802718ca15fc2fe8033011e17bc2fe8c63042e217443188670f8a1c8c3e78b971d9e2fb452f8c5d0596467490c87cb0c8a190c1c0809781da0eda047c0330616318c5cb8a5f18c217bc1298ccb18b901d62ad813680df0c1418b8e5080cf3b8c38440618b6602ca024c22100fa009a020c493004d00ee00d898a805b136c4b74023887e065200ac04d051d00460858baa801b0d5c055811510f1002e35e81630bbd002601a8023043500160738e63007a2102000d08f208e000400590f10b0e03b40d1800926e200147f58101001600243f990ec8003000400581a3002243bc0028feb21da00342dd9297030a0462006c0e501d604ca000c00121da06140054001a08e02d414c801121de044c875839b000a3fac024800b08b2068c04580090202369c5aa87591d9a005479781111f2a00b4872800d000100b60e4801121de091486181cd21c60a1407482668003002c00890ef00020a7c14d82a121d2438c87b80f508ce15fc2c2849f081243ca00ad1cf0e62043a006c6850cee034a005c01121de002c22b90ec801701bc879800b00c23cbc006812900ea3e52006c06f21e6002c0308f2f000a003405090ea801b01bc879800b07ca43b2005c00b21ee00b487481a100de43cc87a801121de022c0028feb00020104797803b01ca531404c872d0e620a9496a8767001a005405281b31f2a163c84090f102b210f48754041805a43a404f806700820a7c0954041801643dc01690e900de43cc0d0801121de022c3ee877124fe1f8c004893d01ee2df42bf90e521e249ac1ff809721d500560d080051fd60024094829101ee070413790e506fa19f2005c02d21d2068403790f3002243bc04580051fd60ab400590eb002a3e5402080df0252023c04c8f2f014305ac2b0409980ca0262047c0051fd600547ca80df005a43a415681a100de43cc00890ef0116023c797806524fe0534823408f87c2001400590eb00de0004029816b0105005600590eb00de43cc00a808f00ea3cba047c3f5011d026653e94c4802b002c875802d21d20ab403790f321da01ac00a808f887a43c200ac01121de022c076858f013250f2005c02d21d20ab40d0806f21e60044877808b000a3fac00484c9002a3cbc047800b05063e54050801121de0e6c0028feb009200241de87e504aa048a047c01121de022c03790f3005a43a40d082ad002a3cbc0028feb011e02847ca80df28d64db2050c3e100de0014260408f802243bc045806f21e600b487481a1055a0054797808f013f03ac0954097802243bc1cd80051fd6132402483bc811f0044877808b03420ab41cd80051fd61324024927f0fc60ef200ac06507e6039453e8014805b01bc879801121de00147f5809721d60124264839b011e3cbc1f9802d0029023e0028feb00de43cc04b90eb099243d40048001013e43dc44488bd1f2a023c14181032101027e002809721ea06d4000809f08ca23440508eed06d1028600890ef21c6183c87590e50492430c731879b02ea3ac204bd0f5013e025c79781b50002119446890e30022092412590c321ca028487b8677058219843ce8d308143073400890ef000a3fac3078837087a3e5204bc06f21e6018407280051fd600ec87a81b50002027c23288d121c601bc87994c50e5a4b5421e8f95012e228c274824721c9027e03790f3002243bc0028feb001243c409480ed0b1e3e5404f8f2f007602841fa94c521d61cd404cc7830131027e03790f321e200147f590ed013e43ac0ab93ee813f1014125806f02523e5487a90f121e601d48768001011a22f487b801121de43943348dc118c64af430293f3099e4c446184075800a0f84260406fa1ea0044877808b000a3fac00490ed00d6115c03a809f21e204a42b280ed07c63e5403790eb0496092487290c3208e040405890e9111243dc150866904a20f4c32740b181da0044877808b01e611dc053c7f91ad21e9a04fd0f5013e004487790ed073e115c035808b000a3fac0008e411c8611942c8849f0cce01bc342867721ca43dc07582a126da4cf476692d50f5e106428d860d248a3e545a182890ff2488c8744075a1ea00147f58009014e02c4797803b01ca01d439692d5017610f408240bb801200147f590f501623cbc01d80e500ea1cd43c1872b0176) (q (ReplayFast.packedGroup 6 0x71e74f80d3011d05b67278eef0bb63b4a081cd4501eb3a7c069c3eb1d2d02ee11f8e90814b097c9ca8846812f18e4055842507821122047c0a5011e17dc62e407b803601ea047c08f165a025c05286e92782009a047cb9714be006c56882fb28e2023a04bc1c70206029405d863914be034c5f682cb01ea46ac25287d510961f2c1c0919d055a115404b41038c6a316a069c639014a034c012810315a231845cb8fc914bd040e05286fb2809029600d8ad118ca02940e68c5b0a5e06a442e882718c2496c1d885a70036386408184de814b006c5688c65039a02940b681a910c61c8c62d8c6310ba1ed441394551c32079c0378a5e814b073462d8c65003e31940e68027039e316c05289d10b62297a0e7c1a910ba006c3148c5b04de009c8d58ac7092610a442f84d8839b171404781c780362b420e2c21307e107068cf8e5308b60cc20dfc5db000102ce7cb80b311563e620dec62b0ce906de1a893551e49004e00993c8836708640d4c6df0352222c36d86bf0d7a17e466241a98db61af436f81b3035253920d9c6df09e231a20d4c6db0d7a1b7ca7b8c9b042a155c006419383421154076836b047604ca0c7cb070c290636a98851d236a51220c4c141065d029e34c86b728f9000e00180a6830b000c5aa417d800617ea0b1c00312790576001902282b7000c6b44159800628320abc0032715054600194c8829b000c929414580061c5a0a0c0030e1d04fe001870a827b000c9de413b80064db209cc0030fb904de001927e8267000c99e412b80061c62094c0030e25048e00184b081d3000c40840a5824603a40f880a514bd03a607485f300362b2c24987611c222b1a074c5f30246006c10b885d09be03a4630412380362b440a38c3f262a047c7ec411b8cb608cc23384312471043e2c88026821b07c4800402988de465a006c00d19da00a43048c50801b048c0148c51001a180466e400d801a5154540400d801a00cc66e400d9c32079c0148c510bf22f0467182fb0d7a3fa48ff885d022e1f140064029821a33b409b810d19da17dc00d8aed19c604a4609802905f62f02014c10d19da00a42918caf2afa31f2086c10f19d6043460985fd0235043e0868c13021e17bc08d410f99c604ac36f88670f9e218c391810d182600a40a38941021e2a04019811b82523372087c003059641bc8ce87cb2a8a0a2c07684730379043609586df10ba0d4400d8aed1782043c0a9402998fa006c57689f5023e00a4676812b24422f02014c01b13ea2bb41f08133195e31f4250811f0236304c08685f7275614b46718ceb00521ed499d8bc080531b0c1e9812b102a20cc2708029027a33a403e8b58823731f408d81378bfe3372099ced9004d04ae0958cdd190217fc676412b89e20434609812998fa046e08d81290c0a33b2094c01b0236009c576945505562a02052c2e70149046e00d811b19da33ac57680031c32079ca2a8a811282009c90f817d11b21b6c16288671d6e1c8475c87cf08e20ab422a838501da06840af81471279046e00d8aed0c12046a091c01b15d9046e62883b90236079c0f88a810c720d5c46c855919b208b47e1411b9f622f02059cf971cee09d486340ad822e0032045c6fb08823bdc3c8819881134d1c56840038036022400188b90dbe23ac08d84c71249022642e801b0f8a22e476788ea810f0cf415e833a800725840018026810b44f484f837f2249000e35a86ff0006490c8d8808b010a02243748715015635d40598d8880071bfc04580850112000c38a932f1aea399c21a94210b3d000e091801b0dfe4c2445c8ed9027604e47e186ff000604cc094812a80071bfc2bf80ad0006021c9dd88851c7e156c458813f1d9e0bec3e387c905e61efc3f3841b026e2304477890d0d8e0d6c3e1833323d504de04480850c621b244ad8141026e23cc6eb89328283021404488ed1bae318a09fc08b010a237446d88df09ea10cc21f8fb48273021404481391db222c409f88dd11b6237c27a81410bd6238c1dc928c827f38fc2ad808501123b3c3e387c90fce106c6ea813f11e623d447688ef026e17ac4ad413f810a022476787c90836375c04280891d9e1f2420d8dd5027d04e609c812a8283236c46f8087010a256c1e98fb3031a422a09fc6050bfe254a09dc529027204ac45a4139917204cc08f811b11d504ce0428089110221dc43f8ecf0f92106c6ea8dd7111e17f444c4129823e046c4508de1025104ae0438089114e237478b81f10bfe244a094c0850112047c13e811b11c5048e013870712c204342928529004a048c1a880150252229c44f8877023e046c45041298116022492181290dd21c543a1874901673f5405941298d6a46c2091c10d0a4a0094294812b116a09bc3838351002a04a47e1862d1bc224640918912825704342928025117204342948525004a09bc383812b06a200540948fc30c5a378444a8123111d04ae13780850112047c13e811f0236043429280250a520d4400a81290a0e238a094c0890e2a4cbc3a14123810a022441f411b9bee3b3a08cc0d707b5032629a85131d45024e318932c8123024404980c90196524a078c08301e2065208ac0930a79044e891913b06fe4272088c5d51d79043e1ac8ded004d043633f802682130aa40d5832d03ae4b82082c01b15fd03ce99f8105194213c401380f3020a) (ReplayFast.packedGroup 6 0x4a0c3fd817525ea04f46ac8d65033e35aa018c009000a1a5c34d8eeb08ca124c21884eb0061005ea3185e6801300140208009000a181c0478479007e4b5c37886b5002d00fe23c80050c0e002437886b51ab6005e2cf852a80173afc76183eb1a9900262788042800f181c0474005807e1cac00480050016005c6a28007011e17e474f86691d52000414e80651bfe05647528d311d221e146df403f8012005c6a280bb011e3a7ca3c938529b213b474a4007817600246a29479002e023c00580050d6e1ad435c8aff049a079c2fc8001053a00fc0a39385000e1cac658926700ad00fe35c86b51bfe2bfc01f81df143251d44ce403f8d722bfc19480990d6e00fc70c8d14807f1ad469140078d722bfc14e93850e661ebc169872b24ce1adc003803f007a51b491b8fe50f721e4c2868d1480af09bc0638d131a3a015c2d281c9021a48da063d475044a06cc8fe94768173285c08f8ca4814317e40474043a322009a00bcd45001203d2005c0bb1ce900160048e9f047a02ec0048d4528f2005c35b86b50c160f8400587551cea387c72e8043000a3aa402fc60d0cb5002e35b86b50c160f8410e80bb046a39d470f8d8f0e6a1e0c02f800b04e23974013857f20ba3aa4a8d844d08f9002e6c787350f061cb438e872b24b200f405d8e75014200f405d8e750d321bdc3348ea929c611ac74d8e9727ca002c03685ad03f5017e35b86b50c160f8470f8d8f0e6a1e0c39587d124b200f405d8e75046208d434c86f10dee017c306855f017202843348ea92a3611ac23680cb1d363a5c75294b927e63a5426784dd0ab902e634c86f704de08e2050d2b9017211fa02bc6b70dee1ae4a0580570895017e35a81d8802f35140048016808700f435c866915fe0a8435b92b927c607c439a8c8f0f06156482e40178bf2071a004c027091a005c00486b70d6a023c021860b0bb2017c6ad8fa91a6e02ec6a086b70dee10f400e8d25004e03fc24384950e76519497f80d928de0af469d405f8012010c047805f01423a8a021c0c90086156c6a280090176387c6ff8e751d5200f407281a305420c0c06381568193005c00480bb08ce16d44944043802e03240218017001202ec35b86b50186035c16082b9057a127c2c8860b1c6e3a2472a8ef51cde17641b394b11b1a183c21a8ee48193002405d947f0499010e05d8f931d4a06d41bc40179a8a010c20380c90086005c00480bb011e03540a385b501ba03861f38e9681bb02ec0708e7f01ba3afa070c0bb01c239e46fd8e8d1b76117c15680e881c30194a29872b01ba3ab47028ecb08be056a06ec43d28a61cb496a803d01fe35f46c98d6a81ab1ad429a85310b2211e2064c0430012388c203808f1c560f9c7138431087a38bc6b784571b6602ec70d829f0d6e1ae40d5814b1b4254dc6cb4043802e17e4004808f00be3a8c0478009017602846a08d491a9e0a7c03583e51a9a10c421e8d531a4a115c02180e104ee205c0d08d328143023c05d86f90d6a1bdc1f983ed1d7e39fc21e82971b0609dc1a181470141017e69b8e2b07da38d201cc0bb01ce03746bb40178d6e1ad402f860a801308f400b8e951a8a019405d8e7501ce1adc35c8001053a0ff480b8e970862034c0048e9b007209bc22b8343102e37fc0dc881c802f3514064823d000202ec73a80e71d521adc34c86970d6a55d474b83e1002d032605d823d1cea35140008e9701ce00fc1f3808f27c617e4203872b1d4649642688ea51a623a44064871b1cba0bb41968dbe81933a8c6a280bb1cea039c74d87f109aa36fa05dc0c91d2e035404783eb1d3e035404783e700e202ec063834301a73a5421e8d7a8177091c13780fb01a6092c0bf80d5011e02ec35b86f90de21ad43429483056a245c33e926b071e15fc9798661036a06c4298816710be051ca8c81071b0634941f38d80820f1adc42f9519289e066c0478699086a14fc0e481071a9e38ac70390711b8d041e0b68d371a9a357c6958d2f0732012c083818482db0f9c7138fc51c09034e74f824b01aa034c04740fb837609bc74b82af012a035404780bb0d6e1ad437b80c900e203741f383eb07da03ec7618eeb1c6609042988447028e4d9c1d2872b0796499c010944102d903ee157817f01aa02ec35b86f90de21ad437b80fb0d0a0bd4a41926b08d64bcc22481cd0a61061626d8184839b059ca7f95188377387c13a8e5c82ff035435b86f7003905b6727816d24fa3bba06ac0d5010219e401341039d4a136c6df40d587c21ad42fc82410496091c6ff80011a8a387c07281cb007a363c395926701aa031c50c40d59a8a37fc05d82c515ea36fc33792e10e41032e34d81d08193092c6a240c783ae36fa05dc241049607342fc808f0176032c06a81dd020502ee05d80c723d205fa063c1cd0bf2023c12581db0176031c06481d52ad6040a064c1cd0bf2092c064857f048e387c6a281bb1bfd032635a80c883bf053c6df41db85e202ee0e685f303b61adc35a81df03c603ec6bf80ba83c707342fc808f0496040a069c0d31a89077e0ef81db03c606d423c41e385b60de20efc1db0d6e1ad405d41dd8d321a5c48b85e883b7073434e849a83b3196ca968ea8839b1ad435b81cd0c161bc4778802683af35140a78dfe83ab1be428e872e83a7344431e8d14839f341c28f8d08839b092c6a286850c0e)))) (q (q (ReplayFast.packedGroup 6 0x1b411081a910ba20e43e28827004e46ac05080cb003601f457e80f724b618fc31e81f303d622dc57d823700022acc93e8fd104a61e1c1cd8ecd0282105c18381770691032e0368221035221748d58104814301b411081a910ba46ac082806d003608840d488630e4619b433580ef10ba46ac0138839104e0df403e8afd01ee3dcca21406d8036028403680cd003e0ca40d4945510ba218c4338aff104e1e7c3d687230f9e467490c906b0f96068407682ad08aa5154013857f156622dc09b813b026604f497f92d50efa1e0c23e80cb0ca21af42d287611c8a0f8c49d85e08197496c12988711bad028600d86c480db296400d8a2b003e06a443387cf10c61c8c0668a9700da0b3c1c280ed0ce101b6066801b003e06a442e87c510ce1f3c52882fb01ba009c2bf87b52676034c194882701aa38640fa81ed115e2a5c06c81890252218c391814d01be0384065866b00da11cc0508a928197033400d81a910ba1ed4528933b01a622bc70c81f503da209c06a812b0f3205143b58a970f8a18fc7318dd3019605ea070c66d02a219c206fc0d9115e0bec06e814d02561e6409f87df0ee20e0c1a281c304b2047c92d8a71077903761af8383033a0d1a06cc2c906b903562d481e50b8d034e08e837a819b035452880cd01aa034c00d87b5104e28ac06bd33b152a29bc265925a81ab006c01380cd2356034c41c882715fa496c1d88c9908223f4455940d3804e034c249885f0c0e1714107930e81a703343738629188e46ac249885f0c0e1714107901e819b21740d4801e8197155c1bd4043811e1bec37691e9013e010c77e93d902e2005419a82b311f9032637681348007000ca0a40c7a3d2060c18f848b0a8e4f0a05dc4f5011d0096383867f0a4e1e5c011cefd0cfe06d40d8802500464f0a05ac0df12e502be0f880b48007000c88240ad80060442053c0030199028e0018308813b000c428409b8006191a04cc0031ec1024e001941c8117000c6fe4081800646c2032c00326a5018600191ba80ab17bc57d400f80aa005c03280270006003c1a88635235a0d54354869f0d4e1aac00682570dde1e542ab84372786026c83c84b72a861fac05785e880ab005c02a800d0aae018443387cf10ba1f143da801b006602045378b41004e0c2c5ff8e53175101862cc86da80ab005c2d9806529d210a4019853f03c2022c25a89d70db6005c2d9806529d210a4019824f0c6a006c013830b0bde547cab28173012601845598ac1154a015451540618036019400b85b329d2093c989885d085200cc013830b0c6a547cab2817301264bb408d806124aa02543e2879f1ba62e246eb8a50812721743e28aff1ba62f82045c00325da1b9c8c2844281032b847f28b4080cb17f400b402580061c1c8d693d906a23bf4483853b036e1e5caa19333001a39c42cf809d0aed005e00f8017011e006c6128af9004a003c30692f110ba216c43387b50f8a1ef43e78b0b1fba011c5b686c103822f52012c50b1925005e01280170442015e5b68a072426324a021c003011646b200bc22127562db468a86c1002d010697e8026804b00941108af8807f0cd40474039a776009a01ad3352676079c056403183ce002a00ec2e3003620d405587d3030d005e013870727b2004c5df859e8017468c097400987723b12003c3b9011d001600d8af88007000c0038081001213c400286970d6a1a6c2fc82431d523a5c27581bf13d5001e0478009000a000c05d8ea91cea0a840058e9f1d2e0f9400382490cce387c73080d28017023c00483e91d2d00267518009000a000c05d86f10dee1034003810f0d11001e00280030d2e1ad400340098012000c20586b70d6a002c30580050de202ec0498026801717640018249000a02ec1218e1f1d5236fc7528e75000211840d6815d1bfd002600280bb0de21bdc34480030d2e1ad4751840d000f090c0534005804e002405d8e75000e3a7c077800500061adc35a860b048609242ec80011c3e3a5c14e81cb08a2048c6ff819f1b7d002600380030de210342d04007891a000c00280bb1cea1adc35a808f0492182c70f8e9704861764000836728de35ec069878f086a0e641f293751d363a8c22b859102060f7a002c4931d2e02ec0018005081a023c73a8e9f01de199c2bf86b70dee01ac22883e31d2a014c1e58f691bfe0e942408447100222240ad8e90800b3a7c7518e9707d2001a001c0030c0e0012001c0270006023c00483ed07ea00142498ed2801300140208003011e355c1f48d4e80073514047800301c2023c00b8009000a02ec35a800b1cfa3afc2c880e70cee14ac29a8ecb099e051c150845f1b8a3b746f28009003a065c6c0401d8dee025439c844880073a5c35b86f7003a0194047800501761bc41f580310926024c70680392a5e3b7c01a839708ae000c719803f029e3732001c0351c1a02ec7428009000a199c35b86b92816028c00188bd1d6900fe70680bb1d0a51e40328009000a199ca2980030e561ccc75a87d10f5e22f416084192966028c30682671cd100e670680bb1d0a002435b83a5086e546480b80fd1b5238cc45e81551d0e3ad2018c031011e0fac74f4031811e0fac018843d00121adc73d86f902d210f401c84310d6a14d40a380090a561adc37b801d000a14dc2b88489053200fc3438d86807f00e40a3806508ae) (q (ReplayFast.packedGroup 6 0x6c008807701621ee43c9855700fe02742fe800525220062058c5fd000a00ec99a81f10162006203bc077003d02c604e855700fd01de2fe860700ed02be006951e8157047c057402380464f6203dcf0720ae025c8284077800e0012011c02300f500d6008801903e201da011c3510e0e15a401a802280f73bf48f483211c9a08b403d4099a2a202848ad40438036004200ac60900360d4400a93d91dfa02dc02180988153028484e82d720a101de00b8011003201dc01d40a59f4a449c13b90d0814741540a490a0811f0f4404740a187ce023a04bc3ed011d02561f2808e81130f4c047400d8852003203fc6e9001901e6316811880eb16cc0de406f83e217bc002c0051a2d01b60028d1c80cf00147f84057800a4d2a02ac005185d01260028d22807700145f1402b800a2dda00fc005194d005e0028d2080130b7c1778027002e009c33f8005003600441718019003e345c0138ca70a4e023c0048be2803f001417885ef2a5900660028a98802f0014653801b0aae19fc0068351063e12d425e9247018e14c2008c0051601003e0e981ce800b0014019800e800b005c0088a07002e00140088c932a12047c9108bd4802f003c0198027002e06a442e87b5000a006418e81171ca2003a00cc017001e4bf40f38e3b11b24d641208336802f003c00b8027015253bc00c400f804e007c002802b001e079c01d9475162500ee00f802b001e079c00293350f76219c00f85ef036500ae02a801f0bfa00140d4885d10b61ed43db803b17c20bec99d8117017218042f7808f1a3601240c68ec9199a01d401540498d7a347c2d584c310ad00ee02a801f00761c1c2ab800d0dd201fa01dc03b0352216c3db885d10721ed402a801f0bfa00145c48a592676047c2ab86010bde270c00684c3098e30a410a8fc121fa30ac2ad802a80770124473803b14a101260d488670f9e218c39187a310ba1f143da8055003e15fc00282fb2676037406c811f024218042f7808f0a16012426584c300ae1f2c90c919d01da11540ab816300d60fe202bca930e3e2a52024c01f035221743da8005266a18d42f780552676048443387cf01b20bec3e285fd002218342d98049067220c42ab8bad069200341ac817300c637e202ac01f0bfa00144908a6f194a2ea417d80550352217443188670f3e1ed43e288390e461f3c99d85ef19363f04650807d17fe03743e580d92432467431d864301da4fa409c824f0e6e146c6eb4055800a007c007845d168100ee19481a910c6219c39187cf243246743e5906b055a064a007c601001d007e0088c93003e004401d94ab002e009c0028a9100ae2db461284990d8247b468a403b803e005c01380359dfa4f64aa1848d2785007e0138005002206a442e801f06a23bf41ac815317a9007e0088c2500222f5401a8005004e007c08b9511011e142c08f8011024204740d488670f9e21743e287b50f3e216c99a82fb1522255406e81e90aae132c261800d042a32fc35f93cb0b4600ec6e9817302f606443b4809525ea04a413d865d079a01e201dc24f04a653a468840358022001400f811f140d007e0d4885d0f6a001499d801117a9001600d801f15fe00140198ae11456009c01a830b1582012401d8601011101262d981a90aae218c00687232aa6486201dc01b006628ac55291a110ce1f3c9cc906a806b006c00f8aff000a00d4013801b15c203cc044850f242a00ea01ac01b15fa00cc51586df10ba20e45598fc100a900ae9a4894f006618ac2d9830b0c0207142168203216a17bc007861f061e0ce432086950d4621641a040058022001200fc0110bfa001200ec0c5031d006624683230032049496e4019814221e2008c011003e06a442e88390b4e01b400e8e1903ce209c0b04011803a007c70c81a910ba209c00888630e461f143da806d006a01ba008c01d0262019c024801d003e06a442e87c50f6a01b404b8147006a21e472882610022049c0968ba5076611c4015808f003a007c0d488630f4621743da806d04de142c1dc85571c3a0fdc1fd800d03ea07b41a184290146006417f811d0631028e8a4843d1f45025e036863900ce0244024801d003e06a442e87c50f6a1b5c1ab80ab006a029c05887090022057c47e85950d2a3212033ce0b00d900ae0368e5100da007400f81a910ba1f143da803501560d5c01588630e4620e441386390dae045c093812d0eda079c43c80c90102025c03380a181560d5c0ca8639091a3654191844707663d7c30e9030812f02040f38879049e236405583570c72123c051867b076610448188dc900df079c46c82e700de2f72015c01d003e06a442e87c50f6a01b401a89af06ae0c540158839104e2ea408f868d0aae12b40068bdf078e025c21480bf04c253f200ec01b003e06a442e8827003a03dc0f3883915fa01b42d3816080bb0a34643401d80da1b9c00e8011020a0274013401180da007c24881a910c61c8c42e88270cce01b4373808101560d5c31c86d701221c2405081e711b20c14162866d0c7602f44298199032a017400840a181560d5c31c85c90b9a168c1d880a525ba0c1422488fd041604540c08194803b006c00f81a910ba209c03682e3015623640f380f70b9a0ec492b801c80db033406980cb00da088405081a910ba1ed441380d701422942069c04900d9032e00d8a2b0143) (ReplayFast.packedGroup 6 0x15402b89df000e007200bc00100aa00440108eff0016283c00880211dfe002c00080550036262c02b801d200e005a010c0010016004400f8009002a164402c805700e60154029857f00364a0400e80211e9a008c053805b004a012c0548f451e0e136c65f800718e9008e00080570cb600d4a9540218002015400d928100ae014c4c58081000a016c01281f1140d007602c800100aa015c96c82b7228d00560008057007d004e000805500ae013400d85611f9e00ea008c0110002015c02a804d0036158416180150056007c01d4011849600cc000805500ae01340388059003600442c8918301f20a3c041805106ae0084009806b00ca02cc1358075003a000402a8057209e453c26d806e802701640008055209a4e3c8019143005a44ea008c00100aa015c026801b27d60a3a000c02300c601a4000800b006e0004022804301760232000c03300ba00a4004800100b2011c2bc91c709cd000602e80290026004403d80010ac20242000c05d005201ec07c8009011e471c03b86a10d3e090c00580130226004400f8001012210c421d9497082a0214030811b02d600bc0c5807f04d6069c88f914527ba0b348844091a27244841bf909a811f023c013407b82de004c03d408f80a6167203dc00b022640e415b4013849609040b79039002601ec000832d13410236044915680bb11c402e802680df451c1618f4480d30164013406380de009a00ec063000e01a2002c0b50009005600a801c80ff0054231407d802a13ba03bc843000901ce00a831080df395c002406d802a12ba035c015176901a600a94aa80cf00549ae4065802a52a2031c0152931017e921800480bb505c00240599db2001202bc52500090156294800480a71bfc002404f8dc20012024c6cd0009011e3658004808b00546064043802a2ffa020c015158100f600a898c807300546124037802a30a2019c01506e500c631680ae805300143048005005200e4018402980520924002802900663a8400d86e10bfe00fc0568313202d00a60028605000a00dc02185f721a23d2401e8041039600a48504043849600cc018905502ca402c08090d1008e42840cf804122ba00dc0e59127053a03ac7ed915480533d248ae9155073e115c01480e500e61cac93387d10ce6106402f91648083455486880370396002c020912720aa42840cf80eb02fa459432d94810e36183489f902d2219010600a91550052092c7a4803f086e3e941a18d5904de1cac25792670ce6459201bc0010486001486880291e9209042fb85ff224e514c395872d0fa24b548aa803f1cf6525c07f8fa5011a016421b8441006e45741cb83a908ae106402081a50eaa0e72020c60d046a09b432d839c807755cc0cc80531cf6525c37d8208806700142fb8032806b003c00387ea806745848aa8097012a3d248a5824b224e00cc1218249086e0004868915d007601042cd8035227e0b0415c9165221a0e742ed94b0808345548b080971e92090c12490d1012a452c21b915d007600040e5824b224e4284075800120aa185c0cf82c102fa459201dc01500760ca422b9161012e3d24125912700020a7401490a101d6415430b84d51dba0de40d890848077458404b8f490496449c000859b0f16473c850814320a900d614e803501d6428201ad2ff0b7606848504033800a458404b8f490c0a092c0718fa5224e01ac12490d1014a090c000829d03960d9c66187250ce6023c8b2865b0c1a00cc15d82c1221a44fc0348363108900ce00a832900020a743318e250c96458c89f81af0a720dfc8504031800a00c48b0800b22aa025c04a8f4922960134161824b1f4a181412182490c32449c00090d1083e4592018c005004e00cc2bf90a10062402c014801b0bfe525c7289055285a067c86883cf20e23e94a0c8f48806700c401f804d2ae500c600d8ea122aa01ac015914b007e01349df824904963e9412190a120aa036c86880a5224e0114000819f053a0d9c0478816805749c47e780050dc2173c0324029a1424a4c0028609002a006c051900b009e051c9df804d1d32030c0608fa5224e5054940810b210a03c41ab837704ca44fc0bc910c804b433c86680a11e51008e3048004803f17fc00240198a2e281a00bc00712d900560138005013e0052009cf412282025c89d4011822602549af400b8bee0012004c605000b010c005804100160d440248667000a009c383830b00463164009859f05be00243308eab1bc10016002800b06a20c54013802318b20094162807d0069002e00d8011004e15fc00b802b00760bec005804900aa007c00c82cb0aae00343bf8df1049e18ec06780290f960e040f7866d0342212c3cf8ff90402375a015c00b000a00ac0f880188057002c002803b05f6005c316802b266a4aec3d9806d25d61b442dc8237003e155c0068bbb0136093c5d6835900c5002e00b80770c5a0244373801b007600ac008803305f6001400581e7266a4aec3d9806d25d61b442dc8e3b1ca205cc0328dd3049e017200bc01b0076005c02b801100660bec00280312481015e00b801b0076012400c825300220bec02b805500de00a202bc01700da3f0441c884b1a860152024c077009100ae00f80770092010c01d807f0056019c02a8019292a2e3c2ab824f00ae0014006877e80ff0154033803b061a010a03bc027003e))) (q (ReplayFast.packedGroup 4 0x47c50789f312f626bc25082fb003100a6013800b0056007c02c800109e200a45498a79099a2a42014c027003e002c02c800100ae3f1c65f8d0d005200e2015c02700b2000402b801b00822bec5158ae900530b2c0449122802300940118027003e002c02c800100aa015c00d800d005245447a78fcf22b6403c15b811f02aa01040688a2a801b008c2ab802500f218b4005800d00624a74357801080530094011801f0016006c00781f9105e1e94014863d152600dc57d8bdb03e221d2014c001004e015400d8afd152a284c0558d18804b009c029802f016e0202011c01b15c2008c01380530016017c32d87eb1d560202011c0270086007c00580590002015c2788c75194a324c5378c9b01121b0c16585a5235651c43ea881510661a4c17e82fb0702178408484e0804301f4494401d800a01247ae808b066d005e0028329209e40147cf8daf21350056002832920b6403c8538daf1f5500460028049010d00160138053001601640008057002201cc00a801f0102006c02a802b009e0ec477f898b000a019c4d7809307964ed40b993db0f8e1f849488a06802b002c02c800100ae004403980530102000402a801100423bfc00f8a070002015400d801100423bfc4c5800b001200542388057003a005c4b38991007a001c426401d8002) (q (ReplayFast.packedGroup 2 0x2c0008057002e00d400a4007804e0094011800100ae00441d88007001e1f6c0068005001600843318235066d003e1d88027003e002c00080570cb6003c04c8f4e802300940118027003e002c00080550036004468d8a171a2a2a5c0558afe802300940118027003e002c02c800100aa0044036802b0052) (ReplayFast.packedGroup 1 0x240028027003e002c003824300260cdc010800d000a009c005800100aa015c00f82430492092c02680250092006c19b801d255a02cc0018027003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38747 : (runProg 6 (evenMask 217) (s38747,get4 s38747 0) p38747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h75 h78 h80 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z7127,(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z4889,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1858 116),Z5617,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3999,(R (R Z7322 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z1103,(R (R Z5291 u63 63) u127 127),Z1103,Z1103⟩,⟨(R Z2054 u38 38),(R Z5769 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2920,(R Z6508 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R Z7613 u99 99),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5417 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2251,Z5850,Z2251,Z2251⟩,⟨(R u126 Z3303 126),Z6740,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4789 u106 106),(R Z7798 u99 99),(R u78 Z626 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5515 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2456 46),Z6070,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3493,(R Z6917 u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7155 u99 99),(R u65 Z22 65)⟩,⟨Z932,(R Z5198 u106 106),Z932,Z932⟩,⟨(R u102 Z1899 102),Z5638,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2767,(R (R Z6364 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4199 u93 93),(R (R (R Z7448 u28 28) u80 80) u92 92),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1139 7),Z5321,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R (R Z6552 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,(R (R (R Z4585 u63 63) u106 106) u127 127),(R (R Z7689 u28 28) u92 92),Z460⟩,⟨(R Z1336 u92 92),Z5440,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2277,(R (R Z5871 u63 63) u127 127),Z2277,Z2277⟩,⟨Z3333,(R (R (R Z6783 u28 28) u80 80) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4812 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R (R Z5546 u93 93) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6136,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3530,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R (R Z7197 u75 75) u80 80),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5222 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1969 102),Z5672,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2829,(R (R Z6410 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z320 71),(R Z4331 u106 106),(R Z7482 u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5351 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2141 46),Z5807,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3022 57),(R Z6604 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R (R Z4645 u63 63) u127 127),(R (R Z7737 u28 28) u92 92),Z515⟩,⟨(R Z1393 u75 75),(R (R (R Z5472 u63 63) u106 106) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u46 Z2304 46),Z5986,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3380,(R (R Z6839 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R Z779 u14 14),Z4835,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1739 102),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),(R (R (R Z6196 u28 28) u75 75) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,(R Z7048 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7262 u75 75),Z87⟩,⟨Z1056,(R Z5268 u106 106),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R (R Z5704 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),Z6460,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4392 u93 93),Z7558,(R u7 Z337 7)⟩,⟨Z1217,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1217,Z1217⟩,⟨Z2213,Z5829,Z2213,Z2213⟩,⟨(R u116 Z3105 116),Z6656,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4731 u63 63) u127 127),(R (R Z7759 u28 28) u92 92),(R Z571 u28 28)⟩,⟨Z1558,Z5491,Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6020,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3430,Z6859,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R Z4866 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨(R Z2637 u52 52),(R (R Z6256 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3633,(R Z7088 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R (R Z7131 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z4894,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1862,Z5621,Z1862,Z1862⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6324 u80 80) u99 99),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4018,Z7367,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,Z5296,Z1110,Z1110⟩,⟨(R u102 Z2059 102),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2928,Z6522,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4511 u63 63) u127 127),(R (R Z7643 u28 28) u92 92),(R u1 Z402 1)⟩,⟨(R u121 Z1265 121),(R Z5424 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,Z5854,Z2255,Z2255⟩,⟨(R Z3315 u127 127),(R Z6755 u75 75),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u78 Z683 78),Z4796,Z7809,(R u78 Z683 78)⟩,⟨Z1641,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1641,Z1641⟩,⟨(R u46 Z2465 46),Z6080,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3501,(R Z6937 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,Z7167,(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5205,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1905 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2800 126),Z6372,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4224,(R (R Z7454 u80 80) u99 99),(R u102 Z292 102)⟩,⟨(R u7 Z1146 7),(R (R Z5330 u93 93) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5789,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R (R Z6566 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,Z4595,(R (R Z7693 u28 28) u92 92),Z469⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2287,Z5960,Z2287,Z2287⟩,⟨Z3341,(R (R Z6796 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4821 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z6150,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R (R Z6998 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7229 u75 75),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5227 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5676,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2838,(R Z6422 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z325 71),Z4347,(R Z7515 u99 99),(R u71 Z325 71)⟩,⟨Z1191,Z5356,Z1191,Z1191⟩,⟨Z2151,(R (R Z5813 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6616,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,Z4654,(R (R Z7742 u28 28) u92 92),Z547⟩,⟨(R (R Z1472 u30 30) u61 61),Z5476,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨Z3386,(R (R Z6843 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨(R u102 Z1757 102),(R Z5569 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6208 u75 75) u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3594,(R (R Z7058 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z7268 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5273 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2018 71),(R Z5754 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6474,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z7588 u28 28) u92 92),(R u7 Z341 7)⟩,⟨Z1222,(R (R Z5389 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2238 u75 75),(R (R Z5834 u63 63) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6672,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4770 u93 93),(R (R Z7765 u28 28) u92 92),(R (R Z594 u75 75) u80 80)⟩,⟨(R Z1577 u63 63),Z5495,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2431,Z6040,Z2431,Z2431⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩,⟨⟨Z869,Z4870,Z869,Z869⟩,⟨Z1823,Z5591,Z1823,Z1823⟩,⟨(R Z2665 u99 99),(R Z6268 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3644,Z7096,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7145 u99 99),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z4898,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z5629,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6336 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4028,(R Z7414 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1125,(R (R Z5302 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u102 Z2069 102),(R Z5777 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2946 57),(R (R Z6534 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4566 u106 106),(R (R Z7651 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5428 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R (R Z5859 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3320,(R Z6764 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4803 u106 106),Z7834,(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1656 u80 80),(R Z5525 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2485,Z6100,Z2485,Z2485⟩,⟨Z3517,(R Z6945 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7179 u75 75),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5212 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1951 102),(R Z5663 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6380,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4251 u63 63) u127 127),(R (R Z7461 u80 80) u99 99),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5337 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z5796,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z6576 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,Z4610,(R Z7712 u99 99),Z480⟩,⟨(R Z1363 u28 28),(R Z5464 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2292 u106 106),Z5968,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3355,Z6809,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4826,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z5555 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2525 57),(R (R Z6176 u75 75) u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3551,Z7012,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R (R (R Z7250 u28 28) u75 75) u92 92) u99 99),(R u65 Z64 65)⟩,⟨Z1027,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),Z6432,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R (R Z7526 u28 28) u92 92),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R (R Z5362 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z5817,Z2194,Z2194⟩,⟨(R u121 Z3059 121),(R Z6632 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,Z4682,(R (R Z7747 u28 28) u92 92),Z553⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5480 u63 63) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2345 u110 110),(R Z6004 u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,Z6848,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4848 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z5573 u93 93),Z1771,Z1771⟩,⟨Z2596,(R Z6220 u75 75),Z2596,Z2596⟩,⟨Z3613,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3895,(R Z7283 u75 75),Z141⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨Z2030,(R Z5758 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6484,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4433,(R (R Z7592 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5398,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2242,Z5840,Z2242,Z2242⟩,⟨(R u126 Z3200 126),Z6688,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4777,(R Z7779 u99 99),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1600 u93 93),(R (R Z5502 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2440,Z6048,Z2440,Z2440⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩,⟨⟨Z882,Z4874,Z882,Z882⟩,⟨Z1831,(R Z5609 u106 106),Z1831,Z1831⟩,⟨(R u116 Z2698 116),Z6284,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3651,Z7104,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3752,Z7149,(R u1 Z18 1)⟩,⟨Z910,(R (R Z4903 u63 63) u127 127),Z910,Z910⟩,⟨(R Z1894 u38 38),Z5634,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2746,Z6356,Z2746,Z2746⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4039,(R (R (R Z7444 u28 28) u80 80) u92 92),(R (R Z269 u14 14) u38 38)⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2073,(R Z5781 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2951 121),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z443,(R Z4575 u106 106),Z7663,Z443⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2273,(R (R Z5865 u63 63) u127 127),Z2273,Z2273⟩,⟨Z3325,Z6770,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4807,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5542 u93 93) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u110 110),Z6116,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3524,(R (R Z6982 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R u1 Z36 1)⟩,⟨Z969,Z5217,Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z5668 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6392,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4311 u63 63) u127 127),(R (R Z7469 u80 80) u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5344,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6588,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,(R (R Z4620 u63 63) u127 127),(R (R Z7733 u28 28) u92 92),Z499⟩,⟨(R Z1389 u92 92),(R Z5468 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2297 46),Z5976,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,(R (R Z6819 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z764,Z4831,Z764,Z764⟩,⟨Z1726,(R Z5560 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2544 121),(R Z6188 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R Z7041 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R (R Z7254 u28 28) u75 75) u92 92),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5246 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6448,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),(R Z4374 u93 93),Z7534,(R u71 Z333 71)⟩,⟨(R Z1208 u20 20),(R Z5376 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2206,(R (R Z5822 u63 63) u127 127),Z2206,Z2206⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6644 u99 99),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4706 u63 63) u127 127),(R (R (R Z7751 u28 28) u92 92) u99 99),Z561⟩,⟨Z1553,(R (R Z5487 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6012,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3424,Z6853,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z4862 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5578 u93 93),Z1788,Z1788⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3617,(R Z7078 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3986,(R Z7298 u80 80),(R Z166 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5284 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2048,(R Z5764 u106 106),Z2048,Z2048⟩,⟨(R u116 Z2911 116),Z6498,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4467 u63 63) u127 127),(R Z7605 u99 99),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5407 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,(R (R Z5846 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u126 Z3206 126),(R (R Z6721 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4782,Z7788,(R Z620 u14 14)⟩,⟨(R Z1604 u127 127),(R Z5509 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6060,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R Z6904 u75 75),Z3475,Z3475⟩⟩,⟨⟨(R Z886 u20 20),Z4884,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1842 u52 52),(R Z5613 u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6304 u80 80),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3663,Z7110,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R (R Z7128 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),Z4890,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1859,Z5618,Z1859,Z1859⟩,⟨(R u116 Z2709 116),(R Z6316 u80 80),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z189,Z4002,(R (R (R Z7355 u28 28) u92 92) u99 99),Z189⟩,⟨Z1104,Z5292,Z1104,Z1104⟩,⟨Z2055,(R Z5770 u106 106),Z2055,Z2055⟩,⟨(R u116 Z2921 116),Z6512,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R Z7617 u99 99),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R (R Z5421 u93 93) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,(R (R Z5851 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3304 126),(R Z6741 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4790,(R Z7799 u99 99),(R u78 Z629 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5516 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2458 46),(R Z6074 u99 99),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3495,(R Z6933 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,Z7160,(R u65 Z23 65)⟩,⟨Z935,Z5199,Z935,Z935⟩,⟨(R u102 Z1900 102),Z5639,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2769,Z6366,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z289 102),(R Z4200 u93 93),(R (R (R Z7449 u28 28) u80 80) u92 92),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z5324,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5786 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z6554 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4586 u63 63) u106 106) u127 127),(R (R (R Z7690 u28 28) u92 92) u99 99),(R Z462 u14 14)⟩,⟨(R Z1337 u92 92),(R (R Z5442 u63 63) u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2278,(R (R Z5872 u63 63) u127 127),Z2278,Z2278⟩,⟨Z3335,(R Z6784 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R Z4814 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R (R Z5547 u93 93) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6138,Z2507,Z2507⟩,⟨Z3531,(R (R Z6995 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7201 u75 75) u80 80),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5223 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5673,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2831,(R (R Z6412 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z321 71),Z4341,(R (R Z7491 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1177,(R Z5353 u106 106),Z1177,Z1177⟩,⟨(R u46 Z2143 46),Z5809,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3032 57),Z6610,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z518,(R (R Z4646 u63 63) u127 127),(R (R Z7738 u28 28) u92 92),Z518⟩,⟨Z1461,Z5473,Z1461,Z1461⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3382,(R (R Z6840 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4837 u63 63) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1744 102),(R Z5566 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2556,(R Z6200 u75 75),Z2556,Z2556⟩,⟨Z3589,(R Z7049 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z7264 u75 75),Z88⟩,⟨Z1062,(R Z5269 u106 106),Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z6464,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4399 u93 93),(R (R Z7568 u28 28) u92 92),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z5383,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2216,(R (R Z5831 u63 63) u127 127),Z2216,Z2216⟩,⟨(R u116 Z3114 116),Z6660,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4732 u63 63) u127 127),(R (R Z7760 u28 28) u92 92),(R Z572 u28 28)⟩,⟨Z1559,Z5492,Z1559,Z1559⟩,⟨(R Z2427 u63 63),Z6028,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3437,(R Z6864 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6260,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3635,Z7090,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R (R Z7132 u28 28) u92 92),(R u1 Z9 1)⟩,⟨(R u84 Z902 84),Z4895,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1863 116),Z5622,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2713 116),(R Z6328 u80 80),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,(R Z7379 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5297 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2061,(R Z5774 u106 106),Z2061,Z2061⟩,⟨(R u57 Z2939 57),Z6524,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u106 106),(R (R Z7644 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5425 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,Z5855,Z2256,Z2256⟩,⟨Z3317,(R Z6756 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4798 u63 63) u127 127),Z7814,(R u78 Z684 78)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5522 u93 93) u106 106),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u46 Z2467 46),Z6084,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3503,(R (R Z6939 u80 80) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R (R Z7173 u75 75) u80 80),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R (R Z5207 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,(R (R Z5649 u63 63) u127 127),Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z6374 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4238,(R Z7455 u80 80),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1148 7),(R Z5331 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5790,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2960 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4598,(R (R Z7696 u28 28) u92 92),(R u78 Z472 78)⟩,⟨Z1355,Z5451,Z1355,Z1355⟩,⟨(R Z2289 u106 106),(R Z5962 u75 75),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4822 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5551 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R Z7000 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R (R Z7241 u75 75) u99 99),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5230 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5678,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2848,(R Z6424 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R (R Z7522 u28 28) u92 92),(R u71 Z326 71)⟩,⟨Z1197,Z5358,Z1197,Z1197⟩,⟨(R u46 Z2154 46),Z5814,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3047 121),Z6626,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z548,Z4666,(R (R Z7743 u28 28) u92 92),Z548⟩,⟨(R Z1473 u61 61),Z5477,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3388,(R (R Z6844 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z4844,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5570 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6212 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,Z7063,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R Z7269 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5274 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2019 71),(R Z5755 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6476,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7589 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1223,Z5394,Z1223,Z1223⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z5836 u63 63) u127 127),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R u126 Z3195 126),Z6674,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),Z4772,(R Z7769 u99 99),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R Z1579 u63 63),Z5496,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2432,(R Z6042 u80 80),Z2432,Z2432⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩,⟨⟨Z871,Z4871,Z871,Z871⟩,⟨Z1825,Z5596,Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z6272,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3645,(R (R Z7097 u28 28) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z7146,(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R (R Z4900 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,(R (R Z5631 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6340 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,(R Z7418 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1126,(R (R Z5306 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u102 Z2070 102),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2947 57),(R (R Z6536 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4567 u106 106),(R Z7653 u99 99),(R u65 Z431 65)⟩,⟨(R Z1282 u93 93),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2260,Z5860,Z2260,Z2260⟩,⟨Z3321,Z6765,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4804,Z7837,(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5527 u93 93),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨Z2486,(R Z6104 u75 75),Z2486,Z2486⟩,⟨Z3519,(R (R Z6949 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R Z7182 u75 75),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5213,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1953 102),(R Z5664 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2813 126),Z6382,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4266,(R Z7463 u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2105,Z5799,Z2105,Z2105⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4611,(R Z7714 u99 99),(R u78 Z483 78)⟩,⟨(R Z1364 u28 28),(R Z5465 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2293,(R Z5970 u80 80),Z2293,Z2293⟩,⟨Z3357,Z6810,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),(R Z4828 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1714,(R Z5556 u93 93),Z1714,Z1714⟩,⟨(R u121 Z2538 121),(R Z6178 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,(R Z7018 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R (R (R Z7251 u28 28) u75 75) u92 92),(R u65 Z65 65)⟩,⟨Z1032,(R Z5237 u106 106),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5689,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,Z6436,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4365 u63 63) u127 127),(R (R Z7527 u28 28) u92 92),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),(R Z5373 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,Z5819,Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R Z6634 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z555,Z4683,(R (R (R Z7748 u28 28) u92 92) u99 99),Z555⟩,⟨(R u126 Z1544 126),Z5481,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u110 110),Z6006,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,(R Z6849 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),(R Z4859 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R Z5575 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2598 116),(R Z6224 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3614,(R (R Z7075 u80 80) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,(R Z7284 u75 75),(R Z162 u20 20)⟩,⟨Z1079,Z5279,Z1079,Z1079⟩,⟨Z2036,(R Z5759 u106 106),Z2036,Z2036⟩,⟨(R u116 Z2905 116),Z6492,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4435,(R (R Z7593 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1228,Z5400,Z1228,Z1228⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨(R u126 Z3201 126),Z6700,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4778,(R Z7781 u99 99),Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5505 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2448 u127 127),Z6052,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3470,Z6898,Z3470,Z3470⟩⟩,⟨⟨Z883,(R (R Z4875 u63 63) u127 127),Z883,Z883⟩,⟨Z1833,(R Z5610 u106 106),Z1833,Z1833⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6292,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3656,Z7106,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,Z7151,(R u65 Z19 65)⟩,⟨Z915,Z5193,Z915,Z915⟩,⟨(R Z1895 u38 38),Z5635,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2758,Z6358,Z2758,Z2758⟩⟩,⟨⟨(R Z270 u38 38),Z4042,(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z270 u38 38)⟩,⟨(R u7 Z1132 7),(R Z5317 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2074,Z2074⟩,⟨(R u121 Z2952 121),(R (R Z6546 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z444,(R Z4578 u106 106),Z7678,Z444⟩,⟨(R (R Z1312 u28 28) u58 58),Z5436,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2274,(R (R Z5867 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3326,Z6774,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4809,Z705,Z705⟩,⟨(R u1 Z1666 1),(R (R Z5543 u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6120,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3525,(R Z6985 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R (R Z7193 u75 75) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5218,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1962 102),(R Z5669 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2825,Z6400,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4319,(R (R Z7471 u80 80) u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5803,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨Z500,Z4630,(R (R (R Z7734 u28 28) u92 92) u99 99),Z500⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5469 u106 106),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u46 Z2299 46),Z5978,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨Z768,Z4832,Z768,Z768⟩,⟨Z1732,(R Z5561 u93 93),Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R Z6190 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R (R Z7043 u28 28) u75 75) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R (R (R Z7256 u28 28) u75 75) u92 92),(R u65 Z69 65)⟩,⟨Z1049,(R Z5248 u106 106),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),Z6452,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z334,(R Z4375 u93 93),Z7538,Z334⟩,⟨(R u84 Z1209 84),(R Z5377 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,Z5826,Z2207,Z2207⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6650 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4707 u63 63) u127 127),(R (R (R Z7753 u28 28) u92 92) u99 99),Z564⟩,⟨Z1554,Z5488,Z1554,Z1554⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨Z3425,Z6855,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4863 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1789,Z1789⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,⟨Z3619,(R Z7079 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3990,(R Z7301 u80 80),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5285,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2049,(R Z5765 u106 106),Z2049,Z2049⟩,⟨Z2913,Z6500,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z370 71),(R Z4474 u106 106),Z7607,(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z5847,Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z6722,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4783 u63 63) u127 127),Z7790,(R Z621 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5511 u93 93) u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z6062 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3488,(R Z6908 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z887 u20 20),Z4886,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1844 u52 52),(R Z5614 u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2704 116),(R Z6306 u80 80),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3665,(R (R Z7118 u28 28) u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R (R Z7129 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z897,Z4891,Z897,Z897⟩,⟨(R u116 Z1860 116),Z5619,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6318 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4010 u106 106),(R (R Z7357 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨(R u102 Z2057 102),(R Z5771 u106 106),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u116 Z2923 116),Z6514,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4509 u63 63) u127 127),Z7623,(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),(R Z5422 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2253,(R (R Z5852 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3305 126),(R Z6750 u75 75),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4792,Z7804,(R u78 Z632 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5517 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6076 u99 99),Z2461,Z2461⟩,⟨Z3498,(R Z6934 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,Z7162,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5201,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2770,Z6368,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z290 78),Z4206,(R (R (R Z7450 u28 28) u80 80) u92 92),(R u78 Z290 78)⟩,⟨(R u7 Z1143 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R (R Z6558 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z465 u14 14),(R (R (R Z4587 u63 63) u106 106) u127 127),(R (R Z7691 u28 28) u92 92),(R Z465 u14 14)⟩,⟨Z1339,(R Z5444 u106 106),Z1339,Z1339⟩,⟨Z2285,Z5954,Z2285,Z2285⟩,⟨Z3337,(R Z6787 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4816 u93 93) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R Z5548 u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6144 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R (R Z6996 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R (R (R Z7205 u28 28) u75 75) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R (R Z5225 u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5674,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2832,Z6416,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z322 71),Z4343,(R (R Z7502 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨(R u46 Z2147 46),(R (R Z5810 u63 63) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3033 57),Z6612,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R (R Z4648 u63 63) u127 127),(R (R Z7740 u28 28) u92 92),Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z5474,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,(R (R Z5990 u28 28) u92 92),Z2332,Z2332⟩,⟨Z3384,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z782 u14 14),(R Z4839 u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1750 102),(R Z5567 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2560,(R Z6202 u75 75),Z2560,Z2560⟩,⟨Z3591,(R Z7050 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R (R Z7265 u75 75) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5270 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),(R Z6468 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4407 u93 93),(R (R Z7578 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5384,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2221,Z5832,Z2221,Z2221⟩,⟨(R Z3120 u92 92),Z6662,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z587,Z4768,(R (R Z7762 u28 28) u92 92),Z587⟩,⟨Z1564,(R (R Z5493 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2428,(R Z6034 u75 75),Z2428,Z2428⟩,⟨Z3441,(R Z6865 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z859,Z4868,Z859,Z859⟩,⟨Z1820,(R Z5588 u106 106),Z1820,Z1820⟩,⟨(R u116 Z2644 116),Z6262,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3637,Z7092,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R (R Z7133 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z4896,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1864 116),(R (R Z5624 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2719,(R Z6330 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4026,(R (R (R Z7401 u28 28) u80 80) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1123,Z5299,Z1123,Z1123⟩,⟨(R u102 Z2067 102),(R Z5775 u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4555 u106 106),(R (R Z7647 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5426 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2257,(R (R Z5856 u63 63) u127 127),Z2257,Z2257⟩,⟨Z3318,(R (R Z6757 u75 75) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z686 78),Z4800,(R Z7822 u99 99),(R u78 Z686 78)⟩,⟨(R Z1654 u92 92),(R Z5523 u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u46 Z2469 46),Z6090,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3505,(R Z6940 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7175 u75 75),(R u65 Z29 65)⟩,⟨Z943,(R Z5208 u93 93),Z943,Z943⟩,⟨Z1914,(R (R Z5651 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6376 u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4239,(R Z7456 u80 80),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5333 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z5792,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),Z6570,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4599,(R Z7705 u99 99),(R u78 Z477 78)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R Z5964 u75 75),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4823 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5552 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z6168,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3548,(R Z7002 u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R (R (R Z7248 u28 28) u75 75) u92 92),(R u65 Z62 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5231 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,(R (R Z5679 u63 63) u127 127),Z1977,Z1977⟩,⟨(R Z2849 u63 63),Z6428,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4357,(R (R Z7523 u28 28) u92 92),(R u71 Z327 71)⟩,⟨Z1198,Z5360,Z1198,Z1198⟩,⟨(R Z2160 u58 58),(R (R Z5815 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,(R (R Z4670 u63 63) u127 127),(R (R Z7744 u28 28) u92 92),Z550⟩,⟨(R u126 Z1539 126),Z5478,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2342 u110 110),Z5998,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3390,(R (R Z6845 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z817 1),Z4845,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1767,Z1767⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6214 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3610,Z7065,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R (R Z7273 u75 75) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5275 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5756 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6480,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4423,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u7 Z343 7)⟩,⟨Z1224,(R (R Z5396 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z5837 u63 63) u127 127),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R u126 Z3197 126),Z6680,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4774 u106 106),Z7771,(R (R Z596 u75 75) u92 92)⟩,⟨Z1584,(R (R Z5498 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2434,(R Z6044 u80 80),Z2434,Z2434⟩,⟨Z3447,(R (R Z6891 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨Z873,Z4872,Z873,Z873⟩,⟨Z1827,(R (R Z5597 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u116 Z2695 116),Z6276,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3647,Z7099,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z7147,(R u1 Z16 1)⟩,⟨Z908,Z4901,Z908,Z908⟩,⟨Z1888,Z5632,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6348 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4035,(R Z7422 u80 80),Z247⟩,⟨Z1127,(R (R Z5309 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u102 Z2071 102),(R Z5779 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6538 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4568 u106 106),Z7656,(R Z436 u75 75)⟩,⟨Z1288,Z5431,Z1288,Z1288⟩,⟨Z2261,(R (R Z5861 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3322,Z6766,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4805,Z7850,(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5529 u93 93),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2488,(R Z6112 u80 80),Z2488,Z2488⟩,⟨Z3521,(R (R Z6961 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7185 u75 75),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),Z5215,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1954 102),(R Z5665 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6386,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4275 u106 106),(R Z7464 u80 80),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z5342 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6582,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4614,Z7723,(R Z490 u106 106)⟩,⟨(R Z1365 u28 28),(R Z5466 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2294 u106 106),(R Z5972 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,(R Z6811 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),Z4829,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2541 121),(R Z6180 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7023,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R (R (R Z7252 u28 28) u75 75) u92 92),(R u65 Z66 65)⟩,⟨Z1038,Z5238,Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z5690,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,Z6438,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4366 u63 63) u127 127),(R (R Z7530 u28 28) u92 92),(R u71 Z331 71)⟩,⟨Z1206,(R Z5374 u106 106),Z1206,Z1206⟩,⟨Z2198,Z5820,Z2198,Z2198⟩,⟨(R Z3069 u127 127),(R Z6636 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z557,(R (R Z4689 u63 63) u127 127),(R (R (R Z7749 u28 28) u92 92) u99 99),Z557⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5483,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6008,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,Z6850,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z828 1),(R Z4860 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1782,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1782,Z1782⟩,⟨(R u116 Z2602 116),(R Z6232 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3615,(R Z7076 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3982,(R Z7294 u80 80),Z163⟩,⟨Z1082,Z5281,Z1082,Z1082⟩,⟨Z2038,(R (R (R Z5760 u63 63) u106 106) u127 127),Z2038,Z2038⟩,⟨(R u116 Z2909 116),(R (R Z6494 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4447,(R (R Z7594 u28 28) u92 92),(R u71 Z364 71)⟩,⟨Z1232,Z5401,Z1232,Z1232⟩,⟨Z2244,(R (R Z5842 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u126 Z3203 126),Z6706,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4779,Z7783,Z615⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5507 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2449,Z6056,Z2449,Z2449⟩,⟨Z3471,Z6900,Z3471,Z3471⟩⟩,⟨⟨Z884,(R (R Z4882 u63 63) u127 127),Z884,Z884⟩,⟨Z1836,(R Z5611 u106 106),Z1836,Z1836⟩,⟨(R u116 Z2700 116),(R Z6296 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3658,Z7107,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R Z7153 u99 99),(R u65 Z20 65)⟩,⟨Z917,(R Z5194 u93 93),Z917,Z917⟩,⟨Z1897,Z5636,Z1897,Z1897⟩,⟨Z2761,Z6360,Z2761,Z2761⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4046 u63 63) u127 127),(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1135 7),Z5318,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z5783 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2953 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,(R Z4579 u106 106),Z7682,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5437,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2275,(R (R Z5868 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3327,(R Z6779 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z707 7),Z4810,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1668 1),(R (R Z5544 u93 93) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6124,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3527,(R (R Z6992 u28 28) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R (R (R Z7195 u75 75) u80 80) u99 99),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5219,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1963 102),(R Z5670 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2826,Z6404,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R Z7474 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5804,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,Z4631,(R (R Z7735 u28 28) u92 92),Z503⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5470 u106 106),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u46 Z2300 46),Z5980,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3376,(R (R Z6829 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z775,Z4833,Z775,Z775⟩,⟨(R Z1734 u38 38),(R Z5562 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2548 121),(R Z6192 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R (R Z7046 u75 75) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R (R Z7258 u75 75) u99 99),(R u65 Z70 65)⟩,⟨Z1050,Z5249,Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2873 u127 127),(R (R Z6454 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4383 u93 93) u106 106),(R Z7548 u99 99),(R u7 Z335 7)⟩,⟨Z1210,(R Z5379 u106 106),Z1210,Z1210⟩,⟨Z2210,(R (R Z5827 u63 63) u127 127),Z2210,Z2210⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6652 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4711,(R (R Z7754 u28 28) u92 92),(R Z569 u28 28)⟩,⟨Z1555,Z5489,Z1555,Z1555⟩,⟨Z2402,Z6016,Z2402,Z2402⟩,⟨Z3427,(R Z6856 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R Z4864 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5581 u93 93),Z1790,Z1790⟩,⟨(R Z2634 u52 52),Z6248,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R Z7081 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3994 u93 93),(R Z7302 u80 80),(R u84 Z184 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5288,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2052 u38 38),(R (R (R Z5767 u63 63) u106 106) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2914,Z6502,Z2914,Z2914⟩⟩,⟨⟨(R Z386 u80 80),Z4478,Z7608,(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),(R (R Z5414 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2249,Z5848,Z2249,Z2249⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6725,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4784,Z7791,(R Z623 u14 14)⟩,⟨Z1606,(R Z5513 u93 93),Z1606,Z1606⟩,⟨(R Z2453 u127 127),Z6066,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3489,(R (R Z6910 u75 75) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z888 u20 20),Z4887,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u116 Z1856 116),(R Z5615 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6308 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3668,Z7120,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R (R (R Z7130 u28 28) u92 92) u99 99),(R u1 Z6 1)⟩,⟨Z899,(R (R Z4893 u63 63) u127 127),Z899,Z899⟩,⟨(R u116 Z1861 116),Z5620,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6322 u80 80) u99 99),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,(R (R Z7358 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R u102 Z2058 102),(R Z5772 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2924,Z6516,Z2924,Z2924⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4510 u63 63) u127 127),(R (R Z7633 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5423 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,Z5853,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R (R (R Z6754 u28 28) u75 75) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4794,Z7808,(R Z651 u93 93)⟩,⟨Z1634,(R Z5518 u93 93),Z1634,Z1634⟩,⟨Z2463,Z6078,Z2463,Z2463⟩,⟨Z3500,(R (R (R Z6936 u28 28) u80 80) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7164,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5203,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1903 102),Z5643,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2771,Z6370,Z2771,Z2771⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4215 u106 106),(R (R (R Z7452 u28 28) u80 80) u92 92),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1145 7),(R Z5327 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),(R (R Z6560 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4590,(R (R Z7692 u28 28) u92 92),(R u78 Z467 78)⟩,⟨(R Z1340 u92 92),Z5447,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2286,Z5956,Z2286,Z2286⟩,⟨Z3339,Z6793,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4820 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R Z5549 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R (R Z6997 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R (R (R Z7217 u28 28) u75 75) u92 92),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5226 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5675,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2837,Z6420,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),Z4345,(R (R Z7512 u28 28) u92 92),(R u71 Z324 71)⟩,⟨Z1184,Z5355,Z1184,Z1184⟩,⟨(R u46 Z2149 46),Z5812,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3034 57),Z6614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z546,Z4650,(R (R (R Z7741 u28 28) u92 92) u99 99),Z546⟩,⟨(R (R Z1470 u30 30) u61 61),Z5475,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,(R (R Z5992 u28 28) u92 92),Z2334,Z2334⟩,⟨Z3385,(R (R Z6842 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z783,Z4840,Z783,Z783⟩,⟨(R u102 Z1751 102),(R Z5568 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6206 u75 75) u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3593,(R Z7052 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7267 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5272 u106 106),Z1072,Z1072⟩,⟨(R u71 Z2013 71),(R Z5753 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z6472,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4417 u63 63) u93 93) u127 127),(R Z7581 u99 99),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),Z5387,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2237 u75 75) u99 99),Z5833,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6664,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),Z4769,(R (R Z7763 u28 28) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨Z1565,Z5494,Z1565,Z1565⟩,⟨Z2429,(R Z6036 u75 75),Z2429,Z2429⟩,⟨Z3443,Z6874,Z3443,Z3443⟩⟩,⟨⟨Z864,Z4869,Z864,Z864⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨(R u116 Z2646 116),Z6264,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,Z7095,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R (R Z7136 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z4897 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1866 u99 99),Z5625,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2735,(R Z6332 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4027,(R (R (R Z7413 u28 28) u80 80) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1124,Z5301,Z1124,Z1124⟩,⟨(R u102 Z2068 102),(R Z5776 u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4562 u106 106),(R (R Z7648 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5427 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z5858,Z2258,Z2258⟩,⟨Z3319,(R Z6759 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z695 78),Z4801,(R Z7823 u99 99),(R u78 Z695 78)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5524 u93 93),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2472,Z6092,Z2472,Z2472⟩,⟨Z3506,(R Z6941 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R (R (R Z7178 u28 28) u75 75) u92 92),(R u65 Z30 65)⟩,⟨(R u84 Z944 84),Z5210,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1923,(R (R Z5652 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z6378,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4249 u63 63) u127 127),(R Z7460 u80 80),(R u7 Z303 7)⟩,⟨(R u71 Z1158 71),(R Z5335 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R (R Z5795 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z6572,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4603,Z7708,(R u78 Z478 78)⟩,⟨Z1361,(R (R Z5453 u63 63) u127 127),Z1361,Z1361⟩,⟨(R Z2291 u106 106),Z5966,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3353,(R (R Z6808 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),(R Z5554 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2524 57),(R Z6172 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7008,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R (R (R Z7249 u28 28) u75 75) u92 92),(R u65 Z63 65)⟩,⟨Z1023,(R Z5232 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5681,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u63 63),Z6430,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4359,(R (R (R Z7524 u28 28) u92 92) u99 99),(R u71 Z328 71)⟩,⟨Z1202,Z5361,Z1202,Z1202⟩,⟨Z2189,(R (R Z5816 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z6630 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,(R (R Z4672 u63 63) u127 127),(R (R Z7745 u28 28) u92 92),Z551⟩,⟨(R u126 Z1541 126),Z5479,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),(R Z6002 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,(R (R Z6847 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z819 1),Z4847,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1770,(R Z5572 u93 93),Z1770,Z1770⟩,⟨(R u116 Z2589 116),(R Z6216 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3611,(R Z7070 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R (R Z7275 u75 75) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1076,Z1076⟩,⟨(R Z2024 u99 99),(R Z5757 u106 106),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6482,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4431 u106 106),(R (R Z7591 u28 28) u92 92),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5397,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5839,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R u126 Z3199 126),Z6686,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),Z4775,(R Z7777 u99 99),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨Z1585,Z5500,Z1585,Z1585⟩,⟨Z2438,Z6046,Z2438,Z2438⟩,⟨Z3449,Z6893,Z3449,Z3449⟩⟩,⟨⟨Z881,Z4873,Z881,Z881⟩,⟨Z1829,(R Z5608 u106 106),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6280,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3649,Z7101,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,Z7148,(R u1 Z17 1)⟩,⟨Z909,(R (R Z4902 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1893 u38 38),Z5633,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6352,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),Z4038,(R Z7429 u80 80),(R Z268 u14 14)⟩,⟨Z1128,(R (R Z5311 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u102 Z2072 102),(R Z5780 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2949 121),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R Z4570 u106 106),Z7659,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5433 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,(R (R Z5862 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3323,(R (R Z6769 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4806,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1659,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨Z2497,Z6114,Z2497,Z2497⟩,⟨Z3522,(R (R Z6972 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R (R Z7189 u75 75) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5216,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1957 102),(R Z5666 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2816 126),Z6390,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4309 u63 63) u127 127),(R Z7465 u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5343,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6584,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z497,(R (R Z4618 u63 63) u127 127),Z7727,Z497⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5467 u106 106),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4830,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1720,(R Z5559 u93 93),Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z6184 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7031,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R (R (R Z7253 u28 28) u75 75) u92 92),(R u65 Z67 65)⟩,⟨Z1044,Z5243,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z6440,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4367 u63 63) u127 127),(R Z7532 u99 99),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),(R Z5375 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2204,Z5821,Z2204,Z2204⟩,⟨Z3071,(R Z6638 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z559,(R (R Z4690 u63 63) u127 127),(R (R (R Z7750 u28 28) u92 92) u99 99),Z559⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5485,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6010,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3422,Z6851,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z4861 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5577 u93 93),Z1787,Z1787⟩,⟨Z2611,(R Z6236 u80 80),Z2611,Z2611⟩,⟨Z3616,(R Z7077 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3983,(R (R (R Z7297 u28 28) u80 80) u92 92),(R Z164 u20 20)⟩,⟨Z1088,Z5282,Z1088,Z1088⟩,⟨Z2047,(R Z5762 u106 106),Z2047,Z2047⟩,⟨(R u116 Z2910 116),(R (R Z6496 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4466 u63 63) u127 127),(R (R Z7596 u28 28) u92 92),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5402 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2245,Z5843,Z2245,Z2245⟩,⟨(R u126 Z3204 126),Z6708,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,Z4780,Z7787,Z618⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5508 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6058,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3472,(R (R Z6902 u75 75) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z885 u20 20),Z4883,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5612 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6300 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3661,(R (R Z7108 u28 28) u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7154 u99 99),(R u65 Z21 65)⟩,⟨Z928,Z5196,Z928,Z928⟩,⟨(R u102 Z1898 102),(R (R Z5637 u63 63) u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2766,(R (R Z6362 u28 28) u92 92),Z2766,Z2766⟩⟩,⟨⟨(R u78 Z287 78),Z4191,(R (R (R Z7447 u28 28) u80 80) u92 92),(R u78 Z287 78)⟩,⟨(R u7 Z1137 7),Z5320,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2081,(R Z5784 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2954 121),(R (R Z6550 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z456,(R Z4582 u106 106),(R (R Z7688 u28 28) u92 92),Z456⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z2276,(R (R Z5870 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3328,(R Z6780 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),Z4811,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5545 u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6128,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3528,(R (R Z6993 u28 28) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R (R Z7196 u75 75) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1966 102),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z319 71),(R Z4329 u106 106),(R Z7480 u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5349,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u106 106),(R (R Z5806 u63 63) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3021 57),(R Z6602 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4636,(R (R Z7736 u28 28) u92 92),Z514⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5471 u106 106),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u46 Z2302 46),Z5984,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3378,Z6835,Z3378,Z3378⟩⟩,⟨⟨Z777,Z4834,Z777,Z777⟩,⟨(R Z1735 u38 38),(R Z5563 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2550 121),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7047 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7259 u75 75),(R u65 Z71 65)⟩,⟨Z1053,(R (R Z5257 u63 63) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z5703,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R (R Z6456 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z336 7),(R Z4387 u93 93),Z7557,(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),(R Z5380 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2212,Z5828,Z2212,Z2212⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6654,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4730 u63 63) u127 127),(R (R Z7755 u28 28) u92 92),(R Z570 u28 28)⟩,⟨Z1556,Z5490,Z1556,Z1556⟩,⟨Z2423,Z6018,Z2423,Z2423⟩,⟨Z3428,Z6858,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R Z4865 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z6252,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3632,(R (R Z7085 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3995 u93 93),(R Z7313 u99 99),(R u84 Z186 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5289,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),(R Z5768 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2916 116),(R Z6506 u99 99),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z387,Z4482,(R Z7612 u99 99),Z387⟩,⟨(R u57 Z1245 57),(R (R Z5416 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2250,(R (R Z5849 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3302 126),(R (R Z6738 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,Z4787,Z7793,Z625⟩,⟨Z1614,(R Z5514 u93 93),Z1614,Z1614⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3491,(R Z6916 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4888 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1857,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3670,Z7122,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38747 ok38747)
