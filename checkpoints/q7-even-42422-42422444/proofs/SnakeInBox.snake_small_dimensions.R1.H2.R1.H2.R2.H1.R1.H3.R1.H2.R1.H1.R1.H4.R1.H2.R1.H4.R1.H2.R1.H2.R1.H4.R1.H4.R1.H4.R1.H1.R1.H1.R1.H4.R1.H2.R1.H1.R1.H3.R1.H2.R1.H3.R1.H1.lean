import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s40646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 1044943977952362558) (lf 90117)) (node (lf 11476983971) (lf 117660227698774) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 136351925076064) (lf 58829040083011) (lf 58829040083011)) (node (lf 140203907735787) (lf 972870987395973132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1663115) (lf 125356406300772) (lf 1663115) (lf 1663115)) (node (lf 15637881009) (lf 1026932876770050124) (lf 15637881009) (lf 15637881009)) (node (lf 14295916739) (lf 9371981935014948159574) (lf 14295916739) (lf 14295916739)) (node (lf 9372063017957162926262) (lf 909835981346619412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5570224147) (lf 1117012563415990362) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 131953879056496) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 6051207670890045292552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 8412535036313332006936) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 1053944579600760886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012121219110) (lf 7674701293364533772296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 855785095410728998) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138823) (lf 131950455947275) (lf 1071984267951456326) (lf 1138823)) (node (lf 125905692565667) (lf 126454307012704) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 8634031101774372962380) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713584) (lf 8191264172823892541452) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7526974222789667537028) (lf 963870384875814966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1035945573582946390) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 1053967664244621408) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 828750302432985110) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 1144039658134208523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 1026937275353432148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 105784551419033653416149022) (lf 972862191034384392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 10537353356) (lf 8043744270026546003992) (lf 10537353356) (lf 10537353356)) (node (lf 9371806279240076607646) (lf 8412679167994082541622) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 135805189808295) (lf 972891877848776712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424599) (lf 8191291208715307974694) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 1143997877296545816) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 12081004640) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 127553415331860) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 963882479503720524) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 136350985551968) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976631495) (lf 9372063008604333998182) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148553160883421374) (lf 7674638250666331865110) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7896026205551489900678) (lf 1035913686403563544) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 1035947773143072858) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 828752500516749320) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 1071957877122252832) (lf 3227943) (lf 3227943))) (node (node (lf 14966595743) (lf 9150638986443679940632) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 101164465160204) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 126455380754443) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 1144014372453990454) (lf 12416508069) (lf 12416508069)) (node (lf 132505178579089) (lf 8634112170965712289876) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 1071947978161569812) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1026938369496236043) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 981884786405228598) (lf 11879702695) (lf 11879702695)) (node (lf 119311374647448) (lf 693629111150739464) (lf 119311374647448) (lf 119311374647448)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 119307817394313) (lf 1144008873553674264) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416639129) (lf 1053968768722354278) (lf 12416639129) (lf 12416639129)) (node (lf 8634112179769926238370) (lf 828759097586614280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 725166411895472272) (lf 112162266906700) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6912794691) (lf 1144026468021420108) (lf 6912794691) (lf 6912794691)) (node (lf 1957999) (lf 8781343810401557757964) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 999907981276201030) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8191291221909447508030) (lf 155659)) (node (lf 15235113123) (lf 128655343976554) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233316286277107722) (lf 1080989267377651812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 140203773485287) (lf 855785093665898508) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9887797105876965343236) (lf 128654940913675) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936280432230564) (lf 1144026467081896012) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430134419) (lf 9372062999808240975958) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 127556636950548) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 128651921014880) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 963882482523619404) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 7305586267904576503816) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227925) (lf 972881983451938842) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 1026922979823222808) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 8412634131997808754742) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643239) (lf 8781505937789120135176) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 118759605190694) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 819738704125280280) (lf 999917878088810570) (lf 1204363)) (node (lf 15369347237) (lf 139648446742624) (lf 15369347237) (lf 15369347237)) (node (lf 182524098199564) (lf 8855401037858544992332) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175194345) (lf 8191291194421656813580) (lf 16175194345) (lf 16175194345))) (node (node (lf 647185) (lf 1053942375476805643) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 1144031964640034902) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672278) (lf 1117019159478976608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563509310) (lf 1044923084546768918) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546408279781031942) (lf 1144040758250029158) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217918116) (lf 1117009267901005908) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245099679) (lf 6051252706886319079432) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 828759099197227040) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 9371909843336049639448) (lf 2214846487) (lf 2214846487)) (node (lf 401441) (lf 9150548930943806783542) (lf 401441) (lf 401441)) (node (lf 9076843046387410583718) (lf 127557845450760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 1044957170481479718) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 12483526663) (lf 1122437) (lf 1122437)) (node (lf 10847144912193109417990) (lf 131953476337776) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 9372062994310682837068) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 891800691847462932) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 1053954470104891403) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 1080989266438127716) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 630578715964833800) (lf 135804116066455) (lf 135804116066455)) (node (lf 17047683312) (lf 891813891356016662) (lf 17047683312) (lf 17047683312))) (node (node (lf 13745439023113) (lf 1144000077460652056) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1144034164200161370) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 972886381901168672) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 100067102130230) (lf 12819095703) (lf 12819095703)) (node (lf 15369674947) (lf 8855491097756464660534) (lf 15369674947) (lf 15369674947)) (node (lf 1630363545429098538) (lf 936825693675880460) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 972891880533131312) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9739988966106397196292) (lf 12483723275) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 119859251085402) (lf 11879637129) (lf 11879637129)) (node (lf 131955422757008) (lf 8855491114249139077204) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798647) (lf 127555160375316) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 1080981567373705302) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1053942380443287606) (lf 12819226795) (lf 12819226795)) (node (lf 136354006204568) (lf 792708304429285384) (lf 136354006204568) (lf 136354006204568)) (node (lf 3260681) (lf 8191291199919214952470) (lf 3260681) (lf 3260681))) (node (node (lf 972865490711134344) (lf 954862087250280472) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622837) (lf 1080992565509881962) (lf 16711622837) (lf 16711622837)) (node (lf 195719848542244) (lf 8191147077034557440008) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 118759605174308) (lf 3211591) (lf 3211591))) (node (node (lf 88521156264080) (lf 12080873568) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768159698950) (lf 1117009268303659092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 7674566187574735667212) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457393) (lf 118760813297738) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 127557845893182) (lf 548883)) (node (lf 160535408844834) (lf 1035944472997576788) (lf 160535408844834) (lf 160535408844834)) (node (lf 129207314784459) (lf 1117019163908309094) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144046262788374758) (lf 118759604977676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95118293082253) (lf 131953476067440) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936280432214152) (lf 1026937274816561236) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1744981) (lf 1117012562409160794) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 118761215098900) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243006692703223812) (lf 131948912312331) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550840499) (lf 1035940076561678412) (lf 12550840499) (lf 12550840499)) (node (lf 53332690034767) (lf 8191029983444245594120) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 999917874867585050) (lf 3211543) (lf 3211543))) (node (node (lf 8043492070650799079562) (lf 918817893310365720) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 7896161326730020814902) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288199) (lf 8191246156226359771144) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 972881984257245222) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 963853892201398296) (lf 1071975472529522768) (lf 1597587)) (node (lf 99517413499013) (lf 1053968767111741542) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980237) (lf 1053954470105055308) (lf 13758980237) (lf 13758980237)) (node (lf 16175194289) (lf 127557845483532) (lf 16175194289) (lf 16175194289))) (node (node (lf 647215) (lf 117660227125259) (lf 647215) (lf 647215)) (node (lf 8633913991695816810634) (lf 1053962171115716698) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311441748167) (lf 1117024657037197408) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783935) (lf 972867689532129302) (lf 17114783935) (lf 17114783935))) (node (node (lf 118209782161559) (lf 1144046255808168048) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 1026938374865059926) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610177982622) (lf 7010483398720960593928) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326241) (lf 972874287273082912) (lf 3326241) (lf 3326241))) (node (node (lf 4228112411) (lf 1080947480969609240) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1026920777310273590) (lf 6644359235) (lf 6644359235)) (node (lf 136904835916005) (lf 1071984263790706696) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 1044946175633473578) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1105927) (lf 128653330300939) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 918834391085056054) (lf 15503515811) (lf 15503515811)) (node (lf 6510223437) (lf 8634040113371674230868) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 101166075904020) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1026937269984591883) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1117021361992040554) (lf 7449485359) (lf 7449485359)) (node (lf 9076770979996205891734) (lf 828739306377019400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 127555698081814) (lf 3293443) (lf 3293443))) (node (node (lf 1261025489527685128) (lf 954857689203769368) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925158) (lf 131953475846240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 7674593206973476683784) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 972891879459389472) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793625) (lf 11544002656) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369674885) (lf 954875283671515212) (lf 15369674885) (lf 15369674885)) (node (lf 131407411962027) (lf 1071933684510261260) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359083) (lf 936853188446388286) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138699) (lf 116560312827915) (lf 1138699) (lf 1138699)) (node (lf 15637733513) (lf 128655344107626) (lf 15637733513) (lf 15637733513)) (node (lf 6107603027) (lf 8486484176279750525014) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 114361557975060) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 1144031961552699403) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 112162669756492) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 909801896485748744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 1071975468637208598) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320454280) (lf 1026919681288339480) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 105015911276715) (lf 1144046258828066928) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789605) (lf 891813890416492552) (lf 15369789605) (lf 15369789605)) (node (lf 3342663) (lf 972886382169604132) (lf 3342663) (lf 3342663))) (node (node (lf 6644080675) (lf 131953476206704) (lf 6644080675) (lf 6644080675)) (node (lf 126458200121478) (lf 1080981570796257366) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438324327) (lf 972867688861040652) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 127557308973136) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 83571943604235) (lf 972891882009526342) (lf 1138821)) (node (lf 11611185315) (lf 1035945572509204566) (lf 11611185315) (lf 11611185315)) (node (lf 1053962173263995018) (lf 1144042960695836778) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1144045712696983726) (lf 7674701295563557027852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 139650057355275) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736874783047434250) (lf 1117009267364134996) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564368595) (lf 9150639022727563657306) (lf 14564368595) (lf 14564368595)) (node (lf 16712016057) (lf 15571025940) (lf 16712016057) (lf 16712016057))) (node (node (lf 47830433718291) (lf 1035953267681312868) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 1144026467618766924) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 6125012661583527231496) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 7305649331493499338784) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298414) (lf 8634031089679745056822) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 127008828350631) (lf 972888579313844232) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 1044943976341749798) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 1026904287253135384) (lf 127558248759390) (lf 872488965)) (node (lf 8412526040113556504708) (lf 112162267037772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 8486529206778466173004) (lf 5436465223) (lf 5436465223)) (node (lf 132506789224625) (lf 891795194289242132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302673) (lf 128655343566859) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 125355869110368) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 8855491123045232099428) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310388959) (lf 7674593214670058078230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118209782210711) (lf 102265051611160) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 1117010367412633686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 972865489569316872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 936849888300892192) (lf 3260709) (lf 3260709))) (node (node (lf 6375858207) (lf 8634103130781108699160) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 1116992771199860790) (lf 1859779) (lf 1859779)) (node (lf 16175145189) (lf 738667307118788620) (lf 16175145189) (lf 16175145189)) (node (lf 3408225) (lf 118759605272624) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 116559775956999) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 100067101638710) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223377) (lf 1053958868151566420) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 101166210138132) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 1144030862041055243) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 102266796671030) (lf 4228243495) (lf 4228243495)) (node (lf 119311441764505) (lf 972854494452875272) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 1044939577221431318) (lf 3449251) (lf 3449251))) (node (node (lf 119307817394327) (lf 1035922482496585752) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653868811560468630) (lf 1053967669210726500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (node (lf 3309875) (lf 127557845647392) (lf 3309875) (lf 3309875))) (node (node (lf 6509830161) (lf 131952939335792) (lf 6509830161) (lf 6509830161)) (node (lf 125358554235012) (lf 1026932877709574220) (lf 125358554235012) (lf 125358554235012)) (node (lf 130857656139946) (lf 972859992279531532) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506539) (lf 1071961177267748926) (lf 3506539) (lf 3506539)))) (node (node (node (lf 614411) (lf 119858848161882) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 954875282731991116) (lf 12416491657) (lf 12416491657)) (node (lf 5839151171) (lf 1080981565830070358) (lf 5839151171) (lf 5839151171)) (node (lf 17114783927) (lf 130854232637460) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 12483723360) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287405265141786) (lf 127552475791368) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033136959498) (lf 1116991673835913240) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466155454634) (lf 981886985562701878) (lf 104466155454634) (lf 104466155454634)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 828755801064947750) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 1035927980323160118) (lf 11208532131) (lf 11208532131)) (node (lf 22012280840) (lf 1117012566838542426) (lf 22012280840) (lf 22012280840)) (node (lf 110621361578709332567638062) (lf 1044926382410612748) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375481) (lf 127558248497246) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 8781541996272953114686) (lf 155653)) (node (lf 12013854883) (lf 12483526752) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 139650460008544) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 8781415867995595816972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 126455917625355) (lf 1155085) (lf 1155085)) (node (lf 15637815433) (lf 1053954474534322252) (lf 15637815433) (lf 15637815433)) (node (lf 14295916691) (lf 8855491115348650704982) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 936857579513495572) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 1144034160575987723) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833297) (lf 136351925567608) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489244874) (lf 6124994647185017716744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 936849887898239002) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 8855256894083166552088) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1116994974384062518) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 972881982243979272) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375437) (lf 891813892429758502) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 85772108619800) (lf 972891882277961802) (lf 1204359)) (node (lf 125906229436579) (lf 128653330301024) (lf 125906229436579) (lf 125906229436579)) (node (lf 182524299550794) (lf 963882476886474828) (lf 182524299550794) (lf 182524299550794)) (node (lf 1657386792661942320) (lf 1044946173620207628) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046280383705464964) (lf 100064618610742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 1053959972092461142) (lf 129204227498147) (lf 129204227498147)) (node (lf 65427317907479) (lf 1144039658134208608) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826438225983) (lf 7305631311597431685142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 1144039659006836836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1035944474608189524) (lf 101716973740197) (lf 101716973740197)) (node (lf 105785658228184424395685918) (lf 8191047997842755108872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 7305658338692754096160) (lf 3277083) (lf 3277083))) (node (node (lf 10738704524) (lf 963853889584152600) (lf 10738704524) (lf 10738704524)) (node (lf 516145) (lf 8486466144289054965814) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 8191291192222633558024) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490135) (lf 1044949473899970598) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 12080873607) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 125356406571108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 9371999943915899535436) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 101165404733460) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 981896874993221643) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 139649520484448) (lf 96768634470540) (lf 96768634470540)) (node (lf 118211661586583) (lf 9150666053121420951658) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089209) (lf 972874286601994262) (lf 2089209) (lf 2089209))) (node (node (lf 7896026205551422750854) (lf 1053928084913078296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1053962171652587610) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556703776) (lf 972867688592605192) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260711) (lf 7305766425083811184672) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 9150666008041444212760) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801099) (lf 855760899175251980) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 972886382974910512) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 128654404042763) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 112162669690956) (lf 11208532105) (lf 11208532105)) (node (lf 16107839692) (lf 8855473099850629562452) (lf 16107839692) (lf 16107839692)) (node (lf 8523800663) (lf 101166881308692) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 1026938372113596502) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 100067638509622) (lf 12819243183) (lf 12819243183)) (node (lf 1117012018962530456) (lf 720650709317615624) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3178761) (lf 1044943975268007958) (lf 3178761) (lf 3178761))) (node (node (lf 119309428072601) (lf 819754098428919832) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622839) (lf 1080990366486626406) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 972874287541518372) (lf 3440961) (lf 3440961))) (node (node (lf 88521290514584) (lf 116560313417812) (lf 88521290514584) (lf 88521290514584)) (node (lf 5839118407) (lf 1026937275756085332) (lf 5839118407) (lf 5839118407)) (node (lf 62129856929895) (lf 6125039685380314759180) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375473) (lf 127556637884486) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 1044949475510583358) (lf 286731)) (node (lf 8338730055520019054755) (lf 136351925371000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1117018064396681316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 891813890684928012) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1207006482449645572) (lf 128654941184106) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1044931881714614408) (lf 963886880033259604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698569923) (lf 1026940568519573594) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 1071965570347876372) (lf 3080313) (lf 3080313))) (node (node (lf 12013756563) (lf 128649974775819) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 981896881033134156) (lf 3691405347) (lf 3691405347)) (node (lf 999919527894007962) (lf 7453160220494521352200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 972891879056736282) (lf 3277077) (lf 3277077))) (node (node (lf 120409073901723) (lf 1053944577587494936) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 8486421108292781178934) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726957799) (lf 7453376393276635529224) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490125) (lf 999900283486847014) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 102264783036440) (lf 127557845991498) (lf 1335435)) (node (lf 12148056197) (lf 1035953269090599012) (lf 12148056197) (lf 12148056197)) (node (lf 182524299550732) (lf 981896875395989580) (lf 182524299550732) (lf 182524299550732)) (node (lf 132507192074449) (lf 1044949472155140108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253963) (lf 1080963975187660854) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 119858310938714) (lf 129205167022243) (lf 129205167022243)) (node (lf 12618104419007622332438) (lf 1144040757645852768) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884026638398) (lf 828752501456273430) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615582834835) (lf 1080992560946429963) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148162724) (lf 1144030865665278036) (lf 12148162724) (lf 12148162724)) (node (lf 140202699612319) (lf 6125039683181291503624) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 7010555469509138186272) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 981868288093667352) (lf 4228128799) (lf 4228128799)) (node (lf 175926021586976) (lf 9371909859828724056118) (lf 175926021586976) (lf 175926021586976)) (node (lf 9076870068535266164902) (lf 1071975467697684488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 118759605223466) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 12483526667) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 136351522848888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 8043744303011894837332) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 936836688792256532) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1080976069815566412) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1117018063457157220) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571270) (lf 5903588682303826657288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 98967590469656) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 125356405981280) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 7010510420318724866056) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 8191246169420499304480) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 12483657884) (lf 14966579351) (lf 14966579351)) (node (lf 15369674957) (lf 9371999931821271629878) (lf 15369674957) (lf 15369674957)) (node (lf 1630363545428901930) (lf 118756651204620) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 1044949474571059248) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10268778629) (lf 112162266734668) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 12483657824) (lf 15637815463) (lf 15637815463)) (node (lf 16107839632) (lf 9371999948313946046548) (lf 16107839632) (lf 16107839632)) (node (lf 7986667575) (lf 104465953177620) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 1080981565829988363) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1080963978207559734) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 101164196724744) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1044949472826228758) (lf 3293449) (lf 3293449))) (node (node (lf 972878685320454294) (lf 963869286505037848) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 136901614280857) (lf 1117021362528911466) (lf 136901614280857) (lf 136901614280857)) (node (lf 195719848542244) (lf 1044931879700398088) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 127555698196516) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 125356406440036) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1026938375267713110) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 972865489837752332) (lf 62129856897071) (lf 62129856897071)) (node (lf 3482023) (lf 127556906319946) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 1071975471321563198) (lf 548899)) (node (lf 1315106069256880132) (lf 1080980469271363668) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314768067) (lf 1144040761672581222) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 999900281742016524) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479126669) (lf 136351522545784) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 1035944474071318612) (lf 1400875) (lf 1400875)) (node (lf 22817710162) (lf 8634112174264247173210) (lf 22817710162) (lf 22817710162)) (node (lf 136905775456473) (lf 999913472794427412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981044251920580612) (lf 136348502524000) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 1053954475071193164) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 1044917586049024008) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 127557845598234) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539944263818) (lf 8855355973274968883224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551833775) (lf 954863183003811894) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608413863) (lf 1044943974328483848) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 1044939578295173158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 981868290710913048) (lf 1044957173300052048) (lf 1597603)) (node (lf 125906229502117) (lf 1144040759659315302) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027432077) (lf 1080976068271931468) (lf 14027432077) (lf 14027432077)) (node (lf 132507191877809) (lf 1044957168736649228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 119859250413579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 1080983768879988826) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748119) (lf 1144046255204073568) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114718431) (lf 1044925283570057238) (lf 17114718431) (lf 17114718431))) (node (node (lf 100615985488019) (lf 1144046255204073483) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 1035945574119817302) (lf 34638307581975) (lf 34638307581975)) (node (lf 139652943790238) (lf 7305631303900850290696) (lf 139652943790238) (lf 139652943790238)) (node (lf 3178789) (lf 1044931881311010848) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 1116976278525444120) (lf 6375596059) (lf 6375596059)) (node (lf 1630403) (lf 1035927976699232310) (lf 1630403) (lf 1630403)) (node (lf 15638257893) (lf 675616911396077580) (lf 15638257893) (lf 15638257893)) (node (lf 3318163) (lf 127557845729322) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 131951865233419) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 954863188104085558) (lf 12282355879) (lf 12282355879)) (node (lf 7583965261) (lf 8855401042256591503444) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 891802890870751252) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1144042959756312682) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061472918) (lf 7305541231908302716936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 1071957876451164182) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527668744) (lf 963864888458526744) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 136351522422880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 972868788104249352) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 8191291205416773091360) (lf 3211569) (lf 3211569))) (node (node (lf 6509830175) (lf 125355869569124) (lf 6509830175) (lf 6509830175)) (node (lf 125358554316994) (lf 963882482926272588) (lf 125358554316994) (lf 125358554316994)) (node (lf 131407411765419) (lf 828744804203675660) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391851) (lf 118760007991358) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 117659824472075) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 131953878990960) (lf 12416589989) (lf 12416589989)) (node (lf 5704933443) (lf 8855419057754612645974) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 14497021972) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 119855827910746) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 116560716267604) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 936823494652624904) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 1071984264730230806) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 1035926880543096856) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1144050656874578040) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638241445) (lf 909828288926007304) (lf 15638241445) (lf 15638241445)) (node (lf 3408201) (lf 972891879727824932) (lf 3408201) (lf 3408201))) (node (node (lf 2886000675) (lf 136351522717816) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1117010367815286870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076833839) (lf 6272640659568023879692) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424627) (lf 122060287705182) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 999917877820375110) (lf 1204357)) (node (lf 12148056227) (lf 1080981568782991446) (lf 12148056227) (lf 12148056227)) (node (lf 8634058123378647646346) (lf 1117024661466447984) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 7453376395475658784780) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 139650057461886) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218878664867) (lf 1144030865128407124) (lf 96218878664867) (lf 96218878664867)) (node (lf 14497259730) (lf 9372026973210245202010) (lf 14497259730) (lf 14497259730)) (node (lf 16711884985) (lf 127558247759892) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238650343447) (lf 1035953267949748324) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 963886880570130516) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 828747002958528520) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490073) (lf 7674584212968361459744) (lf 3490073) (lf 3490073))) (node (node (lf 87971467575436) (lf 8634031073187070640152) (lf 87971467575436) (lf 87971467575436)) (node (lf 1144019321196298398) (lf 8855392018564662329398) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 135805726941383) (lf 8191264170624869285896) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 7674755353052736733222) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 1035911486239457304) (lf 1071978771601277022) (lf 1409359877)) (node (lf 1368103) (lf 116560313548884) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8634103159368411021388) (lf 6376005711) (lf 6376005711)) (node (lf 16174948529) (lf 936831191234035732) (lf 16174948529) (lf 16174948529))) (node (node (lf 1433745) (lf 131953878499339) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 126455380754528) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 9150639029324633423974) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 972868789043773462) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6715326495144419672198) (lf 918820096091717656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 1144031965176905814) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818512) (lf 8191075019440519381000) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309861) (lf 118759605141536) (lf 3309861) (lf 3309861))) (node (node (lf 10805829787) (lf 9150611964845915668504) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 747674506507747340) (lf 16712016101) (lf 16712016101)) (node (lf 3440993) (lf 127555698294832) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 11543830624) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 1026920782142144566) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 8486529211176512684116) (lf 7583965201) (lf 7583965201)) (node (lf 8121147495) (lf 891803990382395412) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 117656804655190) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 918834391621926966) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043033) (lf 8190984947447971807240) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 7453376400973216923670) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 1053936881006100504) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1080989266974998628) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 7305676339897124077576) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884619280) (lf 136350985846904) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125358554316932) (lf 1035940076964331596) (lf 125358554316932) (lf 125358554316932)) (node (lf 130857655943338) (lf 6272586616372495335436) (lf 130857655943338) (lf 130857655943338)) (node (lf 3211631) (lf 909835988728627270) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1155211) (lf 12080701536) (lf 1155211) (lf 1155211)) (node (lf 15637880997) (lf 963882481986748492) (lf 15637880997) (lf 15637880997)) (node (lf 5839151123) (lf 1117010363385905238) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 891817184522125332) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1053962166686400523) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 125356809289828) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 1071931485487005704) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 1144013271600185368) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454618) (lf 102266795982902) (lf 104466155454618) (lf 104466155454618)) (node (lf 61029808136231) (lf 127555697967112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 972870989140803622) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 1053942378832674870) (lf 11476967587) (lf 11476967587)) (node (lf 22012362760) (lf 125356808634464) (lf 22012362760) (lf 22012362760)) (node (lf 110621361578709332299202606) (lf 828755799320117260) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408249) (lf 1071978769453793374) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 972888582937722942) (lf 286725)) (node (lf 15235080355) (lf 125356809093220) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1035953271103864932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 828759097855049740) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206973497100812292) (lf 128654940913671) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637880969) (lf 1080976072298594380) (lf 15637880969) (lf 15637880969)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 118760543928340) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 125353386082400) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 139650460450942) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 6493929528659879837704) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178773) (lf 118759605092378) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 963872585039921176) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 1144016572148334646) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777123) (lf 8191210127429340741640) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 909828290939273254) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 94568201642008) (lf 8191291228506517274698) (lf 1335431)) (node (lf 12148121765) (lf 131951865233504) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920104460) (lf 8412679180088710447180) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792661942320) (lf 8781559983183671934988) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253969) (lf 100062001020939) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 1080981569856733270) (lf 129205167038635) (lf 129205167038635)) (node (lf 65426780905495) (lf 1053968763756265568) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640414) (lf 7674566193072293806102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546404981246148614) (lf 1080990363466727526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101167217918116) (lf 1053958873117704276) (lf 101167217918116) (lf 101167217918116)) (node (lf 105785658223678075989245982) (lf 1044919785072312328) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 7674593220167616217120) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 8855401009271242670104) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 8634040096878999814198) (lf 516129) (lf 516129)) (node (lf 9076870068535266394278) (lf 1044949471886704648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 999917875672891430) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 12080873483) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 126455918198886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 9150666036628746534988) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 891797393312530452) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 112159246516300) (lf 1433759) (lf 1433759)) (node (lf 95119165653132) (lf 1035953270164340836) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976533143) (lf 9372063010803357253738) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089201) (lf 1044931880639922198) (lf 2089201) (lf 2089201))) (node (node (lf 1253401) (lf 1080949682677350424) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1080983769416859738) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 1044925282630533128) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7674701306558673305632) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 9372062965723380514840) (lf 12819095707) (lf 12819095707)) (node (lf 14295867587) (lf 8855473083357955145782) (lf 14295867587) (lf 14295867587)) (node (lf 61030076604459) (lf 891789696731086860) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 1044943977012838448) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1677795333) (lf 136350985674872) (lf 1677795333) (lf 1677795333)) (node (lf 15637733541) (lf 116560716202068) (lf 15637733541) (lf 15637733541)) (node (lf 14027423888) (lf 9150621005030519259220) (lf 14027423888) (lf 14027423888)) (node (lf 8523800631) (lf 891809487940616212) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 1026920782679015478) (lf 16040468655) (lf 16040468655)) (node (lf 1117012018962530456) (lf 738665108095533064) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211529) (lf 7674755344256643710998) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 102266662223896) (lf 119309428007049) (lf 119309428007049)) (node (lf 136901614297241) (lf 1117019163505655910) (lf 136901614297241) (lf 136901614297241)) (node (lf 23891583074) (lf 7674638242969750470664) (lf 23891583074) (lf 23891583074)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881))) (node (node (lf 88521290514576) (lf 117659825045590) (lf 88521290514576) (lf 88521290514576)) (node (lf 6912860231) (lf 1053958873520357460) (lf 6912860231) (lf 6912860231)) (node (lf 69826572574827) (lf 6493974566855176880140) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408241) (lf 1071965575314260038) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 8781587032269226901566) (lf 548875)) (node (lf 1351717) (lf 139650460254334) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1144039662160953444) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485231) (lf 909828289194442764) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 131953476034672) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936279761125512) (lf 981901278542774356) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698569875) (lf 1035947767908532314) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 936859778536783892) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161240211) (lf 131948912312327) (lf 14161240211) (lf 14161240211)) (node (lf 1378131176212152338) (lf 112162266415180) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 8191291202118238208026) (lf 3293461) (lf 3293461))) (node (node (lf 120409073868947) (lf 1116994972370796568) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 8633995060882726027318) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 127555698212902) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 918817895927611416) (lf 999917878491463760) (lf 1597579)) (node (lf 15369412773) (lf 1080989265364385892) (lf 15369412773) (lf 15369412773)) (node (lf 14027432139) (lf 8855419052257054507084) (lf 14027432139) (lf 14027432139)) (node (lf 132507192074417) (lf 8781587004781436207116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 385055) (lf 1080963973643681803) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 1026940573351444570) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104422856248573974) (lf 1080992560946430048) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783983) (lf 7305649325995941199894) (lf 17114783983) (lf 17114783983))) (node (node (lf 118207768879251) (lf 1144042956669141003) (lf 118207768879251) (lf 118207768879251)) (node (lf 12349513892) (lf 981902378591273046) (lf 12349513892) (lf 12349513892)) (node (lf 140202699579551) (lf 6493974564656153624584) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 9150566928849641881624) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 981884780768084022) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1044957168468213768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 127555698245674) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155205) (lf 10470088800) (lf 1155205) (lf 1155205)) (node (lf 11745419427) (lf 139650057732222) (lf 11745419427) (lf 11745419427)) (node (lf 6510223439) (lf 8412679184486756958292) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 118757993480212) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1080976068271767563) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1144039661221429348) (lf 3288719399) (lf 3288719399)) (node (lf 8191327264458147414166) (lf 6124949611188743929864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 118759605059606) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 102266125352984) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 126455917625440) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 7305658325498614562824) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 1044943975939096608) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 116559776546900) (lf 14966841503) (lf 14966841503)) (node (lf 14295867525) (lf 9150666024534118629430) (lf 14295867525) (lf 14295867525)) (node (lf 1630361895557480490) (lf 999876089398591500) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424615) (lf 127557845778480) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10268844169) (lf 112162266251275) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 125356809224292) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 108863999754260) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 1117010364392734806) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1116992775226589238) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905995) (lf 855758700151996424) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 999917874599149590) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667656) (lf 981883685014552600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622809) (lf 1144042960293183594) (lf 16711622809) (lf 16711622809)) (node (lf 23891583012) (lf 8781442887394336833544) (lf 23891583012) (lf 23891583012)) (node (lf 3260743) (lf 1071957877390688292) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 126455918067814) (lf 2617548835) (lf 2617548835)) (node (lf 117661100425350) (lf 1035945574522470486) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826572574799) (lf 1044923083875680268) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506545) (lf 118761215950928) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 1071984267414585406) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 117658213941334) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981896882577490058) (lf 1080992565912535146) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144046262788374702) (lf 127555697999884) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552868493) (lf 136351522422795) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 1053958872580833364) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922681647124) (lf 9371981937213971415130) (lf 186922681647124) (lf 186922681647124)) (node (lf 136905775325369) (lf 127557308121108) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243039678052057092) (lf 139647037456480) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12148170899) (lf 1080976072835465292) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034719) (lf 8781325793804024987656) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 6493992592248802672672) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 9150503878454858579992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551833759) (lf 8412670160794827784246) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 83571944194072) (lf 8781650092559614853200) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 100067639132214) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968260748) (lf 1117004865827766348) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175145169) (lf 8781650055176219508748) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187979) (lf 125356808634379) (lf 1187979) (lf 1187979)) (node (lf 8633913991695749628042) (lf 1117012565899018330) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122610110881991) (lf 1144050653250650208) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718399) (lf 828753600967917590) (lf 17114718399) (lf 17114718399))) (node (node (lf 118208171532435) (lf 94568470216728) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 1053959972629332054) (lf 65424633159703) (lf 65424633159703)) (node (lf 139652943757470) (lf 7453205256490795139080) (lf 139652943757470) (lf 139652943757470)) (node (lf 3195173) (lf 855785095008075808) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1143997876692320280) (lf 4228112407) (lf 4228112407)) (node (lf 1663171) (lf 1053942375477149750) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 693631310173995020) (lf 16175145191) (lf 16175145191)) (node (lf 3342687) (lf 891813893100847152) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 12081004555) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 963870387358842934) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192781) (lf 9150548947436481200212) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 936838887815544852) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473609) (lf 1080980467862077524) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1144046258291196016) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 7453115184498247565320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 7674701301061115166742) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929289) (lf 981879286968041496) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 139650057355360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 8191102041038283653128) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 1044949473497317408) (lf 3244337) (lf 3244337))) (node (node (lf 53328528744465) (lf 126455381196902) (lf 53328528744465) (lf 53328528744465)) (node (lf 116561924341892) (lf 981896881435787340) (lf 116561924341892) (lf 116561924341892)) (node (lf 129207851638955) (lf 7453160222693544607756) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441003) (lf 999903583229689918) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 119858848129114) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 136351925502072) (lf 11879620745) (lf 11879620745)) (node (lf 5704933395) (lf 9150566962934502342742) (lf 5704933395) (lf 5704933395)) (node (lf 17114783975) (lf 122058139484180) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 119853210615819) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 117660227895382) (lf 7583703087) (lf 7583703087)) (node (lf 1558297154224209946) (lf 118756382769160) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453))) (node (node (lf 1270031589404983306) (lf 1053941279052611608) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911211163) (lf 954865387798429750) (lf 105015911211163) (lf 105015911211163)) (node (lf 127558718603428) (lf 936849886690279432) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457353) (lf 1044949473765752868) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 139650057601150) (lf 3422871587) (lf 3422871587)) (node (lf 5436399625) (lf 1144031965579558998) (lf 5436399625) (lf 5436399625)) (node (lf 69826438324303) (lf 828753600296828940) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506547) (lf 15571026104) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 117656804573195) (lf 127557845958726) (lf 1335429)) (node (lf 15369281699) (lf 1144031963566293078) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173196812426) (lf 1144050657277231224) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856716849) (lf 972886380558991372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552966797) (lf 918834384642424843) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 981902378054402134) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761367) (lf 9372063002007264231514) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 130857453862932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836387863) (lf 1053967664244621323) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 981901279079645268) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 7305604282303086018568) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 972867690203217952) (lf 3162395) (lf 3162395))) (node (node (lf 10738704538) (lf 8855392002071987912728) (lf 10738704538) (lf 10738704538)) (node (lf 1144019321196232862) (lf 9371900852629469298742) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805726941351) (lf 1044946173351772168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 1044946175365038118) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 1080947482513244184) (lf 130857454731374) (lf 2483101701)) (node (lf 30239724199971) (lf 117659825176662) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449747535) (lf 8855464088253328293964) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367650955440) (lf 118757322309652) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1302667) (lf 136351925231736) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 128654404042848) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 1044926383081701398) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7895918115861830975622) (lf 963856092365504536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 119858847809626) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818464) (lf 1044923083607244808) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162407) (lf 999900283084193824) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 9371972893730832941080) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8634103147273783115830) (lf 14161600707) (lf 14161600707)) (node (lf 16712081641) (lf 765688905285664780) (lf 16712081641) (lf 16712081641)) (node (lf 3473761) (lf 1071957878195994672) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1237127) (lf 125355869397092) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1053942379906416694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 8634103163766457532500) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 936839987327189012) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 117654187327499) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 954863188640956470) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026649) (lf 1044912088490803208) (lf 136903762026649) (lf 136903762026649)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507017) (lf 1080958478770372632) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 1117018063994028132) (lf 101717107974297) (lf 101717107974297)) (node (lf 15772442819) (lf 972870987127537672) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 972868789983297572) (lf 3424567) (lf 3424567))) (node (node (lf 88521357631641) (lf 100067639001142) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 1053954475473846348) (lf 1630279) (lf 1630279)) (node (lf 129207784521898) (lf 7453178237092054122508) (lf 129207784521898) (lf 129207784521898)) (node (lf 3285391) (lf 936857586492899398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 12080734304) (lf 1269899) (lf 1269899)) (node (lf 15637717129) (lf 981896880496263244) (lf 15637717129) (lf 15637717129)) (node (lf 14430150867) (lf 8634103164865969160278) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 936853181466918932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1080983766396960858) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 126456320917606) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 5682272789415183171592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191120065332397817882) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 837769596450029592) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 1026922981836488758) (lf 104466155389082) (lf 104466155389082)) (node (lf 65427854647335) (lf 1071957875511640072) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 828759099599880230) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 1080963976596946998) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 126456320278624) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 7305676342096147333132) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3424633) (lf 130857454469230) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 972891881472655422) (lf 548869)) (node (lf 12013887651) (lf 126456320720998) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1053967669613379684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 8191147079233580695564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797105876965343236) (lf 128654941151338) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828759099600830600) (lf 1117004869317623884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14430134467) (lf 9372026971011221946454) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 999907975236206612) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 126452897726560) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 954875283268862028) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060489179290) (lf 828744803935240200) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195157) (lf 7674701303260138422298) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 981886983549435928) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 8043699250522946633782) (lf 8523341879) (lf 8523341879)) (node (lf 128108608643271) (lf 1044939576281907208) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440973) (lf 936849888703545382) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 98966248153112) (lf 1044949476315889738) (lf 1597575)) (node (lf 11611185285) (lf 136349911810144) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104460) (lf 8634040108973627719756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723467824) (lf 972891878117212172) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385041) (lf 1035927978913873974) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1117010366875762774) (lf 102816082649251) (lf 102816082649251)) (node (lf 12618104422856248672326) (lf 1080990361923141728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563640382) (lf 972865490508840982) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279848181766) (lf 1117019160485757030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12349513906) (lf 1080980470881976404) (lf 12349513906) (lf 12349513906)) (node (lf 140202699612375) (lf 8781343808202534502408) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326235) (lf 972868789714862112) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 9150548914451132366872) (lf 2214846491) (lf 2214846491)) (node (lf 4228259873) (lf 8855401025763917086774) (lf 4228259873) (lf 4228259873)) (node (lf 8781695141208057757862) (lf 999917873659625480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 127557845696550) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 12080873611) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 128654941454442) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 9372026965513663807564) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 101165807435796) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 783713206245867654) (lf 112156629106699) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 96768634421388) (lf 1053967668673855588) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804653068439) (lf 9372063014101892137072) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040049) (lf 855785094336987158) (lf 2040049) (lf 2040049))) (node (node (lf 18143619768341) (lf 1116978479696379928) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 1117012566435889242) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 6494001586253917896712) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 972881983854592032) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 12081004700) (lf 14966579355) (lf 14966579355)) (node (lf 15369609411) (lf 9371981917422762115126) (lf 15369609411) (lf 15369609411)) (node (lf 1630363545429098570) (lf 909804095509004300) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 7674755358550294872112) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1677860873) (lf 100067638861878) (lf 1677860873) (lf 1677860873)) (node (lf 12416589991) (lf 117660227829846) (lf 12416589991) (lf 12416589991)) (node (lf 131955422757008) (lf 9371981933915436531796) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798679) (lf 936845484885409812) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 1053959967663112203) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1035927981933772854) (lf 11745452199) (lf 11745452199)) (node (lf 136354006220952) (lf 747672307484491784) (lf 136354006220952) (lf 136354006220952)) (node (lf 3227913) (lf 972891878788300822) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 918833290231250968) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1144040761269928038) (lf 12416622745) (lf 12416622745)) (node (lf 195719848542244) (lf 972874285662470152) (lf 195719848542244) (lf 195719848542244)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 119858848301146) (lf 88521290481808) (lf 88521290481808)) (node (lf 6912925767) (lf 1080980471284629588) (lf 6912925767) (lf 6912925767)) (node (lf 69826572574823) (lf 828750301761896460) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441009) (lf 936859785516154954) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 999917877283504190) (lf 286739)) (node (lf 160531180961796) (lf 1053954473460580428) (lf 160531180961796) (lf 160531180961796)) (node (lf 129206375243971) (lf 1053968769125007462) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452463) (lf 936849886958714892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112709673787525) (lf 131953475846155) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936280432230536) (lf 116559776055380) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8043744303020015894674) (lf 1080983764853325914) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130777) (lf 127556905418772) (lf 16712130777) (lf 16712130777))) (node (node (lf 945853788618670227) (lf 131950455947360) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282405043) (lf 1026932877306921036) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034775) (lf 972859992011096072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1044949473094664218) (lf 3162391) (lf 3162391))) (node (node (lf 6862900449933387776138) (lf 1144016570135068696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 8855355989767643299894) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 972886380290555912) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 1071957877524906022) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 127557846040656) (lf 1335443)) (node (lf 15369281669) (lf 1144039660147687524) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1026932871938179148) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194321) (lf 999917873928060940) (lf 16175194321) (lf 16175194321))) (node (node (lf 647199) (lf 112162668904459) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 1035947772606201946) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110882003) (lf 1117021358502264928) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783967) (lf 7674584207470803320854) (lf 17114783967) (lf 17114783967))) (node (node (lf 100615985504407) (lf 1117024658043895920) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 117659824554070) (lf 1499191) (lf 1499191)) (node (lf 139652943790294) (lf 828750301493461000) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277089) (lf 7674638256163890004000) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 9371927857734559154200) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 9150566945342316298294) (lf 5570617411) (lf 5570617411)) (node (lf 132506789404901) (lf 8781650052977196253192) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162463) (lf 8191264189316566958122) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1351813) (lf 126454307283046) (lf 1351813) (lf 1351813)) (node (lf 12282290339) (lf 102266796605494) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192783) (lf 8486466160781729382484) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 127554086502420) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1144026463994478603) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 1117019162968784998) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571222) (lf 6493884492663606050824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 999900282413105174) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 918828892184739864) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 128654940913760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 7453232278088559411208) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 7674755349754201849888) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 117659288174678) (lf 1318945) (lf 1318945)) (node (lf 15369609349) (lf 9372062982216054931510) (lf 15369609349) (lf 15369609349)) (node (lf 131407411962059) (lf 127552744226828) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457383) (lf 891817192172601406) (lf 3457383) (lf 3457383)))) (node (node (node (lf 684626317392527492) (lf 112162266767436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637880999) (lf 126456320852070) (lf 15637880999) (lf 15637880999)) (node (lf 5839167571) (lf 9372026969911710318676) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 111063023042580) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 1144031962157006934) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 1144014372990861366) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 891787497707831304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 127557845565462) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161576584) (lf 98966247833624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1116994424628740248) (lf 1117024661063794800) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15638241507) (lf 855785093397463048) (lf 15638241507) (lf 15638241507)) (node (lf 3293511) (lf 972881984123027492) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 128654941323370) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 1053959973031985238) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574767) (lf 7674584201973245181964) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359091) (lf 999913478834339920) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1044946177512521798) (lf 1106053)) (node (lf 160535408844804) (lf 1026938373254447190) (lf 160535408844804) (lf 160535408844804)) (node (lf 1053954476615417994) (lf 1117021362931564650) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788341934) (lf 7453340366678639755276) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049477) (lf 136351522578552) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 1080980470345105492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 22817710100) (lf 8855491117547673960538) (lf 22817710100) (lf 22817710100)) (node (lf 16712016089) (lf 1071971067906097172) (lf 16712016089) (lf 16712016089))) (node (node (lf 30238247673875) (lf 139646433230859) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 1117004869854494796) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001999) (lf 5903651732698609958920) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 828752502127362080) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 8412670144302153367576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 860289795624386718) (lf 8486457137089800208438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 972886382303821862) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 1026904286984699928) (lf 1071984268622544976) (lf 1089541)) (node (lf 125906229436549) (lf 12483723436) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1144026463994642508) (lf 5436465227) (lf 5436465227)) (node (lf 16175145137) (lf 101165136265236) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187975) (lf 126456320278539) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1144034163663290458) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653084887) (lf 9371981942711529554020) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114587327) (lf 7305658333195195957270) (lf 17114587327) (lf 17114587327))) (node (node (lf 118209782145171) (lf 98966516727832) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 1080981570393604182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144036915530088606) (lf 7674566185375712411656) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227941) (lf 891813892027105312) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 8486529178191163850776) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 1080963973644025910) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 720652908340871180) (lf 16712016103) (lf 16712016103)) (node (lf 3375457) (lf 936849889374634032) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 112161729863756) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 981884785868357686) (lf 15503646887) (lf 15503646887)) (node (lf 7584096337) (lf 9371909876321398472788) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 118758261948436) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1080980466318344203) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1144050656337707128) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 7674476113383164837896) (lf 136903762043093) (lf 136903762043093)) (node (lf 3350935) (lf 972881983183503382) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349911) (lf 1026915283241828376) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 1035953270701211748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772475619) (lf 1044926382142177288) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 999917875270238240) (lf 3309873) (lf 3309873))) (node (node (lf 6509830169) (lf 128654404452458) (lf 6509830169) (lf 6509830169)) (node (lf 125358017364100) (lf 112162669068364) (lf 125358017364100) (lf 125358017364100)) (node (lf 130857656139978) (lf 7674521151578461880332) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457387) (lf 127556101013566) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 119858847760395) (lf 352267) (lf 352267)) (node (lf 15637815461) (lf 139650460385406) (lf 15637815461) (lf 15637815461)) (node (lf 6107619411) (lf 1035945568885276758) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 15570763796) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 1026940570868416602) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497424) (lf 119859251150938) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558295504352788506) (lf 999873890375335944) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221))) (node (node (lf 10404368998033136959498) (lf 1080962876816883736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 102816351084699) (lf 963872587053187126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 118759604944904) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 127557845680164) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 102266796474422) (lf 6644097059) (lf 6644097059)) (node (lf 22012362822) (lf 1026940574290968666) (lf 22012362822) (lf 22012362822)) (node (lf 110620845065368920025317422) (lf 7674593209172499939340) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3252619) (lf 130856380727406) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 9060483083) (lf 1044957172628963398) (lf 1597573)) (node (lf 99517413499043) (lf 125354795368544) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 202317723713616) (lf 1044943974596919308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1026938374328189014) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834326425623) (lf 1035953265466703968) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531562716496056) (lf 7305604289999667413014) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 47832447000599) (lf 1080989262411497483) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 116560312926292) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451415) (lf 7674539163777948139528) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 1044925284241145888) (lf 3195163) (lf 3195163))) (node (node (lf 87971467575436) (lf 9150539907251877609496) (lf 87971467575436) (lf 87971467575436)) (node (lf 1144019320927797406) (lf 963870382258569270) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407143297191) (lf 8781559980984648679432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 972891879862042662) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 1116976279532273688) (lf 1071984269562069086) (lf 1409392645)) (node (lf 56628540137507) (lf 119858848432218) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 9371972922318135263308) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 999881586956746772) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 139650460008459) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 131952938975328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 9372026979807314968678) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203773386943) (lf 7305703369191469744150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7896026202252887867526) (lf 1026906487148806168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 1026940573888315482) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457250336) (lf 8781370829800298774536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 127555698163744) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 9150620972045170425880) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8855464076158700388406) (lf 15235342531) (lf 15235342531)) (node (lf 1117024664621465828) (lf 792710503452540940) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490145) (lf 972881984928333872) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 126455381024870) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 1116992774689718326) (lf 11879637157) (lf 11879637157)) (node (lf 101553901350691461298487312) (lf 9371972926716181774420) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 127554489204756) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1026938371845161046) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 963870387895713846) (lf 11879702699) (lf 11879702699)) (node (lf 136354006221012) (lf 675614712372822024) (lf 136354006221012) (lf 136354006221012)) (node (lf 3547567) (lf 972886381230080022) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007063) (lf 1116987275789402136) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297269) (lf 1144039661758300260) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442787) (lf 8191120055436793167880) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 972870989006585892) (lf 3522871) (lf 3522871))) (node (node (lf 88521223381137) (lf 12483723420) (lf 88521223381137) (lf 88521223381137)) (node (lf 5839052867) (lf 1080976073238118476) (lf 5839052867) (lf 5839052867)) (node (lf 1071985919098699946) (lf 7674539165976971395084) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3309935) (lf 118760544862278) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 125356405981195) (lf 1400971) (lf 1400971)) (node (lf 12416589961) (lf 112161729544268) (lf 12416589961) (lf 12416589961)) (node (lf 14698586323) (lf 8634112172065223917654) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 118760006991892) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 1080983764853276683) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 128655344173162) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 5903633718300100444168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 1044928582373425178) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 819738701508034584) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816283967642) (lf 1035930181091246134) (lf 102816283967642) (lf 102816283967642)) (node (lf 13208400242012121219142) (lf 7305766411889671651336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 972874287675736102) (lf 3293515) (lf 3293515))) (node (node (lf 15235063971) (lf 116560716070996) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 128655343566944) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090855) (lf 7453250294686092181516) (lf 132507192090855) (lf 132507192090855)) (node (lf 3449251) (lf 972886383914434622) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p40646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ba854c07f215142ae03f90aaa32f03ac23540a380f6028a20bc081082d106e040841a84bb017c12e42b580fe0ad2156c07f05590abe03f82ae856301fc158505b80fe416a159c07f056504ee02e813a828301740a0414380ba050a050c07b014104fe02e813e827b017409e504980fa41220c8c07d0321063e03e818e832b01f40ca43f180c20fc28cac3bb20f5464e0249070a087017c821519180ea03e40ba518f8aba00d2893c0d5224d438e022805b21c546362b983d687df008c01883eea31718ac23543f380c20fca8c4c0ef08d5461e2998535230b12142845183836a43d2873c51915391e063b087808e3b201c38e4745a1ce092a368c0150da21d128c0c0f7028e04828bfc07d038e45da8bec03100360f628bdc1bd018d45e6095810e8e971d2c14c505d80fe4172831c04920c51bfe1758618848b015c122406f80b601ba059c6ff016545de07880c6a2eb0e1c4fb517385fa031a385c7dd0e1545c603b912aa2df0d841a8516d80be164c1f846fb81661dec37d5157875a455a882d1050165439616990e4a2d703c48b351698ed21dee404877aa2cf01fc16f80c68833020420c51658606031a883c0b3220e048a8b1c05f05c2031a8afc1b100ea457a8b0c33321e9457e07e915d866644aa044c0390111456e373874c8e071c0c059515980a6052c09151578b8a102a37cc6f90165455687382448fe3202c3f88646a27f44fc3a2515380a600f403451518296034c16690f4a223014c3f450f580a644443d987450486003c00290f4a223014c3758717222144168828248a29f1c4c39050f9802a02cc87c86cc8e9f1ecc3a750ff80fe43fa8a6c05d039612e409e514b83f60b0a3b8c7610ee1447688e80b2a2931bec05950fb816643ec0ba51478dce1bc28a2c4770a1e13ca8a1c2e307390a5603b8294a2831d3c89fc7b30de944f632c85130ebd1d8e3fe87628daf1b5c3c846d18f661b4236ec6dd0f3544ee84f853ca27320443d3c80b0f4d1ff63ff87fc8e031c0405951378f461f0440b479590161e5289ac6630a321aa2899c1c507412036407880d21b11c1e38388090dc9027e06f809ea26301740e4834102751d2e05990f90e951d264038748a25f07cc2bd824a8e831fdc3a0512d8e5a1b9e3fb86e6a24f015c893512b80aa02cc8838128a25303bc0f3510d8e96443417b5127807601a2377c8090ddd1d463a882f6a22f41343e1429780ee015c0f99117052e1cfc892c8090e9544168828740a247015c88b5121834e447e0598087223b1be440386ec813f01ec022809ea2371dc436bc0b30dae1c0a37ec6fd01651dae3fb876aa2331d143d9876ea22f07cc1225115875a12841f4511381fa1d5a888c06900060482887c6ef221b20243a9510b8102031a884d10701651d5e3ab80b28e271fdc38951078e2644163fb86fc8eaf1bfc84481208da71b4c3ab470f900e1c3a878c055007a034c0a587e980d202cc3f486e28e471f74391473da1e21cf2881c1af02414406403873c8e3f202438f50ff83f60ad20bbc17721fb02cc87dc71f21f3202437d50f78e52076a0c9c07d03251c5638a87dd0e8543d6090806921e71c3c878c8070dc543be39590ed90121c1a20ec081083943ae3698744a1d320443e9c80b0fa5439e3a280b30da61c020cbc07d032d43960f98242832f04140cb475181661d443f4c8070df11b6e36d87e8a1c7037c03750e180fa065a828d06509a10e6e32c905087330e6c06283988ebf115c85146df8dbe1d7a102c203040a195286fc79b0d121b7636e88028dc31b8440650dd82620d5286dc65b0d09436632c86a88dc31b843fc8688a1af199c1f384a6a1ab0c3c19350d3839a14d2868c6590d11433e23e84d70935433633286a88eb7203c3ad436b86220dac19350cb8a7643263ca880b0f71431e0ef819ca18b073c0ce50c388ee13ca860c47d09b2126a85fc367217b0c4419350bb823e0ce23f9c7f30c8d1e5e3ff8796a173042c32a471b8dba1c6a3d2c7930ebb203c3d246d98db21d7419c50b7894e1e4c3cec80f0f3942d61bd837d063a0aba859c655216300bc0188560a15f082417582aea15b19ac08f84a8a1570ba415650a985ce0aba853c6a50c3e4296406880f0fc5428e34290a18a76427e3fe87ff0f7542763328387066d426e2378492a133006c01883d4a12f07f40fd837ea12b0dec1bf807f03f60ba41575093898a1304087509187761052847c08107761072846c2f70e7a201c3a85081a0ee420426843ed80c20fbc33d83eca1171db4844c7dd0e29421e1f790858b0e164432a508386220c92840c1c120ee19dc299507f83fa07fc32a44cd8cf6133483ec06107dd41ee03083eca0f31a740b184e8a0ef070429850758cde1a7a839c5130a7d41c6073805b02c201ba3d7c8070f5d07a605b80c103c9078e0f480b903c541be06281e4a0db03b4183506b85ca185a20ac0810829134e269864b099941a62359067817214ca830c081076a4182832c06107660fba831c05b01d601ba830c42d0829417e11b82230069417617582b0a0b7080415650598d0e159c82bc7fb0f8b202c3e250558ca6192c0e181c506a5414e20184f6a0a31a1c353904f8ff24136407880ca09719743445049821a0642823c65f0d11411624084830069410e10082e704b94106287847709e130d622984571869) (ReplayFast.packedGroup 6 0x4bac8cc80610ca201ec912838f0bb24b82973c32f25cd4bae085837321c2149c1cc52e981ee03f46da52e78d6e0e62972c10b21c14b869709186a5c71b3437252e180c20eec20b80350132079296fc1a103c94b7632981630c9a055c26781bf065e02ec96dc6b7073d4b6601d8068a20f015488352d7835e05d48a78122a5ab187417b52d3809e00d2968c559259f19f432a52cd81761afc30a52cb812a0b0a964c2cb03de0a62887d10f05ed4b1e0e1810502854b1625a83f09c7f38f471f84b51c7144260d49109024d4b0e0e2837505d20e5a960c37521554afe29d87b90f761e543fe84950c821a1295ec5c925770e0c1498378a5731eb440b87ab0fa217942e3863f0d494ade07180a2a56b0c5c1bc52b3813a068a347c36d0d1a1a3c7fa52b1a09a1a92957c5470acd4ab628c9135255714f4954c7bf102d4a9e1b48326a54b089419252a386ce0c9a950c4850a094a7e2f286a6a53b0e0c89a529b85d20e7a94cc4d725194a5e1dd907c87b715943c287d487a70f4c00f83daa52b10bc2315293809a10c4948c3b507a94a3e289853ca51b11fc24d528b86220dfa944c7950f8a15943218492a50f147c27c528588de4a0e3ca8492a50308cc195527f86220caa93ec09d24f706140d05279826249de33f84d4a4cf499c93652758c9e15d402783b707a949ce23e849aa4e319fc0988352a4df0a941bf526d8bca172a935c5510bad49a62088502a4cf1ed43c152658f2a1464931c7b90a7549860c28504a4bf427c344525d8aaa00d292dc51309e922de174839c91071fec3444861916e220c188832b10c208944415259844a0caa92bc1d70a8549562aa85530069494e225853aa4a311fc281524f80f201dc2e5516585f64592926c22d0649492e15285d8a49315442ba5247854a0de2922c7890f55490e1888378a4830bac91fc1fb055d48f603c8073084d48ee03c8077245948e634292378ffa1f52213c455084d48d635e837aa4674514918c7a9245f1ff4344522d8a92173227bc47109ed44ce1748375226548ae33b86c08edf015c3b7876b21d648a637e800b0489489e03c84430df1489603d80e1018d488e1d9907aa4430134050521f876a107290ec6ef0ed1486e0e0908b81de031a3f5c05509421fac8458128a4331c3c37652178aae175a90ac0450141484e2428502a423070c082818ea41f02ec8d3920d8aae1852905c361028548260da8333024144be06a82d303e644ba903c13b028612e40b85205831e064c0868502a21b07bc88646d18da20912901c1bd03cd48060df81e6a3ff02740cf51fd8c6611aa8c7c55f231d47ee2ca859b0ca947e62bb83f0a3ef158432a43bf85c60c1a1dec3bf077a19528fac07705aa43ea3a5c07705aa1d2a8f9d11f07a947c63e387a909e145360af914c8e7b07b48a9873d048547be1878324a3db10ec37c51eb876612f483d51e9839604ea8f3c61b0bed43de38790f6a2f701748bd51e5883e021a8f1c0cb007201a28f0c4eb02f1477e31c846aa3bb06c40ba51db873a47661cf831706fd475e17181cd22ed47560e691c68e9b07bc14c874d0425474e074806ea3a3185c30a91cf8aae17728e6c57720f91cae0ed80870dde1caa8e5d11f07b147261a583450ca9471e17880c6a38b15442ee51c38e121bc28e0c5570b5146fe31a846aa25b44b40ed51bd876612d483d51bb8d7e469a8dcc41f07a946de1978396a36b18d4070846aa367142429b51b18dc6449a8d7c3b307a946b601983d6a357128409451a98df243da8d3c2f10c2d469609191a3a29e05e28d0c5dd0aa2157c11c512f807244ba8cfd07f0471011e023806ea33b1cdc107510d8596443414c519b85e21ad41ce51998d7e0bc41cf51818ae60f628afc7a30c8d456e3738068a2b30ecc1eb515781ca10cc05151558ae645461d983d8a25f0a648ad8068a24343cc034511f87720edc32a511585e21ad41cf474d8e6e1d32882c7bf0a7543c60778464a10f12f41f843578e82090a1a7c34f0c9a0d5a407c073223d202e02b91549013015c8824807819a44823ffc061210d1fde0d490f0899b133426747f580f2455a3f9c2d922bd1fbe02c912e8fd7110488a47e1835246023efc06122ed1f760d491588faf06a48a8408980e6022214bc2d3052d01a6029806882eb01d40ba424380ae090a045c073011505e603a8178810b01cc042440780f2101a1f4c05907d1091e02b82468497015c125424980ae0922094c0550251048e02a8122824b0154092412780aa049a090c0550241101603c8404881301e4204408780e6021a3e6c45508450a6603b8298881701e420547c78ffe1fca3e0c7ff0f991e863ff87a08f0b1ffc3e3477990161e12367c7f70d9d1cde3fb87368e131fdc38446f9900e1be2365c8070d951d9e40387788ecb1d9c3b247bf8f821efa3d6c7c10f591e8e3e087a28f371f043cd478b8f821e2a3bbc7c10eed1f463f587d68f9f1fac3e747898fd61e223bac7eb0ee91f263f587c88dab203c36a47b5901e1f423b0c7610fc11ece3b087b48f231d843c8430d8f660c323d8c7b30fbd1cee3d9873a8eb31f743d8472f8fba1cba366c8090d991cd640487348c8f1fd432346d58fde191a186c7590619005636a80148d9f1b3c00a46cd8d9a0052365c6cb0029439602b90e4a20703f402a9102a323069c8c850af80fe)) (q (ReplayFast.packedGroup 6 0x507e02f805b1aa601446d592b105b64daa97fc67725fd4fde1fa93f6a83b4ffca0dc1470a794fde02d805d1af2113422c84570cd2391c9fb892f107a1a2c0b38803039e1efc29e53f79c8e017c02d8d4927ee506a723c0c1016e05140f38e46a837016c02e8d0719d603dc06080b72832127426c940903ce06a469754198182505e3628534a387021c8e18112a81b016c0398079103633442188d72a813441c40e84d910314fde16d82cd1afa18b46b04669a7ee1a5c3349409018202dc0a281e7281a502ca0781472825505602d8d7aa827016c67c54118d7e0d62a07c05d00b6344aa06c06100ba0fd4771814b1e99502e02d8d3ca81319a4a0293f701821b0c363853509b64ffaa03c5470ac9391e02e805b1c8d045e08d811721f15016030805b203e500e1fa8daca7ef19a49fb940180c2016c80dcda707ea406a9ffc83508ae20f29fed1530dc6090437c53df8ce60d7c9ef53f98ce24bfa958c06100b636ac2bd8d8e90530304030805d1dce4064199857b200e4664818466990524ac433486c327e70304030805d0a6a4fcc29952ff80c2017423e84d0a563030433892b0905319a402f8fa500ba3bb49fd93f90186030405b93fd03ce3d5c0a5836310520ccc97f900ea7fb0db49fc53fb80b6369a9fcc6691fe64fde060806100ba1b0c29a85330ce24fce24284d0a56319b429a4e479c6e391c675805d00b648360a38d069c8f017471b805b1a5d38de723814b029a38da723ce4702923a828dfc24b0e2a04a27d4cd0d028e33ca450c0b7237d19a6334869b028a030405b86c703ce11ac4504d8580ba016c68883331b0924a66bc8ecf029239d2472cfa9203e15ec81f48279fc215ec7fd46698d2e209c1b68668913f4ac43db466989b6137436193f3241a19a444f88a68cd31b0c90693f30182136c29a80c327ee0e7c7ea89290cd20f9c4724929870e24a2906c0c300c2017c33785a90b561b1c90648e5818214d402f88ef11b6239429d87b7209a1a942bd8fa8a7ef01847f053f5a20a1aa2413c6c3104e4fcc41488350d8621041c390cd220b441440b53f38186030402f805d069e19cc1aa83170739209e1b48826a7e306140ce53ef80ba4fb60a5814d1c814fae0a5814d1c754fa6030805f0c0a16aa383c1130e0e01a29f3c05f00ba0e3418b8358a7cb20ec1f38830a7bf017c02e830f06a9228602e805b1d9635d40a58f38870b0e1419b489f914622849ef889ea7c7018402f93e18a9e16a28afd28924c5435e333915f21ad4f7e23790d70a761e743db53dd816e462a973d12525cd4f6e2e985d50b454f66166880aa7af0c5c1bd53d583da4f4e16d82448bbf155c2ef53d181764f3e35f8618a79b10c49e5c3b508294f2607681e4a78f0b4406786fc8eff101c2fb87b10efd4f162778178a78706bc07e8128a78301540db8700a77f0f0c32a53bd85a6092a9ddc1b5025146960d780fd028e469214bc5c5052d4ee63b085f6a76f173c9dac3c3082d4ece3e887aaa763017409e8029018d4ebe3fd93ad8f8a15929d5c47d275319fc32a53a78a9215929d2c35d21a94e8e2428503252e13529d0c1bf25c14e76289939d0c8619049cfc5c721d21a929cec51325724e3a9cdc6430ad54e663f28626a72f1e2c3e552918aea013c94853958aa20a7c2ec53938cfe132a1edc5e50a920f6c2e35391862a0caa9c7c51309e14e3604e82c2a39f020403f91cea7170bcc31053899ef23e142e28f8ea70f1e143f3538580f601fc11982c4a707089419653798a1e4de29c0c08100f610d29bfc4530c3d4df6040807d0a0d4dee1d690f8a6f3047c7675377a09a1a9a323c64726eb1e6c2495373880641029b8c6770a614dbe03d807f05854db6221936b8bf61ec43805369880613c29b3c47109294d96040807d26c142ee33590baa6c7100c2e6536188fe14229afc07b00fe0b122c2c5850ca9142e040807d090a149c285535d844a0b1236fc65f0dbd1b6636c88128dbf0ce434486df10094d6e4019046a6b311ac21a53578a2613ca9aac08100fa46129a9c07b00fa067a9a8c07b00fa06829a7c07b00fa05640cd534d8bca3fea3e3c7c710254d2e8798120a693013405153478c7e190c2535051826211f48285345840e082432a5343863a4d0632a820906fd4cfe3d387b90a794cf603b82cb0e014cee21f83ad07d245a4205533980ae07b4365533788860eb42bd83e8a66b03f48835333a5421072998c07908821be2997c2d903721bf2996c0cf01b2332a995c1ed041d4ca607182b901454c9e33086a6a64b03b4991c1bf018d4c860e080c6a63f0b7c15b931d83f60ab2406c80d0ff14c6e81e8fa70af6407298cc47109e54c5e2b69315a0ae1a1a981c05d26054c4e2429260a62315242b5530fa0860a2a986d2e1018e01f41bf530b84f60caa984c621260f1b6c4005305a27213ca981c06109a54c0607780e11b91398616682d11cc14bfe361839ea5f7167c12e52dd865e4b740df81e701760e5c18892faa5fb06bc07e8174a5f70cbc05d839f25f31b0c1b752f788424bd603492f38dca1bbc0658088a5e34bc48ad86f0a5e3032c01c8084a5df451c04252eda242048a8f2c0cb0072479423252e78b8a0a62970c07f05d2031a96bc0fd25ad4b7e06a8068a5bb194c0b1864d02ae133c96e84d125ce0cbc0df92eb25be0c7418f8371037e) (q (ReplayFast.packedGroup 6 0x2356030805d1d46052472448ab8a9220ee9d7868a8bf307440bb8459004e005c410882d0bf20f62416c06100ba016c26c847d280205a494690808bf31274030805d0bf23b8c80e8e8902c600ec07b883b1e9917e62b1849d00c2017c02e85730bf2058c4168eb71e46396c01d80f7107744843ee482d8ae615bc2b1806100ba20dc71f882d1d5920de2b1849d00c220dc41d80610dc61b9438787350246000c00780f70426394a41dd15325b2394a41bc1630182018405681b5035e06a47a18f191dee3d2c25b84af0e7a195419792ea8bf3018402f85f91f2d20b601d8384904305dc228845908ae19a4030883f105a1a2c3fd87f90f8a413441d883711560f2c2748820915740741e584e8907b16bc33d93e2907720f4a03883b1156178430288411197196435248ab80c2017c33d85ad114f15142b2488d8822175a42fc33305b24422410c06100be3e5c2b185730bf33dc401e8385a2a607b437287350425074622b845102ee016c0308d91070a017c6a6805d1a12113422c80c100a2009c6c781d1028a058c6778d3301ee06a4410849d0a6214d427586a110be1d5c37e91490e060cc4199877b0ec235fc35f8d950bf217ec2e0854d047e435c23c86cf080a00fc6c58cd30862105a42fc05f00c2016c6a682db05b2365435f8d7e9043016c030805d1a1206a407b805f1a9a030c060910705b60b4c16c8d951ab635fc35f8533073a13ac1ba91a51a390e1602d8061018201e403a88211b16347427f8cfc83a301840bb805b018202dc0e8829783ce34ca0e8c06102ee016c6c9805b02ee018402e8d09035219a46c784e7093a13a402f8d4d089a11640e88cef01ee051ca0482db059a36543168d6283a301840bb805b00ba34249ff814719dd05de226845908ae19a41fa8177125e1a2c3fd87f910061e54826875b0f7e074446a909b092e124c29e86410c8a11d42398471039e23f414b885f028e0e1441e485f91d2208402f805d00b601446888d030a4e24c435486a503560b642bd911b07d10e160a288210352441c09187190ee20fa41b088ab04820e1214bc05d00b635dc0b384e883a30a5c1fa805b03a24fdc6bb41d188ae05dc0e883671119074614b845702ee114446583f5089a11649ff8669104224bc34588030e36217c02f805d00b6340c0a883cb03a216fc140827b0aee341440d8d0090bf19a4497868b10061efc38d941b03ae054a40dc1ed27b10a5e334845702ee24bc34588030f7e1fec3ca83f5089a116402d94051af6503c67c80f71036507402d805f07ea355ca078da910420304030814509b2058c474853528160f9c0d48925052e19d42d582d910bd206e02d83f51b52113422884570cd213a426f88d5028a1274249881b08e223f20bbc3f5089a114433480c100b605dca028d7b1b52506424e88a709d2051440d8cfd8d8a14ca453c3f500b636a467c940528321274a0780c1016e136436281e70a66502c0a3881a90bf1afc6c3481b87ea016c6d48cf9281e501406080b71036208ca05481b835213ac07b91a50246349438884ff0ef650a46ce46fb8cea4fa214bc6a100b6017c6ab80510eae1c0c19987611b0e17ec35f8db082ef0fd4226845108b2115c33480c100ba016c02886c50c5218dc14b817710be1bec29a8da71af234446b484e709be12640a281630a0633dc69d80f70352206c4538daf05a21d5a453c0c301820cbc1cf8d849037016c039881b0862336a37dc45908a211341fa86290c6e115c362829702ee1bec42fc4eb018202dc02f805d00b601446a98d491aaa340c6ac8d4709fe0b446a78079075a10143c08703035234ac411c16303cd1bee242849d09d6017402d882309fe217c37d8d1519fa342a42fcdab19fa3662411c0c30182018402e805b1b5e13542bd867f0cf60e7c6c288a68df71274275844b0cd2009c00b882309b20f541ec84350b5e34640d486fb0af6217c04e884e8df7016c0288d6d1b3e0b3403c83ad0df6101268cc05b1a3215ec6be81631a7d3466493913b0d15208e27580c1016e016c0f388231a7e34d467ec3ad266e20ae8b484049047075c4118185105505de22b8459089a0fd43628629052e19a4060805b1a4614d40bb80c10a6a1274061805f00ba016c6878d5327e6348433f87f3073e360a0bbc49d09d6030405b805d00b60144a1084d903ce346469382db1abe33fc66f8cfd01f201d40d381769abf016c6af8d1719c206a407b81472811357e028807501fa06bc0bb4d2780ba016c68a8d2719f6469469f4d1980be017402d8d031a32339c8d28d2a9a47369c28292a10932137a14bc6690182017c02e805b00a2009c2998da71af235546888daf05b615ec14b8d2300ea06bc8a487030e3e1dc43b085f70b8210746cd9337093a139c0b18cf7232234ea14bc05b00be03042998d551b5e15ec16d805d1a2219a4028802303224b9c273814502c6068c67b8d3b279a03dc0d48d9b00f20a5c3ab8d5f065e44cc6c252e780b6017c6aa8daf0af6018402e92e71b0a50ac26a867f0cf6229aa15c06100be0174325864f0ca616b41ac88a6a5cf008c06090e100b6017c6aa8daf0af60b6c061806100ba009c1ba839f1abe0cbc33f81f3277a135439f864f25ce176420e8d9aa8530eb420254278af617eaa12c1af2669508e23884930f261d748c884f2a843009c00b85b907b1) (ReplayFast.packedGroup 6 0x1db6030901d05023f0a3a9c80d21a11d1602d8d768c0b0bdc39a875287cb0b340f6880f010e0f9437887410489170e33c93e68b573ce41fa8f368afb018402f87fb10021f143ba8d2707f616b432a86050c120c2448789090fe2114c2a488c507962412253c6c5122911e6030805f1f2d00462e18061004e005c008857d1d063a2423c847b918a0f5c229847a88f30044030805b19de017471c85c3018202dc23c88350296079c72444798b860044030805b19de15f47418e891cda3a1434e8913103e035c02f8e5b00a20514253882d0796236c23c8904894f0514030805b19de3a24742869d01ae017471c805f1cb6009c00b84df125e0f642b7883688f716e448744798cba1a143fd87f90f8a1e749a384a70ad211e423d803d03da4b8c8a9457d8b8600442d5844b016e11ac2da89070cd2244c32d8685076320043ba83f68023170c05b805f00220fd41d88e951cbe3a6c2358465083e10b4747882b120e15ec3178e9c876300441fa88a11d260fd47388e911a220a046828e6682a743cc3ee40118cd2016c67c85c300b633dc1d880111226207c0a2849d00be339c02e8cdf19d6030c0608051004e005c1d7815319e610e44168cf520f20f6425784b719c615bc32a81a901b6217c88493351a9a33b41978ce119f61afc1b983a082a7051424e805b00be339c030805d27ba1db467d8ce30af6058c483867b0b5a193c2684011893a016c67a84af096e016c67a805f19ce017466f8ceb0182014440f883512263474679941308720ebc6ad87451a9a1c0467d90eb002215f434288030e36054c1408ce904f633940f68243074e0cbc8cc8cec8023207c00889068e8b030405b805b01b61d126adc05d00b6337c06080b703521d160f38ce28023016c67583af00be339c02e8cdf00a235340088cfb061216121d8c05b0e8a19a42738cf4875f016c02f8ce7059a07de1408ce883eb07dc0fa86d480231bf43b583e900220ec41d7912b066a348a6a6c57b05b61bf43b583e900220ec41d7912b066a0cc4691c6850daa1fe23a2c05b19d61d14671816319e91d1602d805d039e05a402e805b19be06a402f8ce719ee170c060806100a219a440f88db0a6a14c448984df07ce127c25283e308fe241c33a8d2319e6504c06d86850ff61f1469386550b5a0c2435f87f119da07dc16c83330e89349e2a2856f0aca2412691c6a100ba016c66f81a900be339c05b805108d6119430d8605085a10cc67d8cf119920b6c066936c8b87030405b806100be017402d80510bf2170c3348cf319de33ac66f8cf719ea11ac232841f1a3a058c67181a91a4614c4275842d086633c46648079087e0eb4a098405019a18e49ee878119d239843814d23828a016c679849d19f21db602e805b19be06a405b846b00be339c0308cef00a218e49ee8ce919f6398406c84470af61db41f4800d0022441a3b6c76d0ed6422437e80090245347605b846508d6016c02f8ce700ba337c0308cef00a2139c24e8d0319c610b421981a919e2332403c843f019a504c31c93dd19d233ec730911b266d346697f928d0a65342e345883e9263153c2ba47778c9e192426845798d160fec08bc777100503fe166805122921c049ec86cd21d615f42bc80ff0202090c36a81170ff21a1441f480780ea201a48cc77b0e7d234e16c91608eff02dc817903908d6119420f842d105640aa2e1c5f90cd202dc02f89311a163a5472f8e9b08d61194216861b083e3a3c21f83ad105618bc74e82db0af61dfc49385c3257e1a2c46987fb07961f142b289189a2b01449f781a90fd120ae1d6843f018215dc37d85350a661274275882b07d1342e49885ab80c23a222d3c5ab0c92169a498c5f9016e01844988e8308d6018431a8e82926324c42fc88a11a16344613d8e549a1734047488e931a0b017c72e82cd01aa07b402e8e3b0182340c72593eb03521f5c8a99161065e1b8c73e9101233209142bd8e969a07030405b88229a030a047334cfda1421a2a498c5f9016e39c423586351ced24be01380172301208631a863b051d17e603081770bf239b42fc806102ee016c6b88fdf00ba3b24228845908ae19a40608149007603dc49786e30dca1bac38786ef21da1b4c4988e0b19fa20840b393c903323c0408981af0922048c24e84de904305dc02d80610bf235c402e8ec902923f7c334882109cd33f6030805f1f063ed416682f69263016c0308d710076021a497c05b00c235c401d805d1d92052403445f982ee113422884590182018402e81d10bf224bc0a289311c723b8401d853119fa13ac00880f91d3e13fc6828eda926317e422c845102ee0744497893102c6051422680c100c234047438e890a6213ac6818011000603f472284ff1d023416202915b0ef9340e0308e491a06454c13d8e529a0713ac0d4805f00c2396c06080510dc61c3c38e9209024205e473d832f1c8a466427f8e8b1d020b6c9134d0181ee33f60e885f90cd211640bb892f1262137c248814500761c1a498c1450182018402f805d004e005ca00901d1dbe3e5c74285310a6a03dc94683d90ae63dc48a986e30e1e482435b8ffe925f17e40e881770cd20304030805d09ce500476f8e850a620524946883f106220bc492c68b11fb1b7484d48e9816e079a2fcc5f9028a07440bb80c1016e017447481e711a923a60a6814b1c7d)))) (q (q (ReplayFast.packedGroup 6 0x44c00780fb04861b7c48944a380ba018402f8eb7004e005c49783d91d5a08562b1821488b7045c008814d0076018402f805d08b63f747ca8edd1f8203dc89386e30dca1c3c87687dd0226127424884a32031116e08b8011029a034c01d88f308b51db624881128a47045c06980110076018402e876d11e6337c2918ec899bf1db447981170022034c01d852300c201741408ee28edb10bc08b801100c23f7402e80611dba03dc0a680d300761db403486e30dca1c3c87687dd0226127424884a299a7034c03445238352148a482c8f3109923be0d480d30a4510be21781a900ba018405b846b0c6a3b8a217c117002202dc232846b11de10bc20f80610c6a18ec0a6803b1c3e3f1440e8901a28e449a217c0b708d6119421780610c6a18ec317902105b60534069806100a2405c7e29227236123be05b846b00c2017c31a8f9889471a6c26f411780b6018402e8d09002235c408b84a31a6606a407b814702461c4c396871111de363406d81db11e714e42fc48ef816e119420f86ef00b6018469988330866334a419c03f103b033404344a380c2016c6818d8e87f300fc14bc0cd2385045e05b811708d618d402d80611b25045e02d8061002235c414b836d00b601846c680111ae20a5c02e8d091b1e058c69983f90a72128c08b891287f319a42fc89130cba045e342811707f10a5e24e805b00c2017468480c1016e363c2738669103a363414b81470a7220d240ec49d00c2016c6c784e70cd21434270805d1a1202dc2328d031a66051c41a850f106611fc21685028f5f0a046964719a60e187a36bc3330fad148e0a5845ba25a01a21d8c6e300d10ebe400868a847f14843d9871880cb0cbc4044011816e0ec4032801128260fd42328e9480233384013801700ca0f541d88d05002202dc02e805b047e051426c816308ca0ebc66f8ce3120a33ca1d7c05f00ba0fd471d8e5d103a340211fcce11a0a1a742738017004e01946708d050d3a0f5424c80110a1a018402e84d50cfe0dbc008850d00c201746708027002e01941ea849909aa19341eb8573065507de02f805b1aa2036c69540898dde021a032c1f70762004402e8065094238ec4508e4080cb07dc00883b1088a3414670805f00ba0ebc044869d114238ec72e81b708b637242188e8d075a0a047338079059a03540288ced0dfa0514032876b01fe0fa4007823f2255116e450841f1a02032c01c805f1cba01441f28d1081130ebc20f8445016e017c02e8e951cbe3904216843308d63a3c6e780790072032c04493371d3a18cc73482cd1a2a340c727408981961da43778088875f016c222805d19e6337c477842d086606dc6788cc919f202dc235805b00be339c02893dd0c7233ec67493370ed64f1a0fbc011076211146828ce100ba016c1fa8cdf19f212843d783cb03ee14e483c8ce283ef016c477857319ca0ebc02e8cdf036e107c028845b0a4603740fb45238dae117a22dc45b0a4523be0398079199210c4678452380b6017c67381ed075e017466f81b700a21c0c3d9852310161a8430d80c300b615dc2f3861719f51ebe1d883f51a0a016c67c83af19c21a74008805d19be12840db805f19ce107c22288ef0f5e186c22d85bf0aee09ec3b78ce507d207b4006880a8f5f016c67c83af00ba337c0db80511a06338c06d845f0f1a1ebc99886f90a4233c403984eb279a3322477cce11a0a0ec402d83f50022030405b85391046338a1d8cd0519c2004406080b700c20ec474188ef0a72208c72448ef80c2016c6778e8911e61a7402e8e39036e10ec06b805f1cb601440138017120223bc37e87030e6e1d043c88d6307ae107c22f861b0b7e15dc13d824503da394a6b1c5630ae6394c01e821583da0852480c06100b633bc74488f30876017471c8027002e24047248d6307ae15cc40f87f71ca5358e030805d1c72016c677814b11e606dc06b850d00a2107c6b18dc508623a04281933108fe1b8c49791531ca5358e030805d1c72016c67788f3036e10ec06b80510072203a480c4eb00c2016c6778e8911e61a7402e8e39036e10ec06b805102c6240438187b30a42357e24e84e69ab707b41214901816e018400b807300f201d46e28e811c8a066421880a091e7017c0308e5b059a0a0473248ef80c201cc03c8dc5279a3a02420c06100ba193c32484d4894f179c1c39326876301846828ce10022143405b805d08d611942168e391d0206dc2208d5b0932140c34d884109b20ec446d88f30a3e129a1d8cce100221434682806100ba02dc2328e39036e10b474084411ab611ac24c85030d36210426c844b11de24041d8868a91df144c28786c511dd2106030805d1c72016c677850d1a06139c72484d5029619dc41988350a2621026adc061016e11942198dc500e6018402e8e3900be396c02d8cef016e11ac028869b0c7613a426f8e65028a12746764d4d89de390a682cd05114239da68ecceb1cda0fd47384d059ce2341402d83f519d534160308e6c99ef194c32684d48dbb1b742494ce199c2228474c481d888a01440db84a1103a33b606a82cd0df2441c371800300d133860308ce11d0a0fd47484ce180b633d23a2c0610e8a3f7c484c3f51fd9217e41b885e920b14e425088da8edb0bcc140885f106e1db242fc05b1b5120de1fa902e905b07cc405482b85a6448a406c67f20a1) (q (ReplayFast.packedGroup 6 0x2dc02f846b0c6a3e9c3bf862f124e15ec81e4541816e20a4235863501f6150441081e9016e20a423583f500c2017c3bf89070c5e4c6a410c50d09424c0c46d4541816e20a4232841f01f607a4008814907ea017c028868b10061efc2a08fa719c211e48158e31087e0eb43b185428a8303ec0f4868b10061efc05b882908ca107c235801102920fd4060805f00a211e4a10928d24e614c441083df09420f8c7d28e2f0ec61502414c01103d2052407d83f502ee018402e885f11da134c28688a319fa20a441a48a380ba018426980c11a3120a602f8f9f004e005c1ec83610b66228c414890691db03ec0f483f510be0304013801710420f9c25084a5205a1a142988803251a1efc1ec853b0b66241a410c01103d2052407d83f500ba016c46d88310d1605a440181cf10331efc2a1433586da23b20f4c0fb00b607a421c843f1b4233846cc41e983d2016c008805d066a05a440c8d3902ee03ec67188211b51338e02d805d02d234e46d088d591e620d2410c1a900be016c6a980f7018202dc1408d67059a0364883849d09424fec23593dd0a6a186c350941e866b05dc07d833510be235400880f703d2016c6d084390186030405b805103ca20846728d8319c633a4197839719de02cc8838723093a12849fd92fd20ee06146904cef8182016c008817701ee07a407d833510be368421c8ce51b06030c674832f073e06dc35b940099d305dc07d833510be016c6d0801101ee07a421c8ce3018202dc0f2882103ce23540288757036e07441b088a291ab017c02d8d53059a2352671c05b19c5339602d80c1016e0794410805f1aa6014416c8333036a1d5c671c0dd11ab0a046b3482180e601d466c81991a410cd605b801103d2119420f846b00be016c6a980f702ee0cd466c803f1042127446a87110e2e1bbc8758087019e359c3198dab256209cc9ea8d4291ab016c02f8d530186030490481251b060cbc362839e9043016c06080b703d20cd466c846b1042505c6d34821802200fc07b80fb022e1db63888745a1da044219ac05b236a36a20f4c05b0022051c69c8145018223a20bbce4701f6004402e805b03d2341c07b88210e8a35d421c941502ee06dc25083351ac22354674841f19ca016c0f4801100ba341c07b88211aea03ec671871121da1bbca0a805f1a9201443b6892f1a8207b436683ad1ae610c466880d1010d1db602d805d1a0e03dc3b64ce980b607a4008805d1a0e03dc671871121da5054013801707aa0f5c24885731a82010c0894ce599c61c4487681e900b6004402e8d0701ee0004a06841f19cd0cd602d805d1a0e017c6a48027002e0b3406e9107281246e4a06417783d2016c07d88211aea505402f8d4900c201746bc81770cd2244c19a88a3069e0e0c3a989150d7e1af46be83550af619442d68906866b19a4489805b1af20174683805f1a92018419983351ade1d4c34289150ff61afc35e87c51afa15ec4838d270b59338e0f4805b01f620846ba94150022017468380f700be352403092091ade045c6bc81770cd2244c3a989150d7e1af46be857b120e16b43288d2706aa1f244518801066a1a12397c72f03b5235602182771a81208602d805f016e20842354763807e01cc07b81a9103a033437886ed0e261b3c37c823d024111e605b870c83d303ec05b83f508f2032c0f48ff11c2a1c36219846483d311e406980d5019603ec1fa81e91f6e38148da8f2883d302dc8ef863700c203ec1fa84790196383c008805d1d9603dc06985ab00be3e1c01d80c3016e09dc7b381ed0e0e0c1c04e81e88e0f009c00b83d719ce158c386873b042511e6008803b00d203ec1fa8011007602dc37286ef08f23fc4232841f0866021c70a44798dca228423c801101f60fd402e8ecb01ee43b4377803b004e005c672841f0862021c7074479802203ec1fa805d1d9603dc02f8f870dca43b4371803b1fce01e41d6933919c63d9a10ac4a11061045e0db84a1024503ee03082151fc6085408b801100ba0184764814901ee00ec07d847911aa3f7406b87631fc206dc6748123093a33bc248870699df009c00b83d90b76137a674c117042a0184008803b01f60174764814911aa3f7406b80f70e22422487686e90226454c248892f1ec91d8e10a8061022e004401d80fb00ba3b240a488d51fba017c7c1850d0cd217e44898ce90ec60e0c199834f11451d8e0e783ab0ec61a2a674c1170022017403082151d92052401d80f700be3e0c02d82f3224e1b9414390ed19c71db449748d580c202dc8da8e0b019601a437286ef23c911e60308fdf042b03ec030821511aa11e47e14cdf8dca01a223cc8d50022045c01d8061004e005c66f814901ee338c23c91270dca43b439a827b1ee207b43b683d90ac6084a673c027002e33963b683d499c7018480e4ce1804e005c2169061251a0f5266fc06100ba3b7a46acd0301f51b7e04286f10e6e4caa291c1b70241128e985836e88b709cc2ba421585020184681901c81f7018407d8f37042a3cb41408f4c885f12441ea4215802203ec08b806100ba3a8c07b88d500be3c8c89386e50e6a43b401d81130922017c0308f23004e005c7a6892f07b2085478c40fb8022045c01d806100be01740a6842f0a46116c05681a903563b2475b8edd1d7e23cc8938edf1dc61b8c372869d220243b439a84a30922) (ReplayFast.packedGroup 6 0x14d214bc0fb002205dc0f483e10ec608f44798499120e207c0a280f700a20f7c14b866912261a1402d82d9059a0b6c3a787531ada24542c5857c87bf004407d817703d20f843b1823d11e6231406d81a90872058c0a2890503b64acc39886390f22186c22f429781b606a4369423d82c6051402d8027002e08f41ec83d709b2107c14b83df0c66365c69b83e301b220c2365c1ed0da10f8e07b805b106206a41d6843f00f2030402d8051059a1dfc1f184a10ef622846d14633828a058c11e8027002e0f6426c829707be0f5c20f80f70182016c028847919aa332c03c843f075a1b340d48ccf01b20b343bf88a307c50f7e02f805b1aa211e46664297802e009c1eb841f07b2124407b805f00b600fc1ef82971a550f7e01f8083002e009c1eb841f018202dc02d805107be34dc69a846b087e186c31986cb1a5a4cb446081b7036a34ec698853501121a8435f87db284e34fa365c05b050234f2319c2cd05b634b43198d3e847b058c0a280f700be016c0288027002e20a4039803f0dd6365c6a88d37087e0eb40d480cd07be107c1ea849109ba044c37387050e1e1b2c11e87e08dd720a40b181450dd6107c1e586cd007e03dc02f805b11da34ac6a780cd0e8923b601f808300b601441ef8d2d1a6a4cb416688c1036e19a426f849d01121da499b8d3f27ba34f2460c051007e01cc07b808907c50f7e01f807301ee06a406683df103920a60b1814501ee030402f805b00a220a423c86eb19aa332c666841f00f210fc1d681a90d9a333c06c82cd0efe0f8c24e88a389421dec66d88a1880a217e27585308d9b18ec366482982c6016c69b8829106335941408da4905306a402d8d97087e01e402f8d51028a03dc02880d9059a1dfc3ab849d09420ccc6d18d8101821adc29a476387c207a40bb8163028a004407b80fb016e017c02d8027002e20a43b183d507ae105420b849109b2217c6a88d37035222846b28831059a036466b80a1033a13fc6d1844509425022450c763002e009c1eb84170aa205dc22dc28108b5217e07d885f118a230425085f890bf018402f845108a6236c48783e7120e16bc2ff85a6906300fc27580f71a6e06a408987050e1e1c7408b81791b4613fc68f476383d220a41f0817702c6051400880f701f6017c02d8051083e10c441888a110be228c6a88d370352033441983df8de21bbc38983e3024602c41ef87629147004401f83e103d205dc0b1814501a20a04a0581a911e61caa42fc3e102ee016c42f48a180b601cc42fc28119b920c621881e910520f840bb816300b620c40398cd7199623cc40f48318862107c0f4882907c205dc0b180fb0022030402d8023106234dc6968ccb0872037442f81b7035e34ec68b84ff0346064242fc03f00b6017c69582cd00a2203a418c431083e20a41f08145002203dc07d805f00b601440d4883119ae333466780db11e60b34369c6d303b520c60d483e1028a004407b80fb00be016c028803f019a20cc39586ef11e60f8c6a882cd1ac920a621686ea904309ec694477f83520364883474f80be016c6b582cd1aad0f8e38883e322911ca614a874f26791c1e19792c28dcf03dc88386f9093a1c1438346d38e5a1ca438986f907c70f8c09146cd816e11aa31cc0c3016e0c1a1f0c6cd08f218e43668011007607a40bb8163028a017c1f08de30dd6032c20f92f487c318e407d8011007607a40bb80f70da6058c0a28051050237b406583e104e63c7a369c6390d9a07a40bb816301f6004436980cb01aa3792369c163028a02dc37386d30c3611aa375c0b708c91b9e01d80f700a2379479983e104f63c52369d127059a1bac36982f68c731b3407d8011028a1dfc23c80d30076448405b8465083e11ac02886e701ee030408b87dd093a0f7c1f18763282e38cc31c8e068eff1b3407d8011028a034c01d80f7016e017c232841f08f210b44508df91f3a1d1640e91c3087e0eb437886ed0e261c743b3811728461012383c82102251b3607d8011007607a40bb8163028a1d14069877f0d9a01a41fa805f007603dc06086e30dca1c3c3b390ed022e1f746738fa1093a0f7c1f1841f086214c47cd84eb08091b36069803b105201a436680510dce0fd401d80f70dc61b9438790ed0fba339c1ef843105023f1c7b0807926711b3606983f5007603dc0288f7500d207b437186e50e0e1c3c21887dd204e0f7c03c86cc9053014437383f504f609cc7e546e78352034c07b9127059a1b8c373870f22021f741f383e324511dfe1fa88290efe09ec715477f81a600ec3bf482981a60fd401d80f700be014441888291f460f847ba483181a60fd4060805f1bee37bc8a986e30e1e440408b87dd241238a424e83e71c3214d49ea86bf1c5920a634e80d3007603dc03486e30dca1c3c87687dd02261274410c49109bd1dfe03480d300764bba1f0c07307c11d161fa803b01ee017c0288f251eaa1d146f48073019609ec78d83e183da0f848a983df25c51d163a2827b1e351d1602f8f25007601440f6870708620a047a78f2f00f20eb4971912687c307b403980cb22a61b8c38791012672048c1f080ad04891506345833588e21b720f4c01103d2052407d81770a821d1428684a126060cd4418474581f615040f4801102920fd401d80f702ee017c3bf885f1f3e0a047e491270e8a1b923bfc66907ea))) (q (ReplayFast.packedGroup 6 0x6ec0634ce9860633a267fc5b90ae933f691b90da99f743fc1634cf3845215d2441c8830f2a1f4c24986430b9933c60eb893699df080417382b499d3089c1634ce7809e339617f82c699c70a740c580c699c32d8c2f88b7099b70bac30a4cd793e249b44fa4cd5a08e2bba669d0d10a92333e91b85cc999b06ec0f24ccb809e4632497c1cb240d249e0d891f48e9706c43a5491581b2021208ac0cd0229243e03993c6920f015c997480d89b220323f5c1b70fd51b4e32e86d28d9b01ec366490581da480a480c041010d23ce2f2939c91db06cc9e248e7807a4caa46dc2e3264923560e08534918b00fc04248c188ee4a1a451c2d505291fd621f87f48fdf0b5c3f743df838e0f7a450c2ef25f5216e1c390cc90af07348cc47e180aa1f82427c4d727f121362e890ae905f0b9c82d481f903e20bc051483f809608e241bc5b520f920d61da8416906309fc142863c905f007c20b4829830a141a412c18510431414329837e903f02ec1578033082d207617580c6903301e4473904111f51e1e34287fd0f0d1f6e0c285f88f5f0c5c1a8478da46241023b1c01b006249cc1ec474f8ca216a23a2c627260e1a2a39cc65306a91cc6188837a8e5705c40a0470b85d6174c3094705839a1afc29946fb83e64ef2375c52725411b9e7f58ffd0b8a3eb2369c46f09550ade1bf82b721291b466d4883720390f8e01c83e28d9b016c06f91c68d971c54093463983da0b64121463381be48522fcc47f0a0915f632a911f0af3156c01a41d18cb2074223dc37f074111e62c6907c87cb080485443e381964bc21efc4ff0a650e162ae840f0bad085601d92de83ef07241cf41e983f209720bbc2a5058103ee39a873e80a3012403740178cb6151c9d78686802b15ec9e94011816e017c02e801101f605dc00a801700a200ec1fa8ebb1dce3bbc23c8dd9019611949ee841f1de215ec13d8eb1010e44fc9ea405180ba016c687401780ba016c00a817701f6005c0288d0319fd014602e80b700a20fd402e8d031d4901462358d030c6a3aa200bc05d002a05dc07d801100be073c0fb803b07ea053400b841f00a2068c0f48eb91dd6375c140881d12023b020f4c05d016e018402f846b0c6a18bc75e8ef30b4e15ec4274051802e11e420f814d01a60fd402e80c100be014475c8eeb08620a047728ec100f210fc1d682cd224e1b8c3b386f9080a06ac0d684eb1daa3ba435b8532802f053406983f50076017405b805f004e005c2328eb91dd60f5c2b1857303d107de00a805d00b608540e780b703462414686846b00b601740fb421580b6005402e82151a1a23cc1ef838510990f7ea078027002e11ea1c2c05b002a017410a8d0d11e6027442d435783561d4a10ac05b00ba02dc23581f78c6a344a0f4c3851d5d03fe0cc80a0802b00540f48177002203fc10a869d03ee051c41f857903d205dc10a869d002a00440fb8147035203dc01d80d309ce127497641f7802203ec0bb81e9002a03fc10a83df03ee1a741ab43df82ee340c0f4423d88e2124a0fbc0b700be016c02881491a5634dc23c8281199634b401f932d08ca107c0fb421583d205dc008823d042a052402d8d031a79085600a81e901f60f7c1f184d7042a19a21f1c17703d20f7c34a823d01fe005407d806100ba009c00b83d9105e4f8c9f288350cd2143426a846d09261e541f0c7b90a850f7e00a823d01fe0d5e41a8d0b1032200a11ec0ff002a07a400880f7028e06a411e84e71a16127440081230eea422437483fb0076334a11ec1e90d3605da0e8c6e10d4903fe00a801101fe051c46a4115807e1caa07fc0fb07ea00540f4801101ee05dc02d823d1a06502c665869d050213a46968491022a107c21883cb1a6a01e41d6882101f60fd402d805f1a560b3406e81e902ee502c34e8439002a004407b804303da4ce41ab80ff0f1a186c0db81d108bd045602d805f1a56009c00b83d70ac615cc694804303da084c39c870b02290d5e02d805f1a5601442df857704f61b2c694423d83d2004407d8177002a00fc1ab841f01a20fd4681940b050209ec02d8d2d00be34ac04180511a520b1c11e41f783ee20821abc1e901f605dc1fa8d03002e009c1eb8083281615cc14082c710b6114442b423d904a07de0f682cd010e0f94378811b06ad005607d801102ee07a41f08763047a10e4225816300be016c00a81f71a56353c6ab88f300f20f7c1408d4687bf016c02f81631a5606a40a280f707be016c02f81631a560514060849d094235541f182cf05a2352c6ac84a58d7e14d21f1c1a901ee030c060805f00b601443ab832f074e4b6c6a54297a6121a1200ac0fb002205dc0f483e10ec608f40b1814501ee0a5c24e84d9002a06a406d88f307bf43dc0914015804e005c1ea841f087203dc061805b00a234d4a058079075a24bc1408d291a5a010c0f680dd059a005488387710f0206dc0da933707d2101c69d8d311a7e15dc2e093ce852f03ec008817703d20f843b1823d0872058c0a280f700b60a5c69a940b00f20f7c2fc8459036e128488382cd0f5d0f7e0f4817702c60f8407d940b0d3a137c24c805b0182236c48983e70942129424f8685120e34ec29a86750af90a5e00880fb02ee07a41f08763047a0304013801711e6236c1f384a1094a127c483866909be0a5c20f845307ae243c2d794050df6) (q (ReplayFast.packedGroup 6 0x152467e89dd13da333c75183790c9a194478c8f94999f0ff41498cce9d1f220c3ed86c513ea220c23f87db07fa33f44f68e8f082d3f160278e389f83144c3d4881324b6375e6eb90d89d7f17c475f90e9264d3e9618b86730ca93e8e58e8b2b163e2c8c2898f649f430e7c1bc4f9da14243421c0c31707013e6e98a93a699fb33f475f4f659d7e43a47b24f99a74e4dd43e54f958b6a168a7bac38325693d962f886610d493af612b8ebc9d2f152474b48839106487a7b0c30127193d0e184837e9d0b0644742837c9e670a4c9164f2f8a321a92794c3e70d1220043e7857e9e4b151c32d90589e47196c5734f1b8aea0f3c92e4f198bc2171c8748e329d731e6c84d488391063ae44e38ee3830a2094282865306f60ba421882af033e3b8c01293a09e2b0c5c77bc67d06a93bce94b84ca9de3140432a4eeb818a0782772d30d1dc7024c0d04edf96e617c45b24305860a45ca76ec429272e15aa75cc8831d7220944e34edb87824efa760c5af1d3a169c12f863c9d7f15342f885c6903f207c93d4ebd8cfa1eba75cc883103e49ec4e34eaf80ba1352756c04b0141220e36388829d473ab41cf48839106335c7514d6586020b02441c6c51106396c6b24ead81760bec20b82c3003e028272dc3011d0d359666b8e5b13d2335c72d89ef19ae396c4f9888319ae396c41085011ac93a5e2b2905721a1359674683fd1d5a27ac4fa89e11aca277482387fb0f8a1de49888429041a020c1624d65862e0de41c18eaf1d2e27946b287929d6f08341604eaf8cfa132c26a813109d13ab64f5801713d93a8e72d89e29d3f18cc1634e9d8a9e16bc2ba4e9b891a063428248838d8a1b1c4414e97a1362792441c3fd19ae396c14989e313e627bc4fa865911053a3e18b92d09bdb37b45b64e8d8776105a745c65306f5396e0c285050782105a66bccd7104a396c90f4e8784520b02742c19123b13a0e18b838b06f13a061bf8e7b86f207140c84e67a2ca399c11082c09cd30c041614e5b8102335c2068821031606344218e5a9ccf459401a809b0585396e8b282c10586026c10c80349c570f0420e47638cee195214dc29b0ec639041e682a1013a350604083b51c551d8e1e587629a67147c278476393de1d8c14d829307fa27a44f5922d13ce1f646a089e499a7411424d476399a60a84040829b1c820f34822829d211e0a4c1fe876309ae364c18f8d571a6619dc32a854513de27cc2e687d50ffa1e1434293a70cbe2b926c9c081076a00d23b1c081079a0ed43b180349a6739048478081076a00d418f810f1aae07dc1bd4d17a4be14f2669c2a1053639040408d17208a0a6c669837506ee34cc3648d930d8248ac32b8e5a9ccb143c3af4e5b93ce27c44f489f30ebe143c4f24d938d5a4efc20e4d33853627bc66983fd0d86364a669c2930d8a1b1c1e583fd13de27cc4fa8cd313d5345e00f841c8537020423f840d0a0a396c6998e5f013a060c0bf83cd0536345a730c7d50f0a4e9a14dc1fb05360b1c06380ed2565397e23f85051cb6277a72ec4570a85396e2068081030a210c0c68e5585420f3401a4e538d061b22725c031083939261748e47838a0e72722c7a724c5390e86d8b669c83009c20e4e3f8dba1a2a71dc1cf256538e618082c69a3311c468c4e338cca0e1c3534e2f83ba031a716c63f0d09346668c84929c3f0e3470f4e2b806a38a60c081a09a47153432d8d229c3f19e43604e198f361f2a703c6750b59082610481fb0ae937e6019841c9b332c746cc8b249bef193c32484ca9bd3153c6f44def838604140c84ded870e2ba26f4c5b30b4536666cc8b2a9bcb49b432c92389bc71f543fe868a9bb31fec3454dd7870605cc1bd4db18b62153c6cb4daf8fa636ae3f2861e9b4f1a746974d9f88ae187a6cdc6610bce1a926cccb2711e62c7a6cacd9518d1364e4f48d9313e9365e33785a29b2b179c6304d9393ce23cc4f84d8f8bca17c46534c638bca17c46314c4b8a2614646254d8d8bca17c45b14d8b88e24e3a6c2c471271e19649184d7f806a0c7c6b6c4890ca9352e5a18b6b16da352c59a4d6988e21e9427b4d65a09a44d26b1c471271e1e963d284929ab3144c86c4c778a3e31da6abc489026e49da6aac5f10735354686d8d4fa5121fea6a5c51f0ea5351e02783d8993332646574d418f5a410266bccd7243d34fe28987529933144c64c4d3ba09a216a69ac75d0f6d34c63ae84f699af335c04e81a124fa10340c1817f1a611cae395816e9a6302746988d35058d34c60408d309a6b34cc17f91669a67009406182b49a6307ec1138d169a5b03140f34d2b8a8634a684f868a9a4f178c6334ce387ce15fa66bcce319ad348628c853c99af335c4ef4d1fa0f616b268cc79b1006434268bc2b51a2b030c01a4d11a09a340a684c5b30ae933a62f2839a8dc31964370913499af1414329837b05421234950829319d21034684838307fa27bc4fa89e919ae27943e888152269343693685e51a171f4440a86a69a1302041fe86c3071a27bc4218035079e27ac4f989dd199f1524667904699d31414329837b07060a8414e848d2542103404086c50d8e33a442180c7071627d44f489f313ca277489a8d05a09e411a671cce313bd339e7358e790d4639d2671c2a1031a1034040884319c600d404a8ce699d302dc04a8ce90069340e2f393269a03) (ReplayFast.packedGroup 6 0x30406191da8f0f0a9c1e783c700fa06140be81811dbe14cc420821d0f0d210678d88410ae9345603e915b20fa3abc8f242a7854e06144278d410d6e0dec1be8653063e01fc2848d151dc702640d04d41854e213c0c28cd58a6a21be05e90d6909f3b8c41446af80f6020405a9358854f0044357935110de170c26f83cf078e479466a802f1a820a9c33c86b1216a0dbc427817d2362031a7f4c54d0bc63ca266ad1b523ca0de43588d408d5f1abc43747eb883a10d2357c011078e0f3c9a890230b86137c8da91e5005e350433a86af0d621ab41f98cd5109e10747398ecd1fd23f4c7f98fdf1fee3e2407b92150af61faa811c38d0cf233543d74edf8b721b22010c07d0042497272fc2091125352e8178f590a7240e26a0c02f091e456a66ac05f07ca23a68da837891274afc8f2486f8d920044437487b80fa00ac80b486f879e0f1c9a891e50aaa16e472f486b9d9a3e246bb8fb91ce63f4c16c8333029203548c1484fa58e050c06290b4907b196432f865b178d1a5609e834e8b870f2c1e483d10b861a54188836b26a20cac1119095237247940be88e88d2b0f2c2e186c708c60f24435841b07a21a5423e84d7109e19c48ad91e510f62244445886f10f2115c20190228d2b170c36183cb0b861b1c231886b07a20f2429790a9204a4b9c22b8669205a12649a891e522b61a547f745c387a20f242e1831126a20cac1118787802247922e1c86b07a20f241e5883d0d8a1e1c23e86772182456c43d91f523ca170c981889290f721f443d91e48f0f0f2c435883d0d8a0f2420d878714724cac22b8cd516d62d1c8c08b3899ab4cac22b846319aa4bbc97a4cd5a38e489c24c902d20464bb42018a3e8f0f2cf45978b0d169e2d4c5a884030cba114c3c3842290d711fc0c291610a1120f636483d107920f2c76f886b08fa43048fa883d19aa290241ece9d107a19ec83f91e499ab28e42288cd516d62dcc5a38b650a26449a66acd4b0a761eec3fe8cd521b635026a5ca4d0a2628fa443cb6d0a262d0a435c3c90796106c1e8852f1482352c973932502e6431c8fa84e7236a40a443a8887080621aa863d0c72692068276fc3d107920c5c6a5847d218219fc7e591f522b6405c8f2817d25b5352e1e5852f14824b9c9928173202e0dfc8c8837b212a082427383831d3a18a46a592d91dbe40ea992d2e7147211449928b2d166a100c69a532b966e2c545a28b690806114489f5325947e4c6e8a2850f1c894c5620184511a694c2e1889309845a0caa983c68510061efc29d845514914c0e5248a350cbe1a1440088030db61efc51c92ff88aa189c97dc3a90a854bd634287fb148e1e9c51e8a3f2082100c51c52f18a9a178c2e452ef8cbe197456f4d358a7634d427a52ed9686143c59a52eb966e2d144bb937915d54b8e2d485a304aa1852812d2e725c64094337908f1b61409658a8b4516d2100c81252e7a5be2d242878b3aa5c72cdc58a8b4516d22dc45b1850f224d40d62f2903525bf14642898b2c8e33114c38c52db8a66210296cce430ff61f4c5228a47149a15342f892bd148a291c6aa8a4ca1532cf45978b0d169e2d545a8840321514afe06182aea56b2cdc89a8b70a56346641bd929d837e0672721d0d11c854a1e3d38a471472414c51f525d86f60df403f91b4a4731974732522980fa01fc1be5227a38e213290ac38306660de41f28f88a40f11f43b151f5816a02f40f39352a3cb46d401a91df8302405a8ecd09f0302427c8b4817d0279471e84f817d0a61470e55a9145154d46e69a881a3033a4d240c080b700693d1e7a390070a72403a8dac31d063e00d28d8c1df0346037c0b451a58aaa082a8ccc19d034203840f351918342405c863801d0145463622b9181880644fa8b9c65d0cbe2e7a68ac185081a1abc35b93431a2a42d28b4c317071a19e47208358909b0c5c70f838d0cf20de44268654a1df044c87781daa2c30f2c41a515b863a155432a5147880623ca89fc50f1c8a4102889c0552225441633191050d4944ce2a685f1257a4c9a812c451204944b633e82570a9e16cc2d2512788063d92891d22f0fcd446e98490d0a2130e0c82850e9a0f616a286bc0c5039a42d26d8c54f0b6236c2857c5e521a2200436d8d9ea15311dc28f92b909e136c66d885a905de1852699c4771a654146339831706f20dec1f2817d0302414283ac5b720e942860b9909f862e0e341bd50818526416e18b838d06f1207e4128ee3103d0a6e14d905b08313d8609d84d48537333c4418a47053627bc6678f61148d324e00b8c92a0f3413494e505b91061f6c66789eea0b30bf41434ccf8d8e333a828c3590f5e0d9409e504f870e44d25d7cbaf070e3272813c51310b5408633e855b0ca939a628f851318f537e633d84e69a8319645a68b4112e6144c0eb8d16999f333c20c8ccf1bf23502720c3e506f135064418d41053639a26a0c883199e271c72083cd0862350280bc37f06f60ba41574fdd88a214ea7e5c317275539a62188e689f8f19441bc4e678aaa397e10e8574999f333c41a88830fb6271c441847f0fb61414206818b1d36020472f80111ccd335e33d8654999f333c44187db138d333e66b8cce9e330c5c1c483789d4715249d64e8f81b2206a67ec67d0af9333e44187db13e6220c3ed86c513ea11fc2828e8f1d1a1b140c583fd13d6))))) (q (q (q (ReplayFast.packedGroup 6 0x40d27ead2e70a5e471c05d806f25d60df47ea83e505be4c92975c2ed05e20b8c97593258d3a0a2a975d34d25d54c56958831126171b0c52650b5833a466406281bf2169342e68592838a92172268ccd8d0bc62d9a334c6c3030a19a494184851a314a0e0c28cd50ca6405c00e91908cd30614941867126aa4c4c242850d0a1219a420692bd25eb3b8c8da52bda682405a941c1850d86030466a865308fe122c80b801d07b133560c28cd524c148ce9c38626a2bf115c8af516181ce068a893c457251236aa86cc4711f3140a69d985c6a04703045215019830a4d827f4c46f1f313e8e0eb89569e6706149584e5f92ae047c54f4d69880608f46b4879902e61f44799837e9a6b254454581d70a1e14f2636c75d0f85213e22984228c8f11bc323481f830a3102111c65d1fd10306111818518da0304363884f18da030411186c3030a207c43792bd2536194c68cc509082e007c8c84c6d844631960c283111881315e22a92569897075c72e4c438cba48ca620d0950655088e111930b0d860302561c109027d28e697a853a90eb121c3b1479786b60c9a3c3c4870ca90ffe0b98d148447088c1ff86c90f2e16e4008831120520604992887b10ea15d41e3905e8ed3144c32c922f0f52204c68a90d90b8705cc1c1873087ff170c1ff8a8f07fe2b0c55583ff04463464560440182e645821ffc5c304461e5c188878707fe2a6c5468a950802100c53c44018a2623cc7b2840121a21ff47e0440198ca16bc63643ff84460ffc55884710802310c9968fa309de4c1a200c5130f4a1fec868930718810ffe111879714722adc1888a7d08a2499455a90d10ff620043fc88030ef21e543e98775209a1efc211842b0926125c89983fb07ee150c20083ff08ea00fc0a683e9022243b43b44a39844628e486f8a889473144c98387a50ff6434454347a588e24a0a3c3c5c304461e5c188912702e61e1c54d8a8d152a29e428993148f0f170c11187970622449c0b98787156211c424987930eba345462547878f4a2adc3d28a7d04461e5c2e187a506224c94893927508a2499451c8786910f1f4c82691328f0f1e5c1889325153a2abc55a87870be219541cd867f070e295a3d2c5c304461e5c188912702e6221c23887a51a29312e9968c4294732a742a7867b0caa121c1ea4887a65a2a22111c5bb110e0f3c36386af078e088c5208887079e1b1c35783c70446170c51d8887079e1b1c35783c7044628fc363847109261e4c3ae8a4d0a26345433481732045088e72f831124860dfc0e281810446420c78d835f004a224a111c22318ae417a443c88714fe221c53e88871472221c2e1836b1a6a14bc2708a890a2640e2443c5c3083e221c188912702e6312c5478aab1ad2100c55e4c4b883e170c4438d350622449c0b99019265e1144625931b0806314269ac311264a170c893932b07a9315e9ef8892989734d498d8c4b18ad4cbe2e1841f110e0c448938173265a4062995c4872655224e188887b006a224c061839f24854cb698385131ad2100c5695019883e170c4438311264a449c0be818106d61144363927508c64cac29784e1027a2a74773902d07aa12841d99018a65719c43c38654a64b08dc1955265a4ca426a443ca41147e221c51d530788a2432c11e53038a32366a97ac7bf0fd94bb68c892db809a068296cc5e51c654b3e1b1869ea57f0d9434f529b86fe4a6c1bd52bd830a170c18b9126a50f058c0ce52638bc632aa427c84f0a1a19a42dd9023879e1abc811522785be0de2757c7e50fc61f4c82686a50d5618fc95e40c19496170c3cb818501823abc52092270dd6427c97792630a1a4c1c51c5263830a14143299126a44f170c3cb80c11d5e1b228e3c39f2169449e1bf837b05d2449a40fc185103e141a757c1851d5e471a90ac50d2625471e2dc929124ea14228dcc1732189460e52691471471437612885a89e870d8486e4d4185263d0a3cbc0c10b861e5c8c18d41162e2ca45a390df16d5350606085c30f2e460c6a08a3f147211c47d1823d08061e6c9ad8ae8910f11c42288fa3047a100c3ca888724c539162898e45271d460e5718b53163e366459e50df88e2437a7d1c4511f45437e22884031f47124c21187898f121e626ccc65f21be08f23cbc0c10b861e5c84f905b02e61b148dc850d1b32290451f8471250e1ee429d8457149136665838b1d164a4c5458f4797862e03046cc8a41147e1e5c3d48a4d148e28e42018d8a8f2f1e5c11e4d998b862c1c5958b1d164a2c7c201851308a236647d191831a6946e670f82eb224d46460ce81a101c2028a8c1c1730b5e40a28b0c47120a5449e15790d7803a00cc1ea50a980920a2a814ceaf212a15d2812c54f259d36162018d849a2b11c49ab48758aaa154c8f242a78a4e4c4a060ca4b1a8203041538d150dd60f3c75786c50d5e0f1c43a8e3ea0473abc2ba83c7212e479268ac0c10d8a1abc1538185079e0f1c68a8d4110ea38fc525487588da11c43b1887523693b7e00891b49a83170c51d4d158cee193c32885550a9e345444986b706f121062f885c88f0f05f40c2807d0aaa154c96d91e481830a9c2e183c7079e1e1c4208edf1d5e15d484a86530c9a35041e783c7018210cc0d04eaf8ca2155480b4d41890a142494981a090830dec1be8021063a224a060c65506e2107421a807b236a) (q (ReplayFast.packedGroup 6 0x86c11591e5090e0ef426a4a57871a19e454147a9866e1e8e060836b15951e1618891450a2b05cc6204337866e29043d48785066e295c1538677157a2aac23887a314b20e3428a47a38f0a0cdc3d18abc8f530cdc5474785954e0cde52b82a7066e1e143d48f570cee28fc52384711faa28d428ad09f20b605cc14985151bb13f562a4865f208e1fec3f8830906f60de40b982930a293d5e1c68eaf948e28d4751d0471c833a8c3fd48598d8a29223d4ca5710b20cda3c2c8591d5e0a9c3c28e4115611e163988173248649fc10681fb055e0bac915850d26321ea43c2922f0c7e159a757c38d1c822b5452e4e41a4fe353e10684ec875f1f241d74c6da4624c6256ac65f156f353c3424aa98cbe2b5242cc36b15a20a9c86c8ab48e5308ac1954337947635a452b867706d631b419b44ed956e1a2a19bc311054e19dc19b8731248605cc1498a95151a294c951895103ae411c3fd88030fa614543df922d09da14f228ac7a70fa613cc94183398a1a1784360433786220a9c1c18a8d152a216452985490cbe4a8c4a881d7208e2aa43fc8803100a1d6c3df87650a8614f41d5851101ba14543228339066e046c27685cd03e61ca228ac65f0a9221640eb904715521fec40188050fe21efc3b2830b0a8614f41d585150a22037439492830c3a1b1454b472985961ca26c7c0dd0c3a0b443a847a38cbe308c18887a29ad30dac54c4c6d871a2a0e1ad8a8294af295c5208a5718da35a469a8d8f147e367e51a8a3d208e143c3fd88030f4e1efc8a291b90a79363e0c2909f146a28f447e90469ad3295c6a0c36b149534d61c6867923b20d845414c6d94ae28ea611c685156f415c9884a5786224a8c1888a57156e47648b98abd15ab1a143fd8ac78f8a1e8c9884ab794ae2a9e1b58ac094af0c449518ac718ca0dac8ec8ab702e60c445538a5f14ae310c52a4aa7954e197c34487fb06561f143ca820d2736124a553cab512be11c48e18aa70f5219ac08f850f0f4212a2563c31125464764632836b1532294c82388030f7e34d45464ab786224ac2559c1850e620c4495e86bd24c12aa63ea87fd208e2a62552cc6d2621191e335864695374ddc3f14a83862e39043d746ab8cc611dc28f93050d510dae1b586ab14812a0601791de94f3147c611496182e642d24aec099034525560c2840d25e919a66c79263196517d63c287ba8b874aac35443ffa18a4ab21b5c0c10cd20ffc2e1836b155a2a0456390cf21be2a421b5c5c30182290c06086690b862ab41ff86c306d625545668a81158e2a944ab45c39506170c2fa479fa26a0e9429e45c395060ffc361836b0f3e170c867895d0a262584289831114f24c1c54a4a799ad21b1c54b4961929e075c29e87b90f4a29e24aec5c312ba433c1888a9a92bb1b1c62345c386d6258455985c30d8e25722e1c51303ae2a9455184770b8642b429e8aa914b92a960eb851308062a9499f9040954b1b1c5524ab386d6253c28981d714f611dc2e190ad0a7a2944554d1c70f6d2586544896103ae2aa4287853d0f722b4c3d39372953b075c29e47a3841a0caa3cfca830cd21b1c55945c38cc6144c3cf87a30f4e205c8a285c30d512a0e1ff86c315062a748c18a46953b19a451f8a8387fe1b0c334836b12aa433c54e8eaf0a263f546a08a8312b611540eb8d9f20e52a768678311156e2a2454dcad31ad22a6a4aac36b07fe19a43618f5712aa144c81a8a831546115456a8a9ca06b144c2f288f30806253c53d81d70cc6227a7abcab715122b4c8c68aa89b3f432411e4d418a260c446cf4ad58a7605cc3db90790e610ffe06083ff0d56290a1ffcd4107fe17d63638a4887ff1b0c33486c70bea350456a8ab30a260c441b590cf12ba0ffc54b4d419eae291c6a08f570bea179489390cf14753d5e6a085f50cd20c441b590cf1d5e144c7ea8f5712b60ffe0eb853d0f721e9c1ff4f578bea350486786691d5e144c7ab8fd58622367c54a4eaf951a3d5c55843ff87fe4ac26cfc5e51d5e367a7abc5e5224d35063618d4106d629326a0c6c30bea433c54d928912c2075c3dc8e5c92a70db434f46ab86224a9a2fac5f502e61b1c33486ab06d6254c524836b206a28fc54e8a3c92a73d5c355c5f502e61b1c3348fd5206a1aac5528ab312ba35048a246aba06a255454e89531546075c2f286ab102e1efc22b90728d57216c355910914a92a7633191450f5a205c42d91350d4a0e0c2f2905114b9255681a8955153a2ac40eb86630bca227e44f853ca38f41e482850e78a261464639503b830201f4188857c86bf0d7c1934fd58bea05cc361866915522adc4b091450a1e35060eb933e8beb35042fa836b2045350636186690bea35047ea50358a26439a6a0c36b0d8e4b9c6a090510706291c9d387c3209a4ad42f286aa9a830dac97386c7148e152451f8a35149228f4332885b0bca11dc40887d30fe235049414fd58bea3d5e1b5930a9e23137424d4eed8622290a4d0c5130a3226822fad31525620c4418b85f5070e28d22fac6690d864ac418892e7262a47d418f8317027e14bc3638a471faa40d4776900f1e22471c02a92fd035e0bc403a80bb05921c8c81d81e708d617d47ab902d01b602ca7eac6c30cd24ac41888a47262a0c7c18b813f23ea0c7436380c109c20f3411c8fd5206b291c29780c5017211ac30a8a4908ae) (ReplayFast.packedGroup 6 0x442620b8508a1bb05fc28250c98c9a4f8c8da50c599a60604087819d02b24ac285cd027064d42d633e8ee50ca942b61d99026a0f30d54839c1090ca940ce05d80b90739407e80f94032065415e33f8d6ca0a315d43288324a077177430182aca06b15d4328832aa04f0c4c18a8034a0470f246cf4ee586323b927eac04d22ad3d5e19e86549e8702ec30c4eed9582144c55a462d8c5a1762772c31b00693abe30c863c9d2f3f847f783f51af133b602b8cec9c5f075c6d54aa5954a46626ebc4650c7936ae228854298eb146463a4d9fa7220cac18980349823305c2f88c109ad3066408281669a9f05fc0ee819c84130bac15a86290411350604e84349a6b04c41a74d059aee0f8c7084ce98ca60d42671c4e924f2137a66ac38716ed26ae7e98fb9074e3cea4d0c9a11356147c4d149af935e32be28789a899530e1c5c14c9382fe142263dc13924ed311e2288c4698cb19cc6324c73a1720682355c6590d5531b624d81630345319618d835098ab077c7174ba9837e0e72552c1c1033918b62a88cf30aa208a4160862d15491d2e0f9874a95a7144c9834ad18122068a558c48d0a092a962ba82c10b6641aa410c551054a1764552818510420df417886bf039a476a552cab115492af62288b1495670e1c3c24ab1854a027411482c4955702441614aa78d761952552c2a5152315449e585dc951f1794853484d909a4a7a540c3870735298633d85a4899713448f484ca94af06142844913954a414a47bc5bf0515237e05d80b9073d224e127835490f70a3c023828890cb11c42378c7290b3047c766484da5764a0a40fc67d0b491ea62f28ce90746446a3d1c5e319c51da63e28daa8d57198c3328ba889e7198c28f8477260a1a9219bc39102fa0dea081c47108ee3152060c1030f52040c0608eed02060304521832706b61da419586ab10f6430485a817d064e13cc54083370f46040c0608893223e195c34487f9155a413452d902715991aae08180c114861aac3b4c3370f46040c060881f14862ab454887691599207e0608103103e290a355c4f30f46040c060832b212a05cc432436b870e1aaa19bc3370182040c7764337820603045218a8110f6213419b87a302060dac0608327065642540b9885911ee310c46f8aaa91ef0c9c19588f7155521965568c43153d21668608011154d213619b847f1566040c81147a38f46040e081884d062e0c44757484d82060c446a047f18cf615f22bcc5590af113ce3ed88650a4e13ca3d0c55b21b913ce23f818510ca4af433f88828207040c2798abc8f2f06141bd47258a3e0c32279c4f3020629042a4832b0a2b083443744f382060dac5a9810306d613cc95189b289e714541959095030a0dac0818c9109e632d4657872518f611dc734832709520d6c5dc44a98cc6047c42d913709511c96195820d0a92244c23e804f0ad61f0c82687b5226632a433d903a89e7040c1b5851506560c9c4898a8110f62aaa1ffc471061b1fec3fc87a7209a375c27941eba18225d2081c797148e0ffc5478797020607ac860894b03ae0c344268a4d0cb2144c68b430da182252c0eb8a35208e200c3df853d0a86144c526845710b107ae1ff8a8f0f2e295c32c851314761d4c1c1837b02e631b2081c3ff151e1e5c5588d35065e152427592e7149a196451e8a6108ee1aac89a81731022204c80b87f10f4207ac08184a9061a1c9497e4ab187fe2a3c3cb8d9e94c30e0c1bd8173188521be1d78566909b430442643ff87fe21bc3cb8a3f030a1214989837b202e14242948389004a00cc772841687ff2b443cb8a3f0f2e06141bd838307fe28f2437cad30d421e5c4378a3f11070614530931290df1e5c5588ad30d421e5c51f836b030a4a6c437850711061b22569ca570f2e2b4451f87db030a0a9c5304ad194ae1e5c558c865147d2a3e3cb8d4090cb06144324a618a524a6a432c37b08fe1f6c66a86bd25791e5e432851514ae29843cb486590ca0cac84a8173041a2a3c32c8ab10a262b42449c21b04560d6c4494ad18d121fec3e287a70ad6190c2794ab1a546219454786590d420cac84a818502fa08341938a8106d61a243fd87c5043608ac1ad88930902126c88f931109ce19ec6494a8f864e0cac4328a8110f60dac6a7801115562b4a432c8650d420dac195909502fa05cc106832715022a3c289821b04560d6c44983c5150e2b4498884030f861d7427a4aab86ce2a9a426d16923b211f493984b9109921961958327150221ec1b5836715ae2194553c22b04362a34822849b223e19dc2734a8f86d60cac84a818515692a3610d822b0069298640f87691d2e2ac2529c51d0a36363a3cbc81f0a2a295c3cb8a8d0a26294c682885a94af145419b8a4d14c22b4c6a78a5694c32b4c7518a6095070e7c52fc2f105da169a4b0d29d253514561b585151495217633f8f428a2b0dac5608d69062221ec1b583370a2a4e9456b895f03ae217455a85130a7a1ee43d389611a29296624392d094af0d6c841485da74a0c4443d8185216914561888d69066e0dac6328ad7156a297c1c385150f0b144c68a913921990cde19b87850f53030455c47858f520cdc0608a911486030452b831114b6411c3fd87a718ca2ab43c28a9f0cee0c9c195909502e64c642868a830a1a217452c4a83a48649043604a5986ce0c44540887b2262))) (q (ReplayFast.packedGroup 6 0x46521e0c3c109f61072a32c2a106fd518e30485a2a35b00748d64209841200d2919d2330ad951862088828a3b3071c8ec545f8cea18242d24cfd9dca33f2a2ec48522d1516e1fb877304790096019802b004a0074474545988fa515e33f813109a1232e28988caa64b197428790a2a1df03dc0d490ee808b011499250b7a13611bc85b536988ee4da2778cef106fd49062ab9240841f1cfc39a820ea3df0d6c8f754558bce198485354538bfe485aa28c07f05d6422a674c64b19d13bfe03b80751dfd513e0d580db0e05513617582b4a38316e492444ab8c8a12aa891c6152382185a39dd1230c4d1bd639d86f4a89700b41eb544981fa048aa23d34505593a560e2837524093a2674a83f51d1151162758190a8870ee41eb54418c2a1692a1fd345215550f60848142a863006ca18543b838e063aa1cc1cb028150de027803507925022a1ac07700ea376aa19c571281150c601883d6a85f00cc0188321223d50b60a38dc0a85728840eb8940a84f25bc4b5851912f5480e0739202a84b153c2d88574a8474664a10c1bd03393bb60828eeca83f039c0f3541d828204fc05c801b00dd506e1dd83f2801b0034a0cc013101550560eb893c945328a40eb89489a13153c6845413889217f2a07d0e3050d50362088508a81707240a0416f826205baa04c04f047141461b4822d20a150163288574a76b193c9da85088f8f1f1c35454038ca61934267540188a64e1e30f93870ac90d7e187835ea7ff095c9fec67d27f7155c2d253f98f9e20529fbc5511a114fce2098502a7df340c9b9d117255d36be2a487c90fa24dcc2b345c79b5e171a9f4c04f1b254f9e29392128f131f343c4909aa7cb017492e810500694f8e2bd8fe2a7bf0aa414e80c0a7bb164c83253d381d6016c0e680c6a79f01fc17380c6a79303e40d38178a35706dc8d553c78ba6336a9e2c5510bb14efe30085d88ee71e543b953bd9f120ccc7e953af8aae492a36cc6630db244d2745c1851d1548d6326864b030a48d493053a986c20d3a120c2410b014e767ec857b1f9d4e6e1fe85d6a72f139c24d44958ba6105a080c10101ee12529c9d13b21b50ffe28983fea71f083495753798292051c69e53778ca219241aa53759a9215ec6b846d586121b529b9d283041a0a4c160536da4960a947e353618c620b1a48ac03f12294d560a3935485fb16d417e46cd839a1b32480c0cf1201231606688c48dbf032c36f535b80ae4ff29abc07926d91d5e02a8756a23315ec99b911904914d560d48baca6a71d0c3748069000a09129a6c07528494d1e18a8326a68739cc6bb81491d994d06026819aa67f02ec30a5339818a185299ac5d9105e16b2010c5b90042009e11690348043009c010809d045238e2998c13720fa1342997c13706a94cb61a9826106b14cae03e8081017a461c9be51db82560d5217ec2fd0c0e18f21a6c64b0c9a043a010c021146d0826772905681870bf4301863c8043009c2dc83cf078e00847338011078e0f3c93191b5006a06041bf81a1033a024c9d0402180fa01fc05e80bf23b60082013c5b91cce009c11483011cb63a742ba82c700fe194432485530aa2013404891f30186008c1a682091bad4ca633e825721d14c9606f80a2a62b15d42a983d4a61701bc8b0d0e322c1334e0088cd2a60f150c52053058aaa0874127831904154bd61338358a5d719443248352a57b093c10552ad8e3e1b922cec59d0ca943160f381a2970f07341ce4027804e28da55ac5030a12071c0634a878cfa16a2013c5b9018215442ba822f043a009c1e493510c6f00441a6d1b52189009e2dc80c10aa215d411783d50766009c0518fd501be0d3427486d0869b03042a885b9252215d41178027014602e493a85dd2652295c29980df01c20f541d9863706c20c5c671828f02de0d348f94637818215442dc92910aea08bc93a8a57018249ac2f092ad149a030493585e107aa2a1c86881d10ff61fe43ca904d1c662ad42898451170d009e06085510b724a442ee926b05d615d411783d50766009c01686370c5e4af40d184e9232205f40f380e70da14af662a819f02fa031c03680f2a56b03ac14752ad949a292c868839b0ff61fe44018795209a1efc7198ab5074a150a811c3d120454aae23f848321c1431682290c500694a9e2aa82210ae94a7e05d8d2ca4f306ec8704e6983060682648c31b21c131d67348c751921498e01a818124b9497e1f18d6e8f0f19fc3c3520d963e08f459e4237846e42e2675ce371a5e483467552418bfe17626b6c67b1ad948c64178a60a45f06fc916d03303cd2b0603e807f06fd2a1e1e38ac107aa2a1c20983b714ad48ae7a1863ca3cb077c0d151df8a660f7c8ecc1cd06f5471e1c38a4ea3733b948dc51c3a30a14d42834a618b4e29848ca4ab183062ac28dcc485275146366719392a3070b7c17285d88c6f154431b8631252249aa8b9c0b908c93bb60e1813c9d4f070c082813a9c9b1d7492d4e3d8cb2497a67acb931c9a33d40a58e3c975b03dc0914b939726343c0a68ea69727051c0a48d38956b2e4c11e8bac95330ba415a4a87950e2ad454c8eed260d45a61e08414a2af0d541a881c9027918b62a8862ca27302e429b513786a2057c1ac461985e21862898c17b033a06f40874eaf894250922d5c5ab1a5d030e01a846501863aba88dc48d0306) (q (ReplayFast.packedGroup 6 0x1274aa0d07b1b89415e6dd82cd1b7e163401482c92a1a332416c8dc3004645ac6e482d31b7a0b6c6e88031005e0ad42e88397116e0c6c82b860907e654fe1fa8dc4a2d716348b553338b9e4cca9e1c2db094215ec9e147df887a111c2218dc91b8a371c04087deaa7b0e9c6e154f1a9e24b12a98c2e5018d357e0ac91288dd343ac37d458da3d61ba46e4953b2a623714a768dbb1b96373c8329223237a15dc2c6849d097a37346e88db319da357c16d824b269a370c0e28db4aa77035c8f555339b9e0a14a1655318dd23724a6dc3f523d51ba63748dcea2070ccc31c4ced888a54ec6e246e98dd2536c66446e9a206370c0df81c9038a36dc6d992e919da371437490890fba127491146e99b9e440c6e181cd1b9a54c40e281bf1b6e034c6768dc52a7636d403a94ed1b76015c0d286e922a636e4a9980b2aa7711242208dd12a7a371aa99d4ed1b760b34a994ceda206370c0e28db500ea06fc6db80d3039a37340e48db325d254c46e794ed1b76069422284a1022e33b48448dbf0dd2454ca9d553d877611e2a9cc3a71b6d440e8818db3037a36dc6e78dc1050254de1d38dbea207373c05c91031abe462c6e85103a9da36ec19982d91b9e54e48818db701a61b5c39e9536aa7709dc6dc55398e2e43aca768dbb0666373c0d288d30c720354a9bcdb92a6709dc6df5531837e07246db814b1b6553ee9a282b4a8f7155c2e985a4a3f303548f5d5051991440e0de81bb1b66440c6da5087a9f6370a6afcdcb2a6e373c0298d5f1b6e06f40dd81c1037e36cc6da8dcd1b8653b46e08dbb2a660a04a9891f89abf373c6e08d5f04de36ea6afc1452a6e373c0a58db31b821a748f58dc501a6069402981c91b860b740e18db500ea1bf43a0876b210e357ca3d83e8a10f15dc2bd90871b8947e616e86a300ea069438187f30ec2127425085fb23f23712a9bcdcb2a6b111c22484431b8a3734a338dc6aa6702e430d82811b7e18742358dc8aa47548c664553181aa36faa76d4ed1b9d54be1689524aa5b099c6e0552ba22254a601e9510aa4f03b48bd55259b9e09ac6df552384da3702a6cc2811b814cf66e8861d087a03742bb82c9093a53646d98055036a092c6dd82e71b7a4cf43d885fb0d465472125c1b500aa0ccc8df86fd22561d04007824aa37f002400591bea11b187406e82c905da0ba46dd8dbd211a20aaa6cc3eb29b1548616482e105c636ec6e181f306664f0e12587152785547e6e8844708923714a8ecdcd2a3712d46e5458f8b1e373a839c10720e554661fa8dc8aa2f05140a59515827636ca14ac2cb0529544e0e686bf0ba646caa88cdc104c236e2a79d4f31b71543e0078244aa1b016c07480c6aa1706ac16786f8a2d70b341698dbf22d636f2a84d3012a0f10e421b843d1b8a371c6e894f128354b4e88f92d2aa0b536c6e75503a9fe4c029e9c44527a63732a80c00f048553fe1fa8cc92326372aa7ec3431b8153ee19f8dc0a9f346546e254df80ae1c0c40587810026102a416c07710591af66de92c31b69017602781a5035a06ac0d481a71b9a370c6d98db50972017403e81050a6a14c496386bd09fa0d1483f94de87630924404910100020ec2a7bc42d10694f4e21f84391b8e372404093d2a9eb0b3402b8750a9e709e46e054f18b1a373aa77c2611b8153b61378dc0a9d70724a74d4e50282539e25c8dcaa9cb53846e054e385e21afca638618a41f10e42238dc91ba2475435f93b708c2483aa70c15f1b95537e88f8034a9bb00546e254db850a3702a6cd07b25fb12f46e552d581ba4b528a7d3c3229e4bf22c2c58b0b09535e23e9470a9ab0c04a4551c7870e2df25bfc38716fd12ee25d84b10ca929de8e38a76a9a707a41484ca9995230725e0d047178153462648654a99f04e433f84cea99b167c1f844f188ee13c2a5ac077296940a681482c4a997071408753fb8bfe4feaa64c37f038a0de2a63c6510ba211eaa62c20d02ed2dee1c38b7a8e3b14cc99580c682eb042c0c740fd81fa1bb438e8174a9874a441e954c1803a00cc1ec54bf88fa335a905c171241605a2a5ec257051d4936187924ca9770064015823920524dbaa5cc4550a8543561ad90d4a6bb01ec03f935ca96f08b474e5029803200ac180823889e3100c81484f0a95b02fc05e807f00fa5294a5654b585aa1d5a2efc08100fe177aa59c64d0ca2168a45ed28b117952c68e885daa95f052473554ad873e0df2967c673259d52ae05f80bd0d862b041ce537b887e4deaa54c0bd073d1d3e326874ea94f02d400c806e870301fc03e838d0701529618b8ac0a947020403f85dca94319f412b85a90ca20d42945c07f00fa4a2aa31c6750aae518aa4fc03300620c82a4ed0e3058d526e018848b28771424a1d85029cab025472a82c4a9330ae4171837f038a031a1edc43507fa0f6aa4bd495054223a2a4ac035031a4972a49c031054a0c7c8e2837f031a1052a48c07f01024712a47c2a502ee523616280e30141522e11282c0a91326cc22a8994a90f039c02343e1a5120f82a42c457166d520e07b81b70245520627f9076824b03dc092547f83da091aa3ec431244151ee0098244a8f310cc9105477836a2eb2a3ac0ed058d26be07181a2934326844d789b4a8e719f41ac5471a0fa1352a37c5570bb151b62ab86090bb151ae04882c6a8d30bcc6d75467896a) (ReplayFast.packedGroup 6 0x47348fc84c4898f47e42bd84c5903653ca02bc0b300ae04146da8075014e1bf43b5870121d616342628dc50af600544048013000a0cbc1f487e9093a05140a044c58212041c01884378ffe373a205c031086e111c2058dc4886f47e405981051b6a01d405380310b1a102c6e2857b10120cbca7440b380ca02ec0828db50212041c01881b31b9a541466480b31b8a0fd46e4834b88d618d46e740b3898a373c056d08507e501960828db5006201946e280ad0366102c6e640ad8052008c2c680c7016636dc980834b1ba2549c6df861d087a03240568dbb020a36d403a94f481670d2c6e888db0165102e262907a816704146da81a700ca371401891cd015a36ec02b81051b6a01d405380290046163406380c901661c8c0328dc50816371c084810701ea00c44168dbd02f213ac20e85d50caa13246e7859107e501962058dc70696374401480230b1a031c06480651b8602b46dd8057020a36d403a8109014e03d4018857b088e540c6db81a701661c043a5876f10161c8c3d88dcd2836004c2e083e90bfa147c0bc440b8696374401480230b1a031c06480651b8602b46dd8057020a36d403a80a701ea110c2058dc50af6540c6db81a701661d2c39188ed1b99102e018907b08161a841a58dd1088600a4011858d018e03240568dbb00ae04146da8075020e029c24e90931b9a06cc27780b30eb21492205c34b1ba2110c01480230b1a031c06480ad1b76015c0828db500ea041c05380f5081637142639093086e3732263c34b1ba2110c1fe80290046163406380c9015a36ec0828db50212029c07a84c723663732205c34b1ba202b46dd857b23f50d2e2c680651b8602b46dd81050212041c053840b259a17041a586550ba2531c6de832f03e6439439f912505310d2e205858d00ca370c1a5839ea59b102c0328dc30212041c30c85851b9d47ee01480230b1a031c06480651b8602b46dd81051b6a029c07a843f098e37343a581a723c3540c6db474b80ea202419794ea898f015c03a8437836610da205c0290046163406380c900ca370c0568dbb00ae04146da80750212041c05380f500621aec35f86551b9a06cc2058dc7088210de059872311d9102e2e7941a80cb10dc391806522d604146da81b1070602b46dd80750212041c053802f0b1a102c2bb91fb1b8a1d2c6de85a1098e17042e98dcd1b8e111427794de8e9706c405380f5006207cc416882b02f210fc39f84eb1b8e449420e85c10531131e2d085d10ba6195428484c6881700a4011858d018e10dc391806522d604146da81b1015a36ec084810701ea00c4999840b1b8e50648f0841c881700c403294d1259a37148b581051b6a01d405381b1015a36ec02b8107021200a4011858d018e4ccc3818781070603d401783ad081616844938dbc8817015c2c685c1081613ac26386550ba21d2a263c6b9098e14daa68c06522d604146da80ad1b7600c408381090052008c2c680c7266610dc39180f51b9a16746da94192837141420e541980ae17042e9874b8e9636f2999d4191b9a11142208dc51b8e0fcc99994d0a83316349668dc508723724a0c843f1b8d5066a0c8461082e4edc3008655098e14d2966c4c507e510de032916b020a36d40d880ad1b76015c03a8109020e029c01880b3259a3734a968439086e37146e384c523f6506aa96c029004616340638dc9260245dca89d5371b6d506630986170b9e504e35c8654a59b11146e291fb20f945ae01180290b1a421a032c0230052163403290878192031a032cdd1020a36d40d880ad1b76015c03a80a7210e45ac37e876b00ca127497e8dc50af6415ea0c83e880cb04146da8075014e06c40568dbb00ae45ac38087b1006201946e690570af60fcc6e250578d46029ca0985c120ad01968b5803107e637146e0806529c250e2032c0ad1b7615ec0828db500ea029c0d88064a2d7041c0828449088e110c6e68dc51b8e424ca0d50879ba202b46dd8057020a00c42bb90870cf619d482b916b088e55028b5c5c10aee37446da81b100ea029c38080b30f621c8c2fe86a31b9a06c407a858d23c214da82bc1051b6a06c41c180ad1b76041c053802f20ad421e2bb8dd1020a36d40d88383015a36ec0848107014e00bc32a855720af16846de882d11b7041c08280310892111c6e68dc5212641ea2d0c37b056902b6a7e8109020e00bc12e80ad1b8a163e2cc85a10ca902b6a9180290046163406380c90212041c017825d015a37442238059020a36d403a80a70b1e236ca9487e891b700a4011858d018e069c6db83f52601163e2c68145028219ec32a85891b9d029e16488db1ba200bc05390570b1e097282bc0a72a5a36fc167908691b754bc053459d91da371a056c5970b39029e05382c901ea00c400d8023005200bc2c68dbb05b60b6416682d31ba2370c6df8dbd22d6372446d80c72a1a36dc6649057236a0dd46da80ad055e0adc8b28db9259a184c6e69513021212346d9841d0296371c8a992ad11d9544e8fd953e815b36ec1698dbd05b2370c82b8375006200a4011801b236a0b6c6e8802f0b1a17440568dcd0a4212246bf84c7021d148635f9513091a14da056cdbb05a636f416d8dd10ba6371c2e082d91b86415c1ba8db5059a36fc014802311b636dc8b58dc9016202b407a80310a7213bc47687270f021ecc2058521075a)))) (q (q (ReplayFast.packedGroup 6 0x36dc06381a901d633240a58299093a14c427584ff1b8e01e41d6914922221dec01e84051b72107c6658dce853302cc6e680131b6a015c6d980a701ea441c03c8dc709fe4182059c0b303c353b46dd40b3853236fc0918dc503c237442bd83ed22d602ca1f6c1231b8a015c6d980f505be0b8c6de8dc3066610dc8d541e1853236fc02b8db3036e048c6e284a1002636d405380f50b1a0b948b581f3220e44ac1f68145065e0ccc6db8dc301da0e5c0c081e083e7004c6da8031005e01dc03c8dbd03e6371a1f6c2991b7e0b948b580571b6606dc0918dc50942029c07a9107029650b413f8cc88743174ca26434d8af6003214cd1f90167015c6d981b70246371425080131b6a029c018802f001a15ec6e88dcf016601dc03c8dbd1b8e0bac0f9c5d3056a063420e40b380ae36cc05381b71b82048c6e284a1002636d408580f5220e44ac0a28dcb065e1a74251400d8ede00341f440138246371402b8db300aa029c03a81af29da36ec1f78dbf053247e42bb80131b9a128422287030ee2415a009c1f31b8600a41f78dbf0166008c2c680c70532004c6e894ed1b76015c0b9834d024637146d9803100361afc1d0843f08724f4c6e38dc9260233249078db70b521f5c315832f278e0fb21d0c0131ba207cc6e186bf00520fbc6df80b3004616348fc80c700ae36cc0d7807502e6015405380f50062006c8a4871f08f60cbc1d091b502f2043c2758489227111ee03a94ed1b76015c6d981af07de36fc8fc82990aee029c40441f387de07cc6df43ef80263744a768dbb00ae36cc0d780750246371405380f5004600a42c682e522d6031ca8680ed01e233246db8dc9029610e475787571b9a0cbc19988571b850a666df80571b6653b46dd82990666370c19780b302e600c400d8023005216341f783ed00261ad46e843ef8246371402b8db30b1a05cc1a680131ba236fc0598299065e53b46dd83331b8611ec6e684a10052008c06391f9035e029c03a805507de1c0c3d991490e3e03d401884c70d42149427584ef1b8e174c20e44c79e86174c2ce447b8052008c0638031003600bc35f93d129c60e848da8d7f0a420dfa1f7c0571b6653b46dd82990666370c1978dbf0166004c6e8817302463714018801b004600a42c68445087e031c6e68dc70d7e4f442e983ed874246d423d42999b7e02cca768dbb0246371402b8db3004600a42c681f31b860a6421c93d3018e4c0466487d71b6d0a666df81f31b8647e40098dd100ae36cc0d780750246371405380f50b1a44ac24e84a1094a37320f9c0b323f253b46dd83ed0246371402b8db3004600a42c68439018e3724075930119921b5c6db40b3a3f2004c6e894ed1b76015c6d981af0246371405380f50062163417882eb1b8636f4059829902f2111421f84eb1b9a371c20e860d0a65004ea768dbb00ae36cc0d781231b8a029c2bd8447002607cc6df91f907de0ccc2648dc283e7004c0918dc529da36ec2bd80571b6606bc07a858d05be0b8c6de8dc303e6548419993c3093a1fbc6e6873f0e3e217c0bc4013804600a42c690870246371422394ed1b7615ec02b8db3035e01d402a80a70e021c0c875877107de16446df84c7002a3324009800507d2047c3f4459180ae36cca768dbb1b82048c6e28447035e029c03a80550e0243ac2bd827327aa36e21f7c1231b8a111c02b8db3035e029c03a94ed1b7615ec40443ed80ae36cc03a81af01ea029c02a90fa8533015c6d98075035e03d4053805522921c7c8ee412387de1c8402b8db30062048c0d782988247029c09183ef0aee015c6d983ed0666370c2648dcf07de16442c383ed065e00c400d8023005200bc2c6907b1afe0e5a264c2e305d236fc6de91f91059048e8f583ef07da0cbc02b8db30062006c0118029005e16340918dcb029654d46db8dd11142166c2ca8dbb0666370c17880c7072e35fca844123815202bc1f7857700ae36cc05380f5006241ec24e874b0245102e02b8db3004600a42c691d701e2370c8b183331b750fb68f5840b1b7e13246e4803120f6122424e907d00ae36cc07a858d07da12d46e681b7025242243ac8145029644a46db4759a3f215dc02b8db3014e4d4c6dd858f0b3e042c6e88db508924d321f6c03120f612241f680572a36133a3a5d08926a61c866dd87158b26373a205c4c91b9200c483d80230052163420580f12a62547a264c03120f65474a9d803120fa15dc83d8489093a015c6d980a701ea06dc21d912b00ea46fc6da8dbb0216163a262d3dd1b9d102e02b8db301ea00c420582e105c60b7c6dd8dc31b7a41ec83e849d0aee4eec21bc7150df5102e02b8db3014e03d4018802300521634063950d019203b46648db7029606a43ab8075053336d4085810d086d02ce390874103e60196199824280af3704a70806500ae374405d82e51b7e0bc46e1858d074e079c6db405780ca015c6df82df05c236f46dd80b30e7e0a642bb882a853302cc39f806500ae36fc1708dbb05be36f40f983ef29b902ce0828db500ca015c6df82df1b7a0b846dd81f30166029c07a8031224a1c7c14c81790b821714275841d1b8d015e2058dc500ae36ec032803104aa41f2205c0571b7654146648053020a36d403282ed1b860b9c6de91f901ea111c4934057a3f202cc0828db500ea00c42058dcd0892015c66484c71b8a) (q (ReplayFast.packedGroup 6 0x7e496940a7801a36cc6e181b500ba0324a828cc911a600346d9805d2a0a33240a58db72602029c911953e814f5414664805d001a36cc0a58db71b9608ec6e180c90026163424e867f0fe6092c1ac8db50aee0c5c87080a7096a4e8a053d50519920174a9f9300801b017400680f11b92029ca828cc91b9612f4a9f400d814e04746df81ab1b76029c24e800d29ce3732006c2cd00ba111400681ad23c1003602e80c92a0a332408d800c8357004c2c694e529fa04ea08dc34d2a31029e009858d02350176053805d0253488c6e240a7814e01746e281291b6606dca8e412980ba047697e8dc4814f01746e283b3023a36f403f834b1b9201746e28061014e163483e92e1018e41ec6e182eb2679047608e805d1b8a029ca768dbb059a47e4416857720c904766e5805d1b8a01842c695351ba204746e6843b088237246e3910b252e181c235411daa6a374402e94f11b890176009858d00ba02bc14c81f3093a046ea72813c80bb004c2c68dcb07620174197811b1b66050c09d84b902b204a46e6411b8762372c2c681a91b6e208c6e040b3865e004c2c681450236545202ec3b129b6372405394ed1b760b341a680b31ba209243a3876100ba047488c8dc729ee054c2e091e6823b0514009858d093a04740d5405da9da36eca6d8dc9069a541466480a7059a092488086e30e8e1d843b883b123f202cc6e88dcb0026163439e80691b72001c02e83e91b6e12741f68db3036e37348c488d50c361a842fd43ed82b204f21d8d4ed1b76536c6e4834d014e0b34a828cc923f2004c2c6829903e612740a1813d065e05141d8434d8af60fb20f9c34d087e07cc6e3434da9b6372405394ed1b760b348fc834d07d907cea6d81f31b910a66a6d8dc905320fb60598dd08533029ca768dbb1b66536c6e482cd23f21634223834d093a12846e6941708d507ce2168464835704f46d940a7814e36fa0a9c42d08cd04a60d68db682474b146e540b39b9e029c6df8dc1024609bc6dd827b1b9603ac6648db9017602cc6db862b025202a46e2869d059a47e4009858d035615dc1f386130b7e15440f98db302961fdc8a9800902a507ce0af813d027612cc25f8f56835707b416691f90026163412291010dc6454c0a2814b2a2e36cc1a0813d1b8612740d5800c8253004c6768dcd004645346d94123a316373a059c0ef231502c6008945081530ecc23c40a7a9b2373a011cdb71992052c05480af0162008c02f8dbb014e370c42b832f21e9029e05480af00be015e4698dba8047015c2c68023014b0b948bb4057805a02046e38dcf087e11e46e240239b6e36fca9e8db71992163435f853500460f7c6e3843f2a363712011c58d25d236d435f80af0a6a1c1424e84eb23461f72009c031024637140098db5021604340118447088a10fc6e88dcd1b8e13fc20e85cf0caa1ae41ef4023802636d402b8db3014e03d401180290b1a02cc6e683ed014a04a46e881f3018e0a646e4930122fe03ac6db8dbf1992052c3bf4299814a04a46e881f322d60fb40918dc500ae36cc05380f5053236dc0d483f5220e54cc6644299824653fc6e241298246371414c8dbb0af602cc6e680a522d60fb402b8db3014e008c014800d035236dca82921b2a323322052c3ed053236ec0918dc500ae36cc05383ef014a10dc6e8857b0496370c17182e91b7e36f4846882b1b921d1c3b8933720c2371a052c3ed053236ec0598dcd0246371402b8db301ea0294a9d91f91b9236fc20582e505be04a46e88dbd0e2e15ec374443787da0a646dd80571b66029c07a82f105d6370c6de81b5066645c21f7c3ed053236ec0598dcd002636d402b8db3014e03d427f8dc700f20fbc21b8dd105e2370c0da915c886f0fbc0098db50166373427f8dc709d60fb414c8dbb0246371402b8db3014e15ec125933b1b8617141748dbc87df0fb40598dcd00ae36cc07a80a52a7647e46e48dbf08160b9416f81291ba236f4388877b07dd0fb614c8dbb016637340918dc50b1a12741f6953b23f245ac6e48dbf08160b9416f85311ba236f42bd86fb12320fba1f6c1231b8a015c6d9849d016637340098db5004600a41f681a91b6e541466484372436546221bc0bb20ee060c66643ed886e0cbc1f68dc3024637141f382991b76004c6da80a7105a4b0c6de443787da370c24e80b31b9a163421b84a51ba10fb60918dc500ae36cc24e82991b760ccc1f684371ba207cc1f380a7053220246dd443787da0a646dd81231b8a029c2bd88090246371414c8dbb0af617840598dcd002636d401880230052163403b807910c236f46e384ff083a031c89c85d51c0d0fb614c8dbb016637340098db502463714018858d07da01dc03c8dbd1b8e0bac27f841d1ba214dc2ea857b1c0e21821f6c2991b76015c6d98055014e1bf43a083ed1ba20bac8728dbc87db048c6e280a70af6092214cc29905c236fc1768dc307da54e21f7c0131b6a048c6e284eb09fe1fd46e343ed85320b9c6de8077014e0b846df91f900ae36cc02a82ed1b8606d4381878105de37440598dcd002636d40918dc507da1274a4090771b8e13ac3fa43ed85320b846df91f900ae36cc1768dc3036a0b9c6de80770176029c07a858d220e05140f34299aa46048c6e283f5016637348b580131b6a048c6e280571b6601540538031004600a42c68dc92436) (ReplayFast.packedGroup 6 0x136c646c5bb12a513065b48b6d09822d846cd88170f7e25d4445ca9d169d1306338888b0b62153c6d883eb0982509432a804f21922bfa638c259041530b65b48c2d16c22cd45a784570ebe2dac63884d70a762c9494487b898e316dc5a78b6d259e37b49fa4c2d96da366c54dc547275a2042450c8a1213525f6589859b16d1249e5a18aff262627ba311c6a7214a188a48cd19d0de123b62f386610fb9236e0e2819291a7004c52348a19c32159244fc5470afd20b63b0904306f120ae4158cbd0be2330a415c5e50bce32ea411ccc1198e178c662420f83da0104107481b9d5a10440c9480b8a9a17c42c04357835a0d5a3ffc4110bba176c32786b30a051fde06387f58a5243723f9c609242d1fbe2dc8cf28ed317943b493a68fd317742eb87df85d6185a3eeca9b0c3d1f5e2a78cd68f6703b40f34781a93e0ef23b8c5e71a064fe42c0476f8556082a3b5cf211d6a052c6a4476185da09723acc2ed038a0e7a3a8cd110f851d2e1068f248e8f149c3a2c48524d1054602a805302a11d0e01185a48e7b463c2ee472789723bb2392c1a903b5146e25c9438889b113428d8f9c80c301848564723877a41ea390c0bb1dd51c7e017803321ae3c6c1ec4715a22e4e9a383c0e727411c0e02581a08dff01e49bd46fb816a02f40f246f3854a524c4108e808c331bfc30c83788dd308cc6cf46d7877a0fca35fc48d0916417a35eca2903c63cea31cd0270ca918ae289889e8bf7115c2288c2c8b8b5214597459f8bba4f34162459d98ea32d22cdc4530e890ace01982ad05660bac1c2459186ce0cb22c6c2a5058914de22a861e8a630f0c20d452588fa12049944521a8a6490484893da89eb17fc9d744c98c06031a0a7c68b029e1c6c40144c78ab20fac2d144c5844a47ba118c23124fd12fe2968c7a8963020499044a59d9639c40a48d748947143c643447b98e214646464479991e439c64d44678062105221bc1c70a61102e0e390e0880b0c5c64843ef8c96194c1a943b19dda139c3398352869b155c2a885be869701cc16587508533100c95c84f4852b151c9c3424ba4d6510c2eb411b80be046a124c6c50041090e2f1861e83c30c5c05941ab88ee1c92094c5e526fd048e20985d6824351bc16085e1271502ce0599260823b027471c40b3a3b214d2057c2a50bb902ae20885dc80bb0f1401a4057816e03bc9f48434804719443248350802708a4684400f887606e437c400d85e24c8a005c97d070e263a003c43b01a2108427781790e4e1c8c3c086f3080a001c043400981b647b2001c04d1b2500060f08dc100020b346df82811b9d000602e8001001e371400193012a0e10eca8e400380025414009805d01e6002c6e38db7001e37140068db3199200246dd80030dc61c3c8809195252e12742bb950f0fb9002e0068db32a0a110c220800a800736dc0048dbb001a36cca828cc902960174000800f1b8a0324034800320ca488c2bb849d26a642243ee4009aa2200346d995051992052c0098dbf00ba03248a986e30e92008c0048dbc8047008c000800f1b8a1c54821401380460004057800d1b66017406480bb2a0a33242c680f101da1f7c6e48db71ba210ec009814b1b9a36ec42b88d31b85008e000832f004636ec02b843b1b9a003c6e2951b2a0d015e0068db300ba54146648dc9260203c46db87d71b7d008e197800f1b8a02bc0068db300ba0324a828cc929de36e400993011b6e052c8a986e30e1e049c24e916d1b9d004e0078dc5087610f46e68dd10b3e048a007c00d1b660174a828439088e11146e49301001737440118dcc8003002c6dd800f00ba02ec2c68001028a370419f826111be0e5c93f92f8800304a4000400983de0a52000c00f001636ec000805d01925414a958cc8800300346d9805d019202eca828cc90b1a01dc03a80ab000200246de8db500d20dd4371870f236e0482005d505199206ac6dc81ed00ba0324007811d0dc64404121832f00161d240098dbf052a36f4122800d1b66015c961935b035e36d2005c1ab1b7207b408e86e32202090c007805d0192541466480530166002c37c411d835636e40f69505199200f4007800d1b66017406480691b96052c6e08db7260203b41fa8dbf1b8a373c08e92230766419424e84b10aee1ffc9ec92dd237d06ae6e0827b1b9d002e03b8075001636f46da8707048504760068db3036e04746e6412980ba00346d981a91b6e4c040db8dcd29fe371408ed1bd1b95015e0068db300ba0324a828cc900ee01d40558dbd1b6a1c1c87a4013801e00346d9805d0192541466480ed1b6e06a487a832f002601dc03a86bc802700346d9805d01da36dc0d480f11b920324a828cc900a61fa4001910707ea1274094400f801a36cc02e80c92a0a33246e181b5001e36fc0768db70296015ca92800f80ba0324a828cc900a600346d98dc3036a092437e87410e26004c6dd8333101201940d58577001e0fd49dd8dc5014f12741f84013aa0a3324a9480a7001a36cc6e181b52a0a3324029805d01920924009858d0fd2545c08e8db68493017405b801300ee01e46de8dc7049236e40fd93e8849301e46e38009001a36cc6e1805d074e36dca768dbb066618e43a190892776540c24e94f8814f029c0f0411d823a01720f9c12121e6454a0d5c05d1b924c040789512823b540c2628dc48237))) (q (ReplayFast.packedGroup 6 0x37f68ba8a0c9bdb2d5428f8b2e9ba3436c91b92f09b9f16fc7fa4dcd9ffa4f8c7c64dcb837e07926e4d1950b59371e1cc91b5253501a601d80d3029a01a2415c0f108d5113e7fb8f691fda3f7c2278f88904720ac4114dc580ee01cc6fe4dc3854a4f126e0c6530902120c546832a9b7f193432885a48ee7426c3b983f69b7b0a8c2af92bc9b770a8c1054db9863645e26dbc6610a261aa20cac1951bde043401894709b6b071c0c94db38032512a6d8c8a1058d363e178839c9a570a7c2ed4d29826e043a68fd07d0eed3446305921699fb0fbc17683fa99db013c8aa4cd78432089c01a4ccf870e2b62666c10f0af1332e82693269993393c9bc8ea8998f1eec2a14cc58aa2330e2dd8cf29983121429386eb0cee48442674cbd9cd63cd40a38ec6944707b4107806482f305e45114cbb8452492264ed04304ba0bbc9e24c9ba0660792648d3a3097248449504c0da38e3032616c64d0ca653ea615c6510c9a194c9a28cef289a16925e7c10b03292eae26c907a96db197c32c8baa96d71aac3358bce96d31d4c1d28d1696c331d464e4b5988ae114c615412b825633f2405c6611015019616c8064969f198c7974b43881a526a59ac43f28511c1e07891fc80b7016c38344c78cf6131a592c1bd1abd0fb60de83ec96270d9c9c14ab58aae517a4bec1ff286525d60aa920292ab1364a2c405f80be4f3a4a1c0732869065e0e1819691a716ec82848a181ca51e2442c4851569220e18d90788f7b02044aa47bb887a363a3a0c65d1e511ce63378d1e8e030a9c44146dd863240822fec5c1199d17ae2808e2a847f08fc5d645e9a9a60a3a2bfc0e1244103fe07080fe886f13fc21b4517a1c643049494511835e512224bc7130e825404904401583da083c00a444f83da00543a0875505b6113c96a8fb888bb01341da843107ad113e1fa8d7705063fd2226c4ff08391116067910f01090fee3258738837306e4351936a83ab192432886d682f3075c4a1411d9fba1ee43dd87c50ffa38b42b2411982f22da4362811916d62d3c5b6811d089a2db40ea8b4f0a7a046471e8b6a83ab0fec59281d516b204642608b6a87f705e45b486c502322dac5a781d712ea430459a8b6d05eb14641d2875283ab27bc0bc8b69023209220bcc45d03aa11141fd81cf05ea05e2222cb4f03a60fee22283fa83ab2d3c22784450a76143428b851103a911d61d48d2a88bb2d3c22e81d9088a150a17ac2f5148e04645b589ef0c364acc4be4445823234a45b54179910a222438087b102f10fee72e8b4e82f30fec5b0811916d62d3c0bc8b25088a234c5ac4445a512449c3fd90d10bf90fee5a78475088a074c24b81d907f5125e08c8b6b21b6200436d85ea888b2d3c08c8b6b02f22c9486d88030f7e20043e7865b089e17a429d84450afe190c36e447582322dac5a787bd21b50fee44288890dfa1c2408c8b6b169e05e459290db0ff61e5424b849308ea200c3df88010eea115c1fd85430076075c08845eb85ea17ac31041eb8bc244b20bcc179166a07ac08c8b6b169e075c3f6c68b0f7b200c3df8e5c82f304645b58b4f0cba1a1440088030db61efc0bc92ff162518961d4862682f304645b5865d13de04645b5868510061efc5a781790a8638ec523417988ae2d3a08cc6c302322d843638b69169e115c5b681790cc2179c853861f0fda146459a43e18a8e228208cc1190d8e2da208cc6c315fe27bc5a78b6d0f7a2c9422b8c91168606141f093b524ca2cd498984850a1a04647d28c2c87c32d3c22b89ef148e0274312819f16b2073c1f04c91948e2d3c289915f0c4a2d623decb4f08ae2db46488b4f02f214ec3de87b70db6413431383a3226a41d426b8b3499232bfc4f78b4f0a1a144c3ed8b428c4b1b0c5b686c716d22d3c22b801316c218442f386611922189459a8519023216ec81f4c918d361a6481e46258d8e2da43618b6d0bce1fb431282f30b7608a481e90370522136c83147ed96da2d3c3f187ed209a1efc99385431bda075c6488974991f14649fa417986c605e20a7c11f029d30b63328ae8924f44ec825488b83f651322f7c6650bdb144c9fa44c1a51237620bccb6d169e05e4286844d8a32144c0eac927166905e65b68ae910b6204c40b87fd0f7e222c4ba836d208e2daa08ec50d16da196408cc11d093a14bc08c8b69185a2d3c24e8b6d20961b844018eb9164a27bc23f84c0823304745a7844d02321d7c5b5411992ea127408c8535169e115c30d80b9038211ac0bc8f550d3a3ce20bcc1d7169d04665a784570c3625d424e852f09d62db444288890a6a02e40d281c10396071c99c846b1ea23b9c785903103aa04640bc85ed0bde43f2226c44d16d2047424e852f169e1d7c5b58c8f102e3ae4592847f1e21323e5b48b6d169e4c0c89a8aff16c20e0c6f683651d79113636389ef16d62db430d8021089a2d62260caff03c237b2226cb4f110a222400b844c823b13043638b6b148e130408e8b4f16da0c046474c91870649c418b8afe991f43440e888030bc21efc929863c985b1b1c5b5411d89822cd42da811d0b7a2daa08ecb61169e2db486d875310060e0c3df8fdd16264e4c6f681d713de19fc57f8975062e0304098932d0239113686888030f7e1d4c0e882dd1f3a113429e93b9289d130659a8c2d16b213045b58b690ebe2d3a260c6710982) (q (ReplayFast.packedGroup 6 0x149279ac1c5253900460088f34903b004440e4d01802234023bbc0110eed210e00888428e9700443a5460180221802104c01104113b660088ed89b8300446e04cd78022335a095c0110255371e0088dc68fef00443fb430580220c1239ec0110e791ba600886e88d7f004435f44b1802212c238fc0110e3d15e600885788fe300443f84639802218e2264c0110991442e008910a8007004400151b980224b4a8dbc01127d10036008800c80bb004402e51b5802252628d9c011292d42d600890b4a3570044a4a51a38022495238ec0110e3939560088e549aff00446bf519d802250da474c01111d1422e008908aa173004485c518f8022498a62ac01118a9221600888849b2700446c9518b802246e211bc011046d409e0089026a04700448114d9f8022367a772c0111dc91ef600887bc951b0044546517f8022497278dc0111e3515f6008857ca2ef00449d051678022459a8bac01125c145c6008930ca2cb00448b2516d802248928b5c01123a94576008917ea0bf004482f40c78022031a01ac011006941160089044a2ab083487a5153830a427a43ac55d10e945367768352a2830c441b392a4a277429c92551398a1e249a660c6b52495324633b8c91198144d62ca84d4a2570834988512585260bcc9c6511987fa514a88bc5572669444e04e82c4a21f1b6ca348620a1fb518c84887f290af194418b88570bb1023e008940d031a49a420883750e7a176c8ea8461011e10d27e3c2a51f8e02ba745ce8b14ad43ee3298a56a1eb0d9c84150f3a1e60dd4a0650f3882202ac2ed855723753a5693494610c9e10440558e950a0d4396008874b27e600d2864d27f06220614a30870324de4642856c655214f00448c750a58c124eba849c231211142360488e3aa1130044412926105421d2a843d279034507ce06a81f2914701040f780852282228a052c0111c760a9405785db0ca25324052481f84b2207a38cc7190d0941ce839813c8f4715343d1508584660b1a83ccfdf1f1215ec7fb50578a323fca828cf0b065540fe2758414a06f089493f50318cb6178c14b5021813a0b1a807d3bd1d993e7618887969eaf22343279268999b333476b4f358ca61d2c797c2ab06fd3cb6152926f06fa194418b81cd222a492a788c47f2091345e28c8d169e17194c24d4ef18bae177417594469dd70ba46164bdf88a2115c5ef4c8d89b619c46464ed9a2b635fa0fcc55503f215d2762ccef0581340603e8d009bdb4b9c6f68b3c9c0b3b1470780dd1c093b1606780d11f6d3ae6a2e91949d5f49cc754c93107b1344606e8d109bbb01cc03c8ddc9ce301d488944fb89f645a26f5c37921c1344606d8f2c8b9f03dc2e747778cfe13443bb865304112db632e8b6c8f0f034406d8dea84131e1c1044ccda01e12847ff48479d523b641d38ec4908719543a5c48d091600d2300c64f1999173e0da94b488cf1544090cd110fd102de05b81210aae39c44f886010e95048605b89c713be0a9492593bf0c123aba05bc9c713be0a9442388430b9e02bc05b80b929920c7c09083011c7605dc66b840f1d5904864ef89c70b9e492c75c80af13e2048430b40b793be271c2e7924b1d72119c05782a5108e210c1cf80c706f20df418f80b703213ae630586031d5f39c44f845cf88ce271c4ef82a50ca2155c1bc94c91ce20e7c4f882f10e95119e4e389df054a211c42183171d060de41c48eb913be271c152831706f20e2474188430b9e02bc925930d08ce3bac30b4467938e277c15288471086459471d8095016e119a2e7c20d13be271c152831706f20e0c4fa85510aae27ac4f686610b9e176c2f093730d4d3a063e292ae8b9f155c73889f10b9e1d2e36389ed13e639c44f889c713be0a944238843278a492c4f5865129921d2c8b281769ce327b44e389df054a211c421861b1ce219442a88379299227ac74089f31d5e179c4fa838f1e4a083475cc1770b1a038c0634eaf93e6271c4ef865b052e3c9417994c49d03186c73889ed1d5e179c7404eaf93be271c152865106f20e0c2a889eb13da3abc31082f302ee08349f78e809d5f0e0c3f1904d264e3a0636189f49ce3277c4e380af249617844f682a513e2211c4218eb913d639c431087e50fce1f143fe92af041a05dc2c6918320d6038c82d80c713ba0e4486d837d13e6062c7574e7193be271c057884305e638ec0bb804b041a3c944f98e811ce2104c8da4121938e277c15293af0c1217844fa8eeb062e277471988150db604844ef89c7275e18244fa85e11dd60c5c4ee8e3310261ff4332831f0aae02044e388430d0e335c4f984131ce13bae4ef89c7275e18244fa85e10aae0a941bc8e8107060e6c4f94eb9938e277c11481770b1a038ca3e4e71938e277c740864d0ca639c44ee924b0bc202bc1528eaf06fa215c17886c313ce27741fe89f503ee38cc40887a713d2362c82089e313ca135c2674eaf93ce0ff40b986c313ea38cc40887a724b627a2740ce7124960a941bc94c9222939c605782a51f4a19cc18b8e831de2412493740b785fe38ec0468177016e02d42098cd7236a06349374467817202ec2338e849cd74f2495680689cbb157c15185d89c7b52bc6b74e3b854a0b0a656c669195938e60c68e2d891a043a365c1b506661b2c032481d80fe2072715c1c506e605d25cfcbb307ce2e7a70cc0b908d5) (ReplayFast.packedGroup 6 0x46ca3d1d22911d1199e33387a2846f08dc1964e418d16200c3df87fb0f8a04649d38cf196b626264b88c4b1695249e28a868306de249c2d984e71fe9249e678851513121a2c7208971124e2d2a678c5150231152e2a58564981322ac4f74bff927e075c50f4bdd99e227a24c4c5151312271a5bbc38716bd262628a801313de1a2c3fd87c5274e27aa28ac51513122ddc5389419274a16445368a4f041a197c6114b77a17e14524c4cb130a2919067cd86411f31145686a89890a2a0304527865f131214540608a711f364fcc53649d1845a408a28ac9891552272c4eb8b770a2a1a0c27481e3126a27444e481d70cbe3d647cd85b313a514564e58311297e15142a789d30a2a49fa5bbd28b295e47ba4c4d037044a004c34588030f7e2ddc5fd898903ae150c00994c708ae30225bbd0370d161fec3e294e516ee40dc009935124b2526434587fb10061f143df8bd997ba4e9c5fd89891c5e2f625eecbff131638bc5ee4b77a06e28240098a05098a3a8c4fb4ac789822812554cb77158e2ddc18893010182275c9f98aa913a52dde00984c5206e53745bb86850ff61e54a738be321362faaa73cb770d0a1fec3e294e5a74e538a36ac5490da9538e9448be4a9bb1a0ca6e84e723d953765bb94dc958f29c486a89cb16ee1a143fd8795158e29b4116902314ca426c5335023a6a2408a563cb771f351b5623786d5158d2aa655489c8a9c3060454653f38b664fca980c3110cfa095c1ad93010f5d2dde32e865f16ed537e7cd86410cba197c7cc8b90a9bb28147cd8a08a98f16d4a634ce5812a33927d0d4c91f4152d633d8651296a409aa6cc2c729b20b12a6dd1132042536617c82b49233107c04e8e310082246404554d3a6ba0894a68c3c5079a367aa63c301293a3b12a62c3c521711ca639491caa96b0fac2d654af861e19f41ad825706aa04dc52c8a8ca25744ac2c8549b84560cb2a4cc3c52175525e18891cb045649faa4ac52d21c142ee1e6902698830c4477792c7188112ae08f84ab217545c61c8838f22e15216628811f1335490e1289242a9034fc493d81cf012e14f42869088a42b197c5908d992146485459f547d96a225dc59b81d70a7a44e428687db168951e64b8868306de075c5988f3b24122162493cafb03ae2cc449391390a1a1f6c59f5471a4fe2feaa34c0c114d9517e33a8842a8b3046496c8b66a8a334040d0544f8be22a0295bc92b2476247a670cce102310af615e92b6a61f04fc241849aa4870a8410546338c664c3a432c865092544560e291148e631cc4921817d28974f7c0634d5596be35545ab5449a0860b02a21c4ef1cd53f1604b8fc48317062ca2185070ca64762a21c18b0a113b16762828aa85b00c400d88e922fe0a740c380c69827476494d4b7f96fe304a791c65f1e4531de32d942c88f711ec2898c769c730c7c71c50b9865a08ac85c4f618fea12145588f60a873164419594378ca60c542655435818228da0dcc449037150ce6798651250150bea6a82250602410c163828b05120d9c871542d8cba197c5d154298302463c0d0837f033a02448bb4607860208a416386c50c0d4e4e9c982c08eb30de43ac837ea8370f24828849b0906417aa0cc22d0b21505e871828a8a5311f42818509264614a40ba53f9818229ca9f9c22d12614fbe11e8b44a7d31a0c36293a0a7c71d2c0c48508a7bb49fc60453d9858e438c1b78290a7a702ec12a887aa43715c490d53cf882a47129e6c09508694f2662a81a2a1d3153c9f083b321d14f0e148833f05154e8e29393a2a77f122499853bd8e96140a9dcc31722654eb6117821d00694e8601089c6a4570734299460791424884071922a84b719f4303825b0b4949361ad924ca66319fc9984d8f838a363a9c9cead05854e1e450863ca6f735dc739814d1e753c6e1e38f1aa6e7154c68f536b88c2031a9a9c30505154d361808176a67b2bf42628a6ea66f0c04152938ca66b11f426a47f5890a1fd2980d30106a94cce05c85349e2342540608f10a64711fc32a5285a50a2042990c16302b20d52986c2a105814c0e1c4838b018d4c061878341064d4bfe24d83cd20894bf629a81c70a114be6327849aa29b0c5c8a6837aa5d312f43a745998c9e166426a50a9809e42a2966c47f25994b9e0e680c68e8719f417182e50e85476e18d91daa5c3096454352d5830638b2969c60f018d4b36027919ea58b220c8ab4487890e1fc295ec09707ad25863fc904d030a216c28692610ca625843cb50ef828e43ba849c311046249bc0c0913a9f3b06141888f9d2126073494d44cda542121426692129b834d446e052ada6a24ab2266c4e91d4e134c26683eb252d4ae613482c08db3047c36c52ad9b82126a8f6d1ed013a480a94ec5e1098d498e30580c691df00f44774dc99b92485a92ec27b24fd495623e87f0a4a7043c91bc3cd006932462938c90a44b0be417f80c6a437126432a506f817641ba907c6750c121b02904c1bd0281480e946849b0906421e84381a0a3db4a3424d848309020f5c8f6804d210d47f604e81a103024d44118927f043e01728fdc1850fb640647968834a3f350bc1eb51eda5b60f5a8f5c4110fe5479e1d9874ea3c351d40f351dd839213528e9c28d23a60a228ebc6130d81475614682890092474a8e6ceed2845471e05c9348a37f3a9ca1145258c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88e3ca87c50602088c9d3909b1741088e5ca8b971b5e17c43628b9c83a7022c07d868309ca0dbc7fa81d30b6616e41118a5515d61a2c40087cf0cce2b9a111c68309ca3fd42d98c770b72158c34588010f9e08a41118ba7274a2e8a111c68309ca3da47fa8605050609ac6bb8f89007a07b410987332202091c6ad854d0be61d020eccb91172e088c5cd41d38d161fec3e28bdd0117074c0458aa903b208b417b904710021f3c198927f14cd0cc693f8a730cce29ba17bc2f703a6022c55481d9208e1fec3ca87d3045a40d4196828105820a4c84d84930c8649fc2e48bed0bc62fc20ecc08b1552074c32f80fb0d0613942df8f9b07a607645368e5f188107663418dcf0b7e411c400822503aa24d44cc811f141107567bb90211232099c0f68fa68117074c82388010f9e197c07d868309ca0dbc7fa81d90b66022c4f889ed1442271a045c0fb0d0613941b78ff503b216cc0e9904710021f3c04581d51489022e07d868309ca0dbc7fa81d90b66158c0e982f704523da4341836f208e1fec3ca84e50662107c04e8e110082022c37a821686631a0c1b7865f21361c6459941d99c82074e17b90470ff61e5434181d303b2092484d89ce83b3074c32f884103a61d5455482f7208e1fe43ce88010f9e197c0608f9b180a0cc45f541d38eaa2aa432f80fb0d061394a1785b903a618d47cd81e317fe2efa0e9c755044a0c0481080fb0d06139416390e3155250bc2dc94d520860a4c82388030f7e1fec3e9865f1f3651c40e98d231809074e2a685c90b9a110c2f8807912820ea40eb81d303b23d8c6b3935b1efd25066d586c5187d1d5607d868309ca0dbc7fa85b90cbe1a0c2728f9b28f22d2a17bc65f01f61a0c2728a1b1552265c4a08951023e2164504827b050a0a0413782f7152e2a2c54942f7a9160a4c17b8737827e0504963940b020e00bc06285a085ef3ac47618ebb1a1e07b416688e701aa1ccc39b91010eaa09146e882f6932f03ec4cb8c1f13991c86390916c983f265c07d80c114c9265e50d8aa901f60894180942f0b72265c93f89fe932f408482388030f7e537c4cb8c1f1c5e51c250dc0fb143628ea545c54d0bc63ca45454a1b81f61a0c1b78c2309ca3fd482388010f9e197c50d85b304522c9c9d28b22943703ec50d4c2381f61a0c272836f1fea16e450dc65f0d060dbc7cd868309ca265c42c8c4c9433411c3fd87c5142f4e9c590499da4fe293a170c2e104b9266650d8a19142e178c887494198a6313c6e890311e3a2a2a49ac65f128a250449f8dd12062308c49a829305e63ada4a8c999133a374481889511e3b0a4c179948a9a4740dc0604b11845a16e481a433188de153469183e70b060cc43694a099dde0504a0e81bd1d3236a40a68f5890b32824a0e8858942b05049639420941321640a081bd26f527660608a70848315342f98240924f49fc50440fb81f628544ec892718ee1a1440087cf0d062c441b78f1d15be199c1f38aeb0b720f241f98fe29e3b31dc3428cff8ff630963e28bdda74e2b9250ac0fb1622249c57340fb96222854a1a80fa962303ec341814e946703046074a2184524e9250ac0fb124e31dc34287fb0f8a1a0c4ec814f06de28541248a330a9a2c443a085f114422e4e362897a94431a0c5104b11a74e2cc2519c9730d060dbc5998a2189ce46fc42c4a15942a1a0c4938c770d0a03ec4ec814f06de288459b8a1d0e31288640187bf10021f3c333947d16011c6638c8b36943b374489290308e331a1440087cf0bc64e9438c820d04524c5c6124a15924e1a0c63b868510021b6c07d814f06de2d8c50a8b1108a6189c23a8b4c942b0f2c503c4e71b9d276607d8683029e0462302c2c1058e410ca07414f9b824e5a07dc0fb029e271a0eaca3d0cce29220a7c68309ce078c0a78a1d045a03ec4938c770d0a2004503860513b216e467f8f5903aa40741f394151429281e116927f140d28760a780fb124e31dc420cf9b13a518163e78667139d053e4eb80fb8d0603ec1b781e309ce2f7479d40fba6020c044938c770d0a1fec3e98683044a53541499043058e438c30281e309ce053c4fc80fb0d8a210207dcf1d1e623c9c69c82cd11ce03ec6ad414fa60208941808683124e53548218605052631dc342814f144121062a688411451053e2a682c721c61a0c2739391027e1a143fd87d30b9217c4362814e929333d449c414f83c628a44a48a1d1726053a510c6c50ff241345108a33209e2862302c2c721c6186c0f184e702f23c747988f271a720b3447380d50c0928960eb8a24a6031a0c9b9836f2602249c63b89ef13e208a434288010f9e27b49d2c54d1ba2178c81882930b020bcc15f823b281d4dce3749300977f3d4479d82851a720fd41f88f488dd30f241e886e897772efc5dd8bbd0cce2e82980c9270d0616fc63b86850ff61f140f184e71eb205e49d38bfea45350d44e351ef805250b28dac54f26e51d0e1708742a1274a2c84945998c921662844d37d21112dae32e8b6a8e3f00ac38f511ba6a2506a40fc55b103d3bae018911a9bbb01d46ee4e5586e23baa02bc09300ad1bfe05a8e548dbf00e436f434b80b21bfa067c0cf069506c603d91b481fb06c407e47f7890a1fda374d3850dd11c7e00e871e83670364a854009835a0022003c1b3000d46ae91491aaa36748a49f248e9a452) (q (ReplayFast.packedGroup 6 0x82a44fcb0115f22f7c23a408b8116009c42cc6830491009e0138ea316962d6c32f87548f3b27c44f4875588ae11d623a873a804f009c045c65f0d0e1fe482689e913ca413c36289f4804f009c32f86870ff24134751808a804f1b1432f80270d0d1cde1e483d1204d1c66589800e8deb1944416460580660c0466b930c8be74eb468444cba83248a2255d419001d11be32f86850ff61f14895433188fe4422123c0210d91090e2a794be8483115c58f423789d2132a111d351079208da109c1811e6a371a0facd931a81022e3628b5f209e2d2a013c7f9209a2cbc57a8b3b10b6258496f400f801e009c0458515178607d4116927f170107d634587fb0f8a501c5de408b801e2ba4013c00f004e022c4e44027801e084c0138515044a022c4fc89fd21b6178c6e8880105261b6c9c582c08117003c0ea822303ea003c013808b0d0612ac81b8b7d09822dd2111c00f03aa084e00780270a2a089417b86c5107a49fc7cd8b7c83eb003c01389d103ea1a2c3fd87c5066107d69a889d124b2526434587fb10061f143df93a713022ec47178b8883ab03045274027801e28d400780270d161fec341836f03aa30942b182290026181427482f31fea3da4141826b1aee3e2401e81ed04261ccc880824720622baa0eac00f004e1a2c40187bf10021b6c341836f03aa08a4009860507960bcc0fa90310c4e2ecc2288b8a83eb260c5c78e2f176d075600781d399fe1a2a013c68304462b942a4868310de08340e98242801f003c0ea89d7001e07540138225124d075600789d9001e17cc32f86850ff241340458683004e145411281d508de090493f8c0f094e30620eac02703ea003c2f981d4848349fc60a41d58cbe1a143fd86830dea0904112902121060a0427481d48deb197c34288030f7e1bd456a89b91972328462b8c3a8deb266c6348c2118ae31620fac00f004e14544e881f48da742c43b145f3801e17cc4eb800f13b217ce00786830446009c28a81f48483538c60341f5a06e301c00b8c0e804f0464007c1f5001e009c116824124fe272a256c45714fd09060fa802701160904341943309d24d749c1928105021934a1b8245a10a0134030424183ea1ba4013c00f138e197c34288010f9e003c0fa86830452004c121836f13da4e944f8400f811607d4013800f0482197c34288030f7e4fe4060894d189629aa120c6830955019e229842a801f48a4341836f0cbe009c34287f9209a20043e781f5011608a4009800f0cbe019c6708e3316e1019e9d29458801f1a0c1b7822900261814179865f0d0a20143b288030f7e200436d87cf0ac609142748ff51ed20a0c1358d771f1200f40f682130e66440432f800f274a4f54310400f80a6223c4bb8b5116c6019c0eb8a9d04820eac0078542848b47d433b868306de004c114868510021f3c1228b01274a2bf2255c6c908df4d74116903513a219dc274846f050208dc19283b3286d11be4e8822d210a408404b83d5076650e2122c47d22b60f441e48636804f07d42dc80270d0607d4a1a82238b7208a40099035048507d60fa84ab03ea088c0458ea3286a1454122865f0d0a1fec3ca8a6d054e08f45564245958a513c56641f588de091428a8ea30446124434185bf03ea13a40f18bff1eb107d6122851508de1a0c2df82251d46088c24884e91b9e075423184ad03ea40ba256c225208e200c3df87fb0fa612b417983a9044a522c9ee829329724bc464f44ad8cbe4f7439d903108aa327a237c245044a145475183010d8a11bc515944f145d11be82388030f7e1fec3e2902124fe2f62122cea3044609145ad904710061efc4c442458d060dbc24886c5048a16d42748ff484870dbc07d42238446090c28a808b208e1fec3fc87d3209a3a8c62d8be3062244cc62f86770e51090e111824308de12ae75189d288df197c12186850ff61f1406093a714d9090e28a865f0d0a200436d8ea308de12ac5168a2b0486115c50f44ab8cbe1a143fc904d0ff61f4c5028a2b062244cc3628a2e88df197c34288030f7e1fec3e2822526a240dc195949917b1088e9148a190446110e75189ea8447197c34288030f7e3a8c111844319e2022c33d847d079a1a0c1b783010b6a074c9c6936f27a61b1410c94fb16be18dc94e8a8088873a8c2218b57143a2d6a221c6c5048b2ddc6aa42239d4625c4751865f0d0a200c3df8b0f1c5e2d2a0facc3d08ae30ba0ecc52d018d074e18085b527b103ee18086048117074c0458ba501f624945cc41d38116076455181d903a62aa404580fb152a256c63b86850ff21e7408f86d307ce28cc51841d983a60764116808b03ea49fc5f741f581f6022c0e98aa918ee076411682230d0613940fa927f131507d623786850ff21e7408f86d310b22824140828504de522c39b8d0f1d623b0c75d82cd03ea239c399910107ce0912111d27f17c907660e98aa9011603ec0ec822318fe354463e422381f6022c0e98aa903b231dc47e868483b31a0c2728c770d0a1fe43ce875b10021f3c62e899b18a23184a4283e71412227c25584ad0b7e1a8c3628c6a83a70464045c08b03a6088c116899d0446074c5548c770d0a1fec3e98795011603ec17b81d921362e9c5d190311e3a4bc217bc5b9285d088e0e98aa918ee1a1440087cf0ff61f1404580fb05ee088c198d3a714b50bde63b8f9b1775) (ReplayFast.packedGroup 6 0x824e6c4e91b9d26e671e8ec69363103c8e24989a39e26224cec6af214d164e1488593050d266e9a3813a8e631cc41ec4999a9a213a22c3c14d1325001e67c8da519ba34946ce80f9000d12ee2c384ba932f13bc6ce49939eaa0fd47a6499188620b0c2ea8e4a93174fb466449898aae121e6b68487006926062ab94be92b74d44a624951a55a0f4a4a6cd671f920fd47e14941a6f2344a493c45308ae249c61b4935926a26c42298990913f227c6a4493b82923b2249ac45108ae264a493c47916b2115c53c49099b2617722bfc2330afe42122cdc945128e166c49d48fd9fbe24246bb489f9f060fd47c347198e3236a2433c6170bb1210617582ac8f7b17642ed8081214d1e767ac8da902963bba3b9cd431ee60fd47b847559aa63e5c1fa8f9e8e331c6474c473187661b4238cc14914111bae05d94fa8957115c25546d58bca1f72342c3cb08c517f62508fe4894735ec7f883f51fc511e625184788b23269c4df8995135a0f9c229945a89971144622447998f232cc28f84788947439c2518478895728e4313447581de11a2221c45304810cc669e8da71a7109061f387728463468c77293aa843f2f4c2878bd6841711fc19883b50a11075618b8b431dc9074e810911305be53ea045d3e70dd610340c18034804f022c01389fb001f009c0e9821f0116009c0ea8b8d0466022c01381d5171a003c1058ba52182090210fc0270116003c1058ba521822e642608bbc8417009c045865d0d0a07545c6820b0796087a105c0270116197434281d5171a003c1058a5d0f3a087e47e8b9883ab009c04581d517922ed40078231174a43045cc84c1043e2ef2118c4550cba11d20eac0270116003c0ea90c117321a0c26082491779082e013808b15d107560458027174a2ed40ea8b8d14ba197436292b31796073c68b41d58cba1a1440187bf1fba14643628bca8117022c013800f1626074e0ea89c88117074c105808b004e48a4118824193ba2b6456e86d50a822b82118d2ef0d062774124894c8417022c1e581d3804e074a045c20b0956022a105c02715c62774013868b10061efc3fd87952452082c56c886715ba520411e8ae08417022c013820b13921ba44ee420b804e003c34190c103aa0924374820a811708c4013808b139108c601381d50117003c589802713ba009c0458ae509822b72045c027001e430451a808b04172b7c5718adb15d62b648fd8455264a2b82045c00f2182009c3628b6d15be2b8c577851916d1009e04584ab0416009c4eb808b004e003c11890bf180d08c632f86870ff6022c00787c50416009c06085150b224e3c607421fa8320462105c00f1626022e08c8027801e022c01384ca8117197c0138841001e197c013808b217e3e6c536408ba86a009e045821f0466009c118820a804f087c04582330116009c10f83cb0462090436a865f16021d5457c42418cbe090432f89510a822d12120c241164d087e10f889f001e4504221821f8116009c118800f043e2c4c32f8f9b15f5087e04e86830daa17f49458e29062249fc364821f0cee46e22fec65f1f3643043de42318bfa1c644e5885904611c6604582310bfa1a0c124823313bd17f6118800f0bfa26049f445fd8d06003c013808b046209248a087190bfa36644f34719a2820f2c4f14231801e08c438c89cb04623a8ca3447198182271c4e9865f0e3108c6398800f004e022c118889f8cbe3e6c5024731801e450400780270116110c118c65f1f3608c45898afa8463430404e86d50f7a4794714928b0462068c93f821f03ea18ec398917727191ef65908541167d1c6634387fb0f8a45549884233878e08cc9c283cf1b3d1b562428a570f7a1c022fec4850d8a27d436a81d10a1a17f428146d58be2004c4f645fb80fe01ec81482c288df0a4c1798e868117022c237922912b6003a237c08b001e17eca0c846e8bf748a4045c7190116197c2fd89e913c2246430389f08bf7110c045c00f1626249c49a86d5208e1fec3ca80270cbe1a0c44f808b047a2cf42fd84751689249e36a800f004e430449349358daa003c01390c10cbe24d44a0801316452506860944f0d8a2caa36ac00f004e411c3fd87c50daa2504860865f156e2bec5a58451242925067518b0e8dab430450b4223a6be4594a3580c681170a9c12340278446009c007808b1282272c00780270446022c36a8981845a43d236ac98113a6197c34387f90ff6273436a89ce93034504502865f0d0e1fe43fd89ff0daa2802045c027001e506404549618a9e517a4a0c65f0d0e1fec3ca914113fe426c500446f88de51a2109d18f042600d2111c00f004e250411186e912b742fc4e542238dd2197c34387fb0ef24d44111911b20460304943816307920f2c82f81830346020c5318429080629a24a0c08b004e003c85f8b1313951e769a883c521760c9c8fe92b302c647b2045c00f0cbe009c7cd8b1328d1009e04580270417197c3ce40279282022c10580270cbe48a44a6c94d12a328744a84241963e090423a495180261d545a6494d966e249459349418116082c32f89350d0e1fec3ca909b165e2c2448c8b36926b2c7c5838919164d181e00985b90c0d249e11485b91f8a4c52105c02701160f2c32f820b13e227a44f0891988aa11d2105c65f079248a444f935107a218dc76f855504420a8495382c104d6))) (q (ReplayFast.packedGroup 6 0x38ba0a8c75307361b84868851d0a26200c402871b0f7e1d9442480911096075c0a8854307561eec45987f71161212e4c387f7130921260f18939109621240eb8cc71e5527de1cc809d03c624e44fb904710061efc0eb884b141a2124795853d0a86294c1cd49d596f6300a4e2c04506d2061c53a898b030e28740c386a594da005c537460383ae289a0c3d03713162c440c380c1030e2984022836706224a2c1b48a770c060cac958820d043608ac10983b9223e0ed40c0805d0cae175c2f089d5159628243dc88110d4a271465a8e2f189128263e2856b0a8e2b3a4eac6890ff61f142b6868910061efc3fc904d141227545564a09987e328c71789bc93ab232c55c47299d1233e2301c18707a62754188898b0c063e842e9804506d20d9c2748a6114e64a2c31784350e52419404986810992476426949d586224a2c0228367070a49fc154d4e12561061e530898b030e275450482a893ab0c4430c42a98552011449fc36913b50aa61548a61107a1a243fd87c513a90aa6022836703c60c44539927f04f209ec4a0893e830f2a7453083112516262c0228a5d030e08b49248e670551061e0228369030e2a5a154c82d055e4d4a0c3c98b153a01141b3831114e64a2c93f821b045609cc31e8ab71552411483085d70bb6092c2ae90a70552494c0c3936a956f08ac9458e39151a429c0914aa987a62a8e1c283d8953b497402249d5a80e2752530d037153a29840604a9da06e29840228369152f009c4ed42af818a0abca644a61808a262c2da85ff28a6155c530826124fd0d2e1a58f9103da3dba549c4110fd129de1888185182643224e9c6870ff6274c74089d494e73a9c94d81c906f529c62f0939e94bb09e493f4a4f8a925002518c315062619449a888410822085a1dfc0f1077e489c18349ff958e27fa515ca3113850d2e6c18f911f7e3dbc73f8ed7200a3c247ff80d5007a0b3407b81af0695286e8c981a2931701141b486c89283262c4a08cf8842f085c0269086942f399c1704a09845a47024fed183060d266e753851b0bf1254611693f69047429c4cd807f0f790bbe0a18166857b089410bc315210e28248c880a301724382108c00b2021011685e804481f706fca0f4045942e293c07d804505de285c1088217254a5354615942e842f285c02286c705de03ec108800f19520e641d9821710464052108c55d057a175c952942f077652ca07dc04505de0e6450b85bd0b6a084407d82bd001e0ecc196863504fa208c4a849d9982230724a8d003201a0fd46c4482395ae29bc2f88a70857b007c0188033070a286c3de8413057903ee2da80fa857b0ab405d8a5c842316f46548a97004d01161778045070a285c01985ad057a208c1cc82111fb1234e4ec8c631b29208e50b82ef008a0e140198a770b5b0894a6d42bd85de28ac1d98217a9660c9a022c3b3008908465398a710bc629ba022c399142e2a7400782ef077216b402289d111a650646548823042d011650b82ef076a08441dc85ad076e007c01883d3065a4e0c97686c9219e27f40d1804526920af405d85e88b5b2a4c3644211953a0bbc50b82110b5a234c34b89508b5b003c1cc8ca90b7e208c4e89419042f13a480942118ab216b4132832c800b08440028216953b0bbc54bc55d152b0ed42eb45ad8b5a19341934a938b6e365a177ca1705de293e9a890b885df0ecc17740fb844a2c4c07d495b8c9a3bc2177ca1705de293c4ad86c70c5218bc21a807b013242e4549800f19520e647eb495b85de285c36488d312b6526c1ec8a1705de293c3648a950c2216dc33783b925c52a56469949b12b60f64549c03300620ee4420822503ea1c1c8104a8b8aba0acc4fd42ef85de1b1c17788d3149e285ca4d83d307ae50c46e090cf07724e0c19391910c9a27f40d193491de24cfa50cc0bb0c2d27f693c88d50a05266e30890a70ba202fc4fe42ef942e266ca0c8951142e266c3648b13283218a41e98db32182431c31892c713ae0a3c0b382ef18a9275e02281610345266e9c18a17133628644eb4a1b8aba286a50cd2ad00420f4a4ebca1913ad29ae172830693af285c4cd92ad08c61b441e989d7045a492499f4a19942e266c9568463143209f41964a19873228bc1e99099293615bc1ea90d7076e32a41168027064a1934519499b942e47d485c938314d61b2400f80310066285c27484e71b820c9c4cd83b91432464432684d51e86071c9a490c494d71b24527855928a629aa4cdc99b0276471c0d14a6b942e003c65485b5073228b419685a9237e098c4dc895e94cf098c2514a5d8146421a52dc83d262d295666a8bf4949f02041da90b893b331bc6938c6a88f711ec4ec46a58d4e1a945d785131c662ee251cd48d05810b8614882e1051921062ee88410bad28ce6c98ef094632f3408f8c84933706f44cd4a2fa00e360c1fa8ffe945b19bc6fc4a2b8b6e1b2250bd383142d288607482c6943f1b1c2744a098622409c1598a08943b16d4920855728a617fc9184a1ba076175a50ccd932076092a50bd0bd139526fe06280b9060d26ee4d3899f13760f844df4a098ca227ec8134a05855a219a500c64d0ca607348ee49e18a5e27824fec6170f7927ee20785dc93f314d428249e18b3a3fca23dc47b192a143c64049d988f632aa2cecc750b3a2d842878c8893af011c19649cf8d8e) (q (ReplayFast.packedGroup 6 0x26b4a4491811381091613d800706d249fc5054237862a193432985bf046e4e14122451586d21ba42df4217a4f241dc8cc80c51e6a475a032c13f042d00161ad81510d8a0da42df835b02a218cc13d832b05020b1c38c936f012211a41b483150a2a194ca45829f018e0e843268177050a09bc1b380070ac614ac27483f1027e1dcc3aa800503da1ccc8808065145e45dc67a85911385019660d8065186a3b9a38cc27b0c660a040bb86df86d21a960038a0a8b2316444cf463384f6166e93f84e48b0f001c4ed457f800e24fa295c35b06ce0da483282368a2b27442df44e586d213160038a74842f138c67a408d8bb2176c2ae8414800f085c9c18217098a009c0a880070c124d74112808d070a139455a8267058e026c6cf44e5811a085c262802702a2001c3048e5d0aae19d49ae8225050209bc6e482c7013652d44c4408d842e13140138151000e1fcc304946f26ba08941548ab528c643f41dd803d807a099c163403d8c1251bc1958d9f0ca6023402f852b00790aa63f985570cea18241378dc91c0e424475c8527007b483c9618504800f085c9c180070552139401e42a9842e131415444e5842e0c961128ce5013a408417c9451034500f61928217098a009c0a880070d060d9c1128ce526ba078c01e86770e8e5344272827f05f2076493f832b0ca60c545e784e9046e3d646d48e991e2640e494b8e6b09de40aa272c217044a131428a8006807b085c262836703c60c94341822509ca138c2bf827f04ce3ddc7ac8fa71b5200f447380d30e321cd466f457f842e13140038367064a089428acce52916410c14582c7013601ba272c21729a6001a1a5c225058e522c8219416800f085c9c18217044a49fc00342978cee421c15c85dd212208da003c00706ce0d2c14b83d2874314ac86e4325852e0c9210fc21f17a90d2e10b84c502a20a5c112868324b24e448f6864d20ca46fc2739335274652545524007800e085c112927f052e27fa192c6830b7d0ab64a08938800f085c26281510d8a085c112927f0d060a5c262832b20ca0c541b381510b7e0ab4179827f05fe488482884e71922118c0f18bcf0e52166c4a091e9203e4f2c2c38006855b085c2628225058e18cca454297842e08cc10b8225098a009c924906523824d74341938316261ba4940828104de0a1486b90990ca61934842948b00060a7c1568091046e031c3458c77027e1fec40087950db6324c34186e909d2009c93585e1053e49fc19282970c3e0d2c67a8934869734048bb83a306950c964328be6855b1ba484c90852502193432990650d0615fc91080b9027608dc374927f0d0613944a44217842e0ab44a88514855b085c9268217004e524415682d5878e0f3c813930885a7336471383f51c390ab610b822d24fe085c013855120ca52440a88683064a0d9c16982d521320ab433b83a10bad0ab684c90d70cee183415691c50743517411b42d58e6e481a169c32506ce085c01381510d06272c4e8909909ca04fc11689d12132435c924828504de0a041b385510ac60cac329864d1de228cc949803705a6176415680bb018a4312169c32b0c9a194c77885c107421ad435282d30e9a395c6a18f631d6237c47ae8149225d0b4e16a82d31f211a967bd8e011aba1b7c7af43299ea23d241fa8d38864b085c116802729220ca439b83248653085c1168329004e085c86b90990aa2194c326949b1465160681983508ad318a41c2453d8992176217bce47170e1412115c03508261cf2091c7bd00fe429c09180348117142c045421784560c3c10b8326857b151c2c0422b804e08ac15e82f6865b20bca3642bd804e08ac10b853d0eca0cb49a8832729360af229ec47f26ca009c115821721720c9c2ae841312b5085e2b4853d06b6054401383670d0608ac40292ad1b824d4435286750aae061c32a939109ce46b410b852728da42ac90746a586b6009c11586a4909319dc9d1480586b61d96013822b139515a61ad85690456009a2b4c53d06b6009c0a883670d06272c9568dc126a228c427389990ec608342a2868b0ff61f142b48a6c8e3719d43049217232a445a29ec35b004e08ac17bca6d09822992154c6c502a108ae85e82f724fe05440c3822b0436083418892a31e664a2c1548f2512b22aec557886f03ae151489c8aa10cee21d46bf42a986224a8c799927f251605445568ab912ae075c89c8a9f10ea0aa228ec22b04360c44951928b02a24ab431b887509cd004691a81850022195217bd0bd02a2272432f927f041a274c0c3c27b04c22ad20a8c04506d2262c0c38151045a47040138a7502a2262ca5b82f682a3061c4c5804506d205440138ca9182e29d4112830129aa0b1c1498b83181630745058665013a024468585e113b216d46eb4151808a0da40c3898b06ce2714112830129aa4dbc14f82c702a232a400589d50d16200c3df83a50a7a37f481080910a3a38bc5f0451d870e4a3c28c8b790fee29520a8c04506d2061c0a88c0102a2262c4e28301044a0b1c041818717f6300c50190d120421fec5eb8779002e10a488c8bfc82a3262c4e28301044a0b1ca6a829f26de01141b4818706ce05444c681d71706307450586650122170c28c851317e61fdc5fc4151808a0d9c0c389c513160c0411282c713ee535414f936f073205444c78be1170a411c1d5c8030f7e) (ReplayFast.packedGroup 6 0x5b410f800523822b641e883c90aa252444108edf0e6e0aac36f8011279d05b6319800f0c660014341816d049212c6380868a85ab001451a416d8aa252449248633000a1a0c258873d04921b2484c90d70642089416a809700924b6c26f8729058e05fc96380ed03ce0a040b644c5800a28da258c821030a4bb210fc633043e003a1d0cedf285200d210fc74d0c66197c002868329221544410877307a209241e483a1099a00d4009906516021b24258821f12322be2258d0c10cee481c8df933502162a921d0c74d0c661dcc341847f0492524492486c90b660e848328755096213149e244b188fe0f241e89491053e0a8c399803509ce2ac40c1872903be12c428447738c66197c00286830ee6092438086868ee71d343418633049220842a8949124920014364801321ae426464e82250642025c96d82d5058a0b1c96392c309be0a04807474d8c66003c319800529221cf4548874d07a20f2451b8765855618da3a6c73d0cbe470434380050e011cf639e8551292218cc002874d07a20f240088a368eab149c33b90c11ec1004676f80108e9b1cf4a488633000a435c84c8a37030a4b6c112473d8c661c6634182468e031fec3ca920d0e02161c38c473787a20f2401a873583024bb2399c3d119a51b7e2a8876f1a121b7a394c19d03462b440c1817f012e0aa472e82248e334fbc593458790021b6c3fd87790b0d1c06583823d16151ba602483d48dbf15448218c9d049a219a0bac17513f118ce0138d09238218cc2a886e91526009c2a886df0afd1ba601385510c660f1c2bf83cf29221b0436fc6010da70a942cf46c18822223405582a3006a1d2c28492690216504a352d2f323c5191e7e78fd107ea35ba319c0270c3315fc300860fa91e01342c64601800a277a2d6cbd121362f4a10fcbd7043e1d7a2cdc67b1afd16460b8816d037a050a2c3c7cd0a6e14561fe85148aff00144e3451da4c6048a28ac5e124d5142e30c91650c7908fe0db823e88d302e423444e5a1c24662266c2a30b3d131e88f8314872b0e541ac44c585520b0407182c486d318249e2435b935a100c4ca43258c9e19dc89a86c08647155c6e44315a0fe47da189d46d2586483a157c70323210aa630680c6844b43943598122843719dc9f38527055d061e20185c682a336a41f18e30829f118c7f6406188063b72022c6510c0100f6208940d0a0e193c359888c800f3c7c759814b1a89001686a81510d8600140a88675000e0c4494590bd24fe086c1128187212a00f40c091b8807b1454003c045000a00f4187814f06b6296400388bd217100f618a80070552053c0a880610a4e13340a7815100c2149c285928d24a213141128999007a20d2030c00500c21314112801306560c4c35283230b5a0f4a191c151000a0c9428e406182a200140a7867b098a089419593910d4a4d448df90870122025c19180610c1e1392191c22506560014a5a8d9f04de131a0a7c14f008b0da43618044862b001c5898a74829f053c00382a9a70629d20a7c6a5062a1a941ad8005000e0aa41848323029e2fa42628013007a302c60b854917e6191c5c142a9a4b2131201ec00506b6054433a8609239e51bc28e9217055251ec209803c8a570134a6c451d8c1243f4154946e865b0cb455a4005800a0d7c00286c302a1090622b8240800b435400244e583b24cd216ac4850ec50016272903709ca14ac06084e5000a0544295831125460b5428e927f25164ac40c08a8d070a1ab4a4b451d86221474195452b89ca145681b858685ab139494582d5000913963528005062b0c9426241338266532c9964005800a42f418a43678aba030218ac005062a011686a804486970bc417b4315800a4e0c36184c4852f098c1a742458a0a072c4fc4237849e094c502422d8aba0f5a002c22d044a49fc122835b02a208dc33b8367000a149c14b93e7055f3a347b04297800a08dc1ad8c9102a100160038369048a08b4112835b046e00141b386df206a22f414b91bf055e302c60b8bf921b22fa2157c315044a054433b90870122025c87180611d8a4cd417c81d8852f49641164245845a089493f8245045a4d7411b800506b60d9c14b87f5244a0d2a14bc35b02a208dc6488245845a089411b800506b605441b38369000e0cac3298651062a09145058297069509161ad8151045a089419583150ca24d7411b867706ce0da40038a0b237e421c832859f01224cd414f81d8845b1394188823706b608b4380857e845b0914272927f045a0f4a122c4e524fe08b410d8311046e0d6c0a88515055e030484a8245032114561ad836909ca001c93f851d13b5091624486d2846f0d6c0a886c5000e0d6c1b48367000a08dc112832b062a04fc1224237846e0d6c1b4859b045a1394060851d07a5053e1b38369029d0ab69f58fa8848b139c1228a2b1ddd091623184e7186a40ba11bc57f044a49fc1ad836706560c5409f800503c60ab413f8e9e800b0d6c0a886c50009085e8d68065a23e1582002c27b05020d6c1b383690c660cac28a8237000e0d6c1b4836702a2001413d927f0c660cac329864d062a145412282850502085c1d091990a5626ec0328199058d14ae003835b06d20d9c0a8800504f649fc319832b0ca6193418a8515048a0a1410b83a123320a04842819900ca263210bc21700ca270c4d98995134e)))) (q (q (ReplayFast.packedGroup 6 0xf44a4816102c6077c0ee9351099209fc00e801b01323b8c02784350822031c87090590dea262a13fc027007a13241c2856307b105960b28145007a252413f849d0ad23fd4204815b04f220c41368eef1eee06747d3911503da1b2c80844098ad205944a4856312ba1cc213fc027007a0594362861b12921704341856901863fd48178f5901b61024036827f04f220c47e68f77033a4d442ff84c9221a1a040be8d4f02f63ecc545848f288d102691186d082cb1a0c01384df093a051420f85c10ac61a2c3fd87950ad2103c035816502ba3cfc7f88e771da2036c07b81a9175a1c44389877b0dde43b439688330e4a385429c8ff9095e12dc3a68f6b0086044c71f8517047a11cc2048fea881f15a401e80271292158c4ae83d9005a2a2c1c2840f0bfe10d42968093250e05f426445699292257401e80270ac615a41ec452d800a14b414682e12086157c2ee47ff853e4e32296c23903f64682258c18106fd0c8e25883d8807b001401e4151881e00d201ec1511292272434180270ac614b41918411079a4944364803d0ffe1acc0c182a3024514b60a88949139247d404e80270d06158c19186c90a5a155c3f990a50c1219d420787331cba00d48228c728a5b158c3418949004e05444e4832323ea0dbc2df83cd0a5a083410c89bb1e4a2bf24ddc2a5137514b6889904323a50c8e8fa836f09d227347fa86c90fe6103c6a387f3081e19d4304902104d64894191852d06264b6c1ec49c99366054401389490d16200440186db0f7e290451b8a4923ea115c2a1861f039e17844ae89c5870a1d9431b802f0f7926ee42586368e37269c4c441518d06054436442e780d626ea0a8c02712921a0c2b189c521820b9c04e815103421fcc21b831285cf252401389c50d5e0f1486089c90cea1824a36871b06461d941738c5512b927264e290c118ee1a2c40187bf1482292422b92fb0e75271601389490d06158c4d9809d02a251b44e1c29f0ee505462df815100d626ec6e7827904fe40824ddd0712565054604e8145083e05444d686a493671a2c3fd9289147526b60b192b28d4b35ec3528e14934f061401e471995621c624cfc1fb050d26662ab898e932b06040ce40d581ba03546ba498fa4c6262ea2585d893131044a3081850316461a4c3d1ad2862000a49cc939231d2616753813b063e0dea4a4c0051291256e800857b1f25256615281b10c16212c18f8cd692af0a942c6809b012a212c03d8edf22e21e8a0d8c2a502ee1634425807b01363b7c0d887a292a3271c2f085e7275e27b24a4c0b7004d2506208932b090a461493481c7128210d404a871d099234aa4a0c62f1a564daa3a0c5470e8124fe1528fa092730aac3d14919a656023a473d36b279922f62f093ae811f10440578fc70c9e023a305c2a5275e182c7d0486fa55e332c3e143af841a0ebc2b64865800a219411289ea90cb001405b8c0889e3147c27848598cf2182412b832290af155c85a46058056181239ec55b0e791cde00d8736866700c49df42d986660b6236fc55b0dbd213e24e8b6a909715744fd47cd8ca63c423b9d35127911d569458f9c8e9b00148cf41b985ba06e239ec31d24851cde05e93e28e530dc442b4719a6fa4392047c08f21e63a5230cc1af1ce1125e3318c8e85b30b6424b41e1a2a607820d8c0e3036116b6a038b6689cb10540574395854a492ca64926310cd0cde7ee8451274e144c28c842326760fda112cd09001d019e6c993bc801f1a0c002800f0c321c64112874d0e52019c9a883d10792076477286790e6e0e5424c86550aaa15bc8d194d92262024419b84e721c6079c09b894112c90cde24c913122f20cdc1b08d6919de4ae21cac3d126a20f2477284630cf21cf466983f1005e093c3e691cd072a139219bc679226e4c841c98ad1018d076682d82a10741019e30c87290e9a089438c800f000a1a0c86b8337109e536404b809107aa0ecc1db806709d2137c671836103b20e4c1298d3480cf0f541db83b30cf247cc04190d70d161fec3ca877908c616b4871806712ca12fc3bb81e7067a4dea2d6c36128ae3fb458084530b590cde33c8317071a0cdc8f9809700920b1c0d180ed03ce05141b0916f24e209ac26f81508e6f0f241e893651dca3bac8d193228e530894380c005245112c600c8c552681089600787190cf252442a88737044a0f441e48ee50caa1d5482242258c321cdc38c86c5000a435c84c84b10d161c04a4882250e52025c96d81bb23c112c684c90d70e6e1a0c00786190e321dcc362800509611dce1b0814529221dcc11284df012e012468247378c321c64262800f0aa219e4002831710421cdc32a846d10951c6638c8618909f00ac03d94d880cf2c0403385ac90971a2c41ac7fb0f2a20d23a6c8590c311cdea4883c907a23b942a888210e9a1cda41ac493147520169bf884f0bc24e6a3e6c67906c245bc35a844e8edf00144fa4755849e36ea3a6c24f0edd186600780050eaa18644f789df13da1a2c3fd87f90fa641343a6905b052637444f847738a4e1214832918c8eab1864303857e8e9b27bc4fa89df277227b212cc25906b11cf623e83c9266208c61e883c9046105d623f817526451cce00d90868dbf0c646384487890e00d432983eb09a91336098816a843f0fd46bb416d839617e2008c9351fd9003e319800f0c66) (q (ReplayFast.packedGroup 6 0x440f9830107f21b1c27383011f7206bc4f941f380221b1c52541b596ca0f9c59c401184ae281c0da86c3091e095c008829108c60fc425140118522095c503827104d600440f984e1076306bc7dc41f3a39a07cc34b928c83e7118c2978a97094a24a4493847880230994135827104ae078c23181f309c24dec00841f387e2078c1b3816d03e50d9e23183468523095c5038253049e0d9c96783b10522123e13483f984c652721d8c09d09c2068c0d083c5091e06ec20283cd0c6e0ec2148c257140e0d9c96784e1078a0fcc0f184910ce6107c127848f0a5e3cfc51484a31c320a4412f822719ae411477280f5151a10cc2168655058602941fc88b70ba21b9a148c25707e6128c41582908dcf339c0a68d7a891f281c33989c908fe2a3491b436784d6099481081e304ae08ec1b384e10d7a3cec7dc8bff13da27c42a383a70ee10d9e12b8a07049e0f34822869709350d1e2978ded1d2d06d612b8253049e228c1b381b5091e281c33983f1009250c41eb806f1b26447c1dc933314321fa418b8347185a1b9a247c9c7049e502424741b5836a228e12b86c3140d0d9e0da836721c6228c4d0c1a3034206eca0f48a384ae281c96784e1078a078c1b390e304c609a42488673083e094c127823b0092418c24c806f006a3b9421a8e0501724ccc07a8a8d0caa10442a285d5114645341c183f91e7e28a4512877128550fe64d083f891470e747b58e151f5a228c7eb436784ae281c96789f909c106d6138826b06ce13847dc89c7035f47345378ecd042a06bc0d281a9036a3c1479d8fd3030a48b24fcc3c5049e502412b83f304a60a4418380f1094512b6256845108a62afa256c4ad150907ce2318d1d065e16ac67589351aea3edc7b38ecb01ee06a40f943f99cea384c1fc8f3c86cf095c2df867304a6093c1b3864f0ca641144e383cd13f20304958914d06ea219a4fcc9f925d90d9e12b85bf0ce609c451b8367138e07848a6852f152e0d246f68928952f14bc231893513423fba1b3c2570b7e3e9412789c706ce2712546c31b21652a2e7d18ab88763391c1d8414f8996053a53bc3cb001d29d61078d5a94df14bc6f68ff29397192c4e542159d9a35dc19793431ce6085407b934a8dcf3f8c7fc8ed10dce12845f74a6d93e227d42f389ec94cb043c8564a61916e450c1614a5d8542469252dd2a7006a08d478d4a598a26432c9b3427f99fa09fa529c1bb0f65276633f89d88ee319843b849f78e2a27da207c31b081d28ce2a8886694631044a1d4a2ba6d610d2513c6610b8528361e58224941715444464a098a32281629d92a91b3524c633985b11262153c12b93e111060ecc9d642098aea013c1044a038ce6135c01e940893ff364c21a49fb88261fa24fcd055255514f618b83011c76491c93782a501220e2c4ed853c872b0c5c923883124de0e244ed839505fe42324fbc67304ae41d42db834f18ca008ca5085a5097a4ce409e49db8aba06048538cd7012e16324ecc31b265d274e09c81c107de49da4e8c8830069106e76d841a935f19f401e825709ce26bc669473186321cc234acc650d290d2e77689f8848b095c1a58eed048a273633989cb8c9e194c9624681a39a0d2a0b6ceed02da1a021a5c2571e2a3bdc1a783fb069636fa4e4c47f0e4a49a4a0686511dda434c1a947158b6e095c2ab9223150d1a9e2f287150d4d1d463a89406938b0f3431b49bb88fe07824d7c01b0936194c8ab498fa50a2d3a4c4c317248d12de33e8257096d25762ae8d1e818719e4061494d943229aa265cc35099632c2418c317071a491a3bdd30323dd1d9630280348e6308646de4725a4d22234055940d2666071c40e46f589ba41d2340c47f13f1164626e92ce8ad30f343a6452d84ae3bda25bc5b527f512be6c68118801b00343de448f851a0a44129830720da26ba244c63b086911ce0fa862f070911161518718881f1224694402585420092204ccd723ce46e2176c0970e650b4e8b485dc859f158c1e9427f873a0fba061c38d0f5d00f60178319049e455a01cc3011c7500de4a48037013a00f430d80270d0600141808fc5271a38ec14f86c50732030c23086350ee60dbc0378d7b1f7638547eb82cf00721112061c037007a252401383010d8a4084106938d1a82174c31e85b514b500de4a480c3098a52b4002803d006e1184013868305a60dbc31a8ff509d218ec317887b079a0e1449c82ed04fd0b4e01e80370c5e25240138037295a262483082d2864737b481c42d38bae176c9ef8c55132a257485340c38d8a00f201bc949004e00dc1e283cd000a00f416986c5018609fc51b42d3804e00f43628949006e0f3426294ad0c52271213fd4ad1dbe1d947d04037806e1a0c002836f09d23fb4341803d000a0dbc2748ff5004e158c3148385106e3f7c1fa8d7702cb01241ec416392ba0f6201bc949004e00f40b281dd03be158c16984c9006e0c1431e4037807a009c4a4816503be07742b182d3099200dc0358aa2806f00f42da8027129205940ef81dd0ac6058c16984c9070a1b1413f803700360264771843520fa10441ef90e11bee262a169c07d005a02fc1914037807a16d40138163129205940ee81df0c36132413f8385003600dc04c83f30b220a044a682d3018e0b2422241639292009c01e816503ba077c9a881630aae263c50e4163804e) (ReplayFast.packedGroup 6 0x140038b670cb61a1c3fd87c501f216b45af40f9800a001c5b3865b0d06098434388010f9e226c137823b2492089453b8119004e1c7c2a6836106860f3c2c183dd07ce2cec2748776800f0014133826d04c209bc11d869506c20cfc19d834301f2001432c868710021f3c4058119000e25944c4894a800f001432c868710021f3c405811910061efc00386bd057a17842f386d3160218f4225854315f11b4e2f385e10cb21a1c40187bf1312001452480050c7a112c98346bda4922bec4c48a4281f300144b9933d000e001432c868710061efc5a6928f16821e5c4f64007839e03e40eb8007108e23bc6c346958cb21a1c3fc875b0476410c34a8ae7213a2bf418487588d2b009c92490430cb21a1c3fc875b209a08ec34a8ae51c6642742f08afb061217642af882c8d2b009c11d86590d0e20043e79043057a17842ec82c10ca2157c4168a368d0313ac2974631806a3b9444945a589b60b3a2d1c38d20b60f3c2d182ab054203022d1c3c7231d15a689680268ab315441e7808f054a492c4d887a31dbe469c93794c90c16412442b44cd89b61332295c55110420a9436980ab0c1d14962f8886e8a47009c8408dd08a4320c417b425986c63af208dc11b06da1bd208dc5b70235053e329864b04b1046e2698481090611f4329864f0c96078c24c86c30d8e268490181a102fa079c3d980bb023638ec391814e82371854060873902360b1a269d3510df510261528e8487630ed420a83b50762102431e93b7092a15d402787a3000a1fbc51b4479846a088401a446781ee148a204c46708121b141ef83b5010211e474d93ac891f264c69e447988ce4c7c31893c51d1a0ec413a82730945119e1da9249082d111e324865125ea4baa204c447081215d2223c5512769102631883b5082e15442ec804f22fe4c7a1d8d4f724920874a7b855124924f2ca6183b10bf246dc0c680cb249232ec98e862f2789101632a907f021646da1d8d3cb076a13fc0659249009e1544679917f0c5e4c742ec4305859a356a158c4d109a61214833412b8762009c33e812a8517013c295413381820ac2095c3b1004e095c2da812b026616942da83b1004e095c0998a870ac6456431890a882f716d412b8a8707660c1485490b48267151441d412b8ac60ec401384050c9e0f342ac82570266126c1b09377269e04aa099c6830ac60ec4013840508124d4432783cd0ab2156c32882570b6a001497c85790266027441f817b051504ce099817b89ce103c0bd830482671b141e682570b6a001414589c509ce08e4099813714c251ca204c3cd261510162da82570b4a0f341e293290a4a430485a8005016a4e04a5d806f0e0e0a2a1d8c4b707610fe61e68856876317fca2985b507622874180863d085a11948788ad0876300142ab85b50d8a514c2ff92410ac61a0c1528037076243048ca85a32966192c24d80b313ae261c8308c6d09450ec6a29924106de3fd451684e70a424f6c25a931286e735cc6bc84ef1a350d9e363824886af07ec0028238869749bc32880ae868f4714233931c85ef023c2a88dc3054a0f3c42587a31dbe0bc493794c9127e412455342cf8ce21a7a148c37325c9085650c8d2d0c2d06d64da838712fd05d614f82c482db068c52981a0829f1b447ea9189034503e642383a7029635aa065c0bb08c9030e7058cd107ea383a034c449088e3f82008c01101121a0c2738f8901f201a406186c501964dec4b240cb9aee46247f683f524463f7a034c0890d06139c0088f8901f2272c0a7868309ce29bc0f080cb00d1053e044868309ce00447c480f903c601a207ccff5065e438c141827d1c223ee47b482cd14e9032e065922f069d032e0de834a80d339cc79d832f1aee4dec01d80690dc61b9438790ed0fc23b347768f0501f20442044c011019619e4061803d02da15dc36286c309ce277c4d782451aee3e240a78089013a50240da40899ce600ec20f832f1c2202247b494091a8e4acc1da9189086905b606586c30d8a281a065c16d042a05d2044d47f0196022439f4245a1c6268210ad07513c227cc10a85b50d01085683a86c8836b0a1c4df895f0f664dea0bac16d002205d40da81f387e23f7a0bac6c7139a4b3c0ba90e3050609f40d7c9a1058e271a0bac49b14de05d48e681af03c20d3c7dc82e305ed05d66bb8e7314de13ac0f18a6d13d63cec7fb8e6b059e184478287251dda4dda0b6c01109ce1384363816d0e2a27dc2db82450b6e19cc01e89cd23aa280c2048031063650c477b81331dda05d414790e320c61faa0bac2b7228505b60b6817521c6286a0bac16d0022271c87184e7139a19cc0ba8275008e02e434a8a61062e38ec263417589ce1a5c8ea416d8022139c270816d0ce600f44e691cd069e4ddc1aa8f351f4a220c8cc90d32286101492891b7050d05b600884e7139a13840ba867302da0d3c1aa8e2b21a614120bac1750022139c4e683f10ce600f436384e106ce0f141e680351dca319454683551dda49bc819846b068d05d600884e7139a0fc4363867309c207cc0b692cd26ee0a1c7d289bf02e907ce2738673007a00444e686c709c20d9c1e283cd0ad200d41438c6505c60c1c07883468023095c0088683140e1b14008868309ce3fd4138826b07621a0c2738ff504d609c40f186bd1e760d5c7dc8215069226aa008c0110d8a))) (q (ReplayFast.packedGroup 6 0x4bf429740d18ba64172067c4eb083903260b080c909cd003e0078df508b200fa050d193113d003e0048431047e003c6a4812d232a0fd47c1400f809a002421880a126923e241da805107aa117426e8013049208a42c5800f09963e1a01fc1b31cb200fc07b8eb500120144043c15d1f1100fe7c48f8701a2396401f80ad010e352406792f71f09033e04380cf232a227a043cf8701a2396405680090092464c0288f2102ba3ad40898f83087210847c283b501fa033c04340fd835200fc08a90ef083e10ba043c0811f0e034429c8f8b086e3be422880551cb200fc0048087100e03f416492e71f011086068803f0842021c37887090221044e8c98f21001201440ae8eb503523e1c72c80ad237a044c7c591950a723e1421081148227034472c803f015a12d425e8f8b1d6a06e407b87110dde43b40438113083e124402491ae87c70ecc26f8bab09cd06e672c80ad093a12f4a418eb48367352405683e2825b06cc0048431244202b4949898709b2135c12492950371033e067812d1f0e1166216858a836749cc949412d876a112c24e8e590012227c7c480490a2e464c02884d907aa37d4790815d083e20cc75a86f10e264d52067c613232a127494b83b50102396405680091f16033c77c8635092a107c216843100923e1c6fa806f007e0344860808707b21bc42f98713025a06ca067c3b5232a0024372909109d6033c11fc4651f0d033e24e8e59015a0024225843b019e3ad411f84590a72114435d8f211bea066491040cf897a033c93986e88dcb465424e9297076a020420f842d08623e1c6fa80d108761aec75a84bd019e041493980490be60f6235dc0731cb202b400480f7036e441c5d682c90e22340437788331e4112566a48613232a127472c803b015a3be431a841f085a10c47c380cf1bea034475a8495010d18d68ca92a12121184ea338f888bef396407b803f015a1db49aa458b8012119225dceb501ee045a24cc41f08420f540268df4892b486428843ed8c6a3e320dcc9351f0d06ce2888eb4815b3e240dc8f21015a3e1c0d98d491cb205245928eb481931b1c8c440ad815a3ad40d980c8815b02b40dc8f21028a2412067cf89097a227a056c44b03723c840a2800910f601446a4889f050e0ecc6768f89093239640a48eb5019e12f405641b98e7235240d9c14500120142067c107097a0fb2064cd4902923962004cf891f1a002405480090dca3e1c0648f8f03663e2c83283b3244615dc25d849d097a3ad402a81b7092a033c7be80ed1e421dac29c8e5921ee4d52067c0b9017602d40678df5009a038476f8ee51e420e5c1d38f80819f1b947c38f8f0c3a0b447c581b700aa10f40648073278206e43d88f810bee170472a80cf1ef112563728f87087a032407480df01ce3df46fa8f2105a201cc88e86ba836746f4004c6e51f0e032444f8f8301d2037c073805908723df46fa8f211f1a01cc35d86ed0dde06cc7c782d1229200240d381a91f160b2e77c8eb502ba1c9a0d9c0e91efa01643728f870872039c79080df1bea01cc35d86ed03663e043b38749009212542c58f8b05963e1459a84eb0e090b2e0748f7d01ce3c8406f8df500e606cc7c083b50df23de416586128b1703a47be80df1bea01243728f8701ce3c8435d86ed0e92125437b87910872032429c81ad08be186c2c546f98ba639541e0858527a10b2e020874900e61b947c382cb2592201c00485c11df211347c544958dca3e1c20f84211f0a0ed424a841707ae3de42e0857325923d6a35dc9151cb1184e13e8f5a8b171b947c3843900b2184c7c2804901be37d403980e71e4203a47be858b0dda231472c458b819206cc37c8f8105963de42e9870b1caa162c39f46138092037c6fa807301ce3c840748f7d0dca3e1c21c8059019202ec21083ad04fa3d6c02089010dda203c3b381b30596101c7c08f790b82336c3098e550d761cfe2d98585223e03e2372c0e501d637d46a4873f23c603bc79080e51bea396437286ef11891cfe07580ef1e42352439cc14d1cb10f6e04e83db08961da20eec09d0d5a10444468e5d0bb6193c3288649053e50340ee91b9058d1c563088ffc8deb061415286f48e1f001459046c184520892356c183091a5032271c71b0181111610c871886cf0b1c160809708890b961b382e50c290d9e810888b271909ae1e393ad1e3508ce512894483bf00144f941dd9a824574281410da5660f1c04e81a1037608cc0ee949107960d9c2a883cf1042077c36486c1210e4b940cb802f021a19543b186790cea1ac43568c9d272a31544d087b309c60dbc43541df998a077613581dd03be08a48899167204109ae1b3809d0d5e1c3c38a86c3078e10741e5918909d209ac7348a5a84d715cc81082f9050209ac009861320fa113a38ac3670d920d9c38783c70e291c3e6a080ef0e1d1c561b386af0e721c5420e47398b76296a38ac09d1cd11c3e2358d408ab320842ac46fba3064e4a37acf2d10491b9e1fe80af13b60d2a371c70523be176a369c09128ea2b4235ec47f14611a5614e82c28cb719942898a8e8457063411545fd82160c822d6c00516c9160e49f924705e2424a1eec42d08c50d0e7fd85fd1da50cfe6548037181909be8e7926284cf0c447d042618a324412126c0050231043e3278651021d080e12682031f4103e624c83d8800f) (q (ReplayFast.packedGroup 6 0x152441d8b5285530bec34a42598cee535c11fd49f10e908d60a48d7a8443501c3e1904d094d07f60028af883e34d1416241ef9a3218820edc25d11ed07660cc8720838717941304129968e04a459c4187855244ea094c1db162d035e079841c81470014050c0a1014607ba050c12912e2035c050412983b225e4051c6c3014302840c3897712f6028c4b784570251028e4bc80a312e2070c05181d912e1028605081f107a502860f88967030e25dc0fe80a1129507f6009894a83e325a40e1897112de061c4bb897b224e457c2f085e50a1a144c08c8f5712d907be4bc80a312e2070e0e18936830f061c4b889cf126d04a6867942702520e8c255418781461b1c4bc4129892e25aa06bc0a30d8625e2051c6830252252c06b897717261a0c05140d7830e25ec06b894b1062259206bc683004e00dc06b8966830f1a0c0c340d781ae25ec0c3c94b0147028c4b240d792f2035c00b897281af25e406b896d12ca24dc4a58185213e1bd401340d792de11544bc818701ae25949d7894a830f178430481190a92061a094c0d712f1028e051812912e5028e152946f0bc2028a094c01712f102864b9812901421b0c4bd4129883e25e400b86c112e102860f7838301420e1c08c896512c604a412c83170fca1f8c443897283df114c20f88ed12e6004c4b887690232155c49b91ad2862259415280af0dea46dc2cf41dba6d204620ecc2250452252a0e1c10d129506e61ad89c0834f00149d0418b809e15d2079c00501e6138c4e340f3800a070c07986c5265606e40c581a712321b1c04e80950d8a1c7478c802713e5070e07986c5265606e40c58095053a031a079c30101e610340408cd7058e0b0404d82a1006903ce93e8411034e0f0420684ff010200bc00d831f235647641bf917522ca025423082c70d8a371c0e190d3231619fc09b80f30ae20c5413c82631e29070e18f91d90d8a006c01791ab1b8e36e40f141a7a6fa069c74d937d0a06122c0dc809b0ec906e60c5843509121a549b541a7811e065e002829a826b43ec1bf412d800a2baa092c00515bd045e26b82ce822b438c0cd4113a50a413a07bc10d0d8102b658080a9949203dc0548119045214aa054ca49015a170434587fb0f4e009c18b8b5101522d1407b8b2713e20ffc0868b71162a100484f40a9949203dc05486c0822315440578221046a524c2098034815302a40568b510222104407b8a0b0bc215440558b2711222dc41e783c7131e2cdc242918b1526461433d8ed90caa4d142fe411181ee2c044f88105821a030207bc0ad164e13045ad40d78d161fec3e280d3a74e0462056c9f11492034c5ad80ad0d81034e0568b1516a2034c59b90c112ee0eac34540d396a2412c40187bf10021dd43fd87790f8a19740568b15002e03245b183371fba36ac5b8850d160229240e7883106260672064cf9b023102b672980a993e202a46ec8b27015a1e945a240ad93e202b401389a7160102b64f89153160102a63618b6f079a22445808a49021a2d6c1e281d9006d02861c183870141028e4bc839b15020e0c050c96313122592003d2eb000e0d62043c033003e08e2029c0970585010e9ba8d7c807f001458f403b817a071c08780348013010c08a8f89007e35247c380d71cb200ec00480ad237a3e2c89081b8808700247c683f11f1216dc1f1403f80a6028c7904009810e014c7908009037a357c7c4400980a63c840548009093a3e240b090e300a63c846fa80c9007d002675a80090e2243b40548e5901ee02b47c6827d1eb6010c088400f86ea2a62004c00f1f0a3e0c75a80a1075a10fc0548e5901ee016403c80ad024a045c2889477065e3e2c77c8f811f1a09f47ad80430012101c3be86cf03de4b0c7bc4009801201f48b5800f25864e22054c115113d02860508f87083e162a051d1931f110286225808780a63c840508f8880a739640568113035a034c7c380db0a72076c396871300a63e0c04384ba80a7044c0d680d31f0e14e405680db007e37d40048053083e48840ed872d0e260134051807b0a1a073c0078f851cb20ecc24c83d724a206740548eb526aa127400983f08153065c0828edf074211e452e405381a6044c7c38539025a014c02c8d491f060ecc7c6828301523df47c7861d106e2432096c11301a63e1c29c80db001e3e1422081ad00f202b48d480d3007e37d4026807b02263e1c29c80db001e3e1422081ad0a1a02b400482c9025a3ad404381351f1e0b447be81c30c36069a043c0d3007e37d444f808721c504d61d99065015241ec33d8595018e12f426186390caa533c09a8eaf1dbe07f4190412d81a6044c7c3853901b606b405690f71cb203dc08980ad0259070e16480d3007e37d400482d71ef20ae418341a788be1cbc3c7412da6aa045c24e812c81a7034c75a8113034e00242fb870d1be906ce1808462834f1274250812c81a7069c6a481b31df2070c03e80d31cb200ec0078f85022611040d68079015a002488882c9018d06ce6a48e59001e3e14a218112834f021c831412da4463e0a089cf891f16003c7c280791cb202b48de8f8300b210fc1d681151f0e00fc44f80db1bea044c7c690e3050609f40ae8f7d1eb63ad402180f7074e3e043668f8f05a218743ab877f21f219ac1f3849f061607c43e39356822b00241f6846a8227069c0d482ca81fb) (ReplayFast.packedGroup 6 0xca40ce818e867b0c5c18789df03b20c6418d828b00f600d41d98955062e11f419e87f518f6102c552433d83b20c6418d8d93062e0cf487090cf27ce1b2219ec1c103390a2e9398319062e07040d184d7024653641068229062e0c3c5818317061e27ac2768afe83b30c6418b812305150706091831706320a2c0e084d31dc9070686081e303820c5c091847d078a0ecc1a6842f01fe079c3d980bb0ae1070618d8319062e048c23e84d3006a43040e081e329b207641d9834c83830cf418b81230cfe11f486081e3078a0ecc26a834d04e6070407f82c30dd6079a14bc279052d0656317846282a302040a841238246089c0ca4425882a17720cac123000a0f340ca831703a221948678b0283a3006404b8733009e1b4c0ba87f68247065418d83190ca211f4091935f006a364c1d985dd12aa0a7c0e886d3110a0ca41a6caa518f64662194c31b062e102c63d90e083a3065418c831b02464d7c01a83b3219e25543288d930bae0f1418b800510ca078c2c581d110ca06cc2d5848f06521a7458141d18e0e36c20d9d0e3144201ba091c1950ca20c6418d8317024618040d08d93057617720c7c3170c01048e0ca831b063211f403e80350246071c1d98c7a8247065418c831b062e00140c790e10e324a64091850d0a4e178458181d11609065633f93ab1302157c2ae81b3032a2b04418898920fa013c01a81370ba6355a0cac1b324e6135c21293ab0aba15442af8981000a19fc027822d0bee01740ca840f006a17ec4ce405d88fa02748fa92b300ba44c489487b3132210d20d9d27309ae10949d5855d0aa2260433f847d26be06cc856840f07ae0d342fb81952566408489887b28bef1d1c4a086c8869b20c49a686c8836749cc21293ab079a4d7c26b804d0b1a05d416382c50baa17dc0d9834c8bef1b4c4428732869b078c432858b06020d342f94425a75604c426c84248be7132c7aa45d388fa174c560926f054a1b8c0c2818d123242b4027860e8ba707341ce88b714c240cc8a180bf05e20b0491585db19ae38b40c1881a8b930b044e3459f86021b222c5c603128d15de7da8fcf074e3cda2b8cc2d0585156e01280c08ab3012466945218d56213c6444517817611aa1ecc3d90a23013416344e3890a4122266c3f10da112ee654864684f709ec139863c895700141fc44a9a2e20de224fc04f0e99070e22b81c2893315442ec8a3314321bea09ac185026912560028b22892319a465244878302212c85387a3222a1762044c683259e0d8c2dd808886df00141b7446f800a259218ac3150ab1118628c879e88bf115c504445988fe4064930818508b20ed420b8f2d25d9116693e84e283b306ec0ec40d781ae105a082c71b020910fe1b284cc81f30edc07c44378cba1e32217c1bf13a510962ab895c8843156c9704407805e1812200c2190e790ffe017873687f302b45b74291838a0a421f6c67b090d0eb68be8908845b154411641959b6a0652033d37d00cd0d6e2ab8822866f1b6432284a882230c5c08886f2846f16ec73383630ce61544a488cc52492062c4988237068e0ed44e842f78b72399c1148e5b06025364a26938685972ecc1c38caa85931544a4880af104246dc17b949283df07bc5a6833702320d6c5a882cb14820b241d6433793d229040f78b4d075a29041ad8b5105962c34229833707da48cc106858d03f90fb652082f31c762be219bc2cb161a0d6c5a8845303de2d34041833716a61b243f9868b07fa1fec3bc8424866f2904048856310fa1b0c19b8af907c74c0c4c4433796aa0b2c1ad8b51161a114c0f78b4d15c619941c387dd0bc2261c90b4313a5b238cc45e811885970f8c19b83e307da1a2c3fd8795059600fc4f48af9047a454c59e42cb87da0f8c1898b4b03de2d34520887d13d21a2c3fd87c501a647ac30482cb214a0fe472e82ed20890fb61898b4b07da00dc5a943ed8d860f8e1f18b5506b62d440f78b4d148227a457c810d16960f6c08c85570c1606c4057831f063a46da1f1cb5506b62d4452083e3023227a408683db16950f8e1ad8a4110fa27a41ca8af8878316dc9ff43ad80262d2a1adca4103de2d341ad84f515f10d6e08c86c716a60d6c01f864107590d6e363835b075b2d2c362802113d10d6e3638b5303de2d3409589e8862707bc5a68013148107be2bb831316aa07bc5a98e430ff241341ad8ae31c66216c2f0850d03fa290401382a51b86492c5a5864f129200dc930808c86b715dc0f7831316a6390c3fd87d316aa0eb408c835b073617840fe8a4110fa0c5c1528dc3249649bc5a5864f0c923c9410682c513d2060404b90ac875b15342f885c907360a4c7ba81fc83df0c4c5aa85770d8e2d441d684a71a062b8c0fe835b062e046489987d30fca0e8c0f743ad875a2a6c5a543ad902a1b6c40887d306262d543638b510bce15dc52083ad023215342e4846f03dd0eb66628a4086b729041c1898915f10c4e18986c516a10c4e57c8a4106262d2c1d68b0d06b629044ab820d255e1f2440090db066d0eb62a38453280e50043e587c50bc2178c3c587e50232189c15282f30bb638ec1fe83ab81061092189c3ab161a0c4c19b43ab948221f418a835b82321b0c2918b52866f1b0c5a94315821a1482189ca41083e1b02185c6c30e290b5e1b18930859718241c242c9961a293c2f28b550d86))))) (q (q (q (ReplayFast.packedGroup 6 0x1401b8027129207bc4d9817715e22c2437a8b0b188610dc0dcc17307fa0d2a0bbd2ef0d0e1fe4826802709822c6c5798add209e2cac85286c502ed06560028af283270c442c14177804e1a0c79183f908aa130439d8b2305e63c94106817715e5064630f83390a75063e5ad8b311642110c587417b80fe020405f94b082f300a4085800501fd042e014847d2182042c0d0809d02f219ec8df8aa509aa063c1d992bc82f305e408581a1013a4304867802906de009c8df9199154a3cd40c792bd076633dc193837b160505e608581a1013a430423e849b25b605e4867805d005208b4832836f031e1b248cc845d22e6175c31484a282f3464c03780df0345042e86080291d4e01f402e810b02f205ec0c7819107ae4af4027816d058d0646860809d138a05b4091417b8052009c86790c100ba32a40c7817b013a4acc0b6929f19f64e320c7d0cf00ba091a0bdc02900ba0e6486790c106de0f5c95e80491c1226e492f4179a19e009c860836f08fa126c753801f078a0ecc0bc81a3253e43c40dd9071073e12ec8608ea7219e11f424d836f004e0f141e48179034606ec878801f20e20ee41d98031006601f485e81850a6633dc1f685ad16ba501c3e18b73209a1ed474b9133193105e60cc90e319d6263485e80a08217433c860802906de01743648021021605e400f83b50766092c0ca8629094606cc8b0804682f30f5c95e81d1009e1632085c05d219e1b2401090c100520dbc2fb809d256605b44d0929f037644a471d839f25ca10d419f8981252e191a02ec02902f205ec0c78191218201740858ea702da074404e82b9045a51b44248424821706440bc802902f64304002810a80bb06448608179005205ec002805d021746fc8cc8aa51e6a483c12c405d80ba0644860817923ea00a40bd818f0cee00140e8822d23f2481c085832108f20a8c160405d832243040bc91f5005205ec0c786c30cee11f42fb9021079a027483f80350342042c02e8762832305ec300418f800a08fa0bdc179054a42943618677005211f40bd85f712ae212c362907f009e1e8c83e86af218218dc35b818f266905ee0bc82a502f649bc1be8651198105ee0bc817b054e064432884e5076a02ba0c8c17b02f243048fa847d13b61d8a0bdc179054a4294014860f24e605ec0c981b929921bcca188190837319dc23e907f02f2194418f91b7015d064e014817924e61364852817b031e0a9433b926f06960df484887292669063e1528def24de0df418f8391027505ee26c899b109105e6361808b8052009c33b802908fa077c860817904360a9c1e681d320fe022a0bcc1df0d8a4304014847d06de05e48c4817b099610640c7849b237e464c252417b813a10d41e2841c82f3077c36281792566118a0bcc1df0d8a430401492b309961064002836f1e72063c0eb8b528247452c16340ff929227ca071c00516b90116019855f0089019603f8424808b0a8c212403b806a3b7ca324029805200ec07f817b024619fc23e84c6805300ec113817b275619fc01d847d20fe038c0dc8257026e0d644ec8065005203fc8678123008a05e40e28193031a070436493e708ba09cc16141c18d8a29841ce843305f9064e0e28029243e064c82d8f190d924dac21a80952605019609b806502f64b5402e41b981c605ec92a938126de18ec35740e388fa05ec96880ff07ad01960bd880d12aa11f42c7885c807743049af806502f6048c33f847d00760b04163804d268a15f412b8178807711f424d935f03b2019415c86df01fe117402680e3037205ec867867f08fa4eac968857d07ae04dc207809d03e2070401d84b522c6169a0e0c17b275619fc92885990382236c1ac41f18cfe16542cb84d52822167a0ecc47d09364d7c0dc806502f6433c091867f058a0b7c9d592d129f6076406b86c9213e0e3422683251c3e04dc09c93b70dfe4b4a0ecc67f05be53ec36e81d904ae070633f85a7097a07020ecc5950b2e4d840bc86c9097e4b4c84f93e70da606420dcc06502f611f4968832b01fe433c9af81d9058a0b040f892bd037107c60bd93ab0b1219fc23e83cd0afa0a044ec41d9a6be01940bd93ab0b1211f436e90cf0656048c0bc92550a220f340ec800f25b606e20ecc67f05020d420bcc67f026e103c007835880cb05ec07f90cf024605e42df8301058219fc23e93ab268a01920bcc1d9078a41f40ec847d0cfe0f1409180ff02f64eac2b093452226078c0ec83c5079a06cc95981f101fe433c091858b17fe22ac0bc41f181fe05ec091867f08fa123c9d588a103e215820ecc0ff02f6048c33f8217275507061ac82ff260506e643289f281ff08a49af80ff026e08c207fc17b27560704114935f0aaa11f43eb90cf02460f2c53b83d10ade08c40d9840f01fe003c0e293c31472396c3d981830302118c265853103720ab44c641b99c9e3a9469b8f4f029206e207fc17b08fa1f5c9d58555038208a49af8231081e0f440d9856f14ee0f2c2a990cf0246111c1638ec501fe18dc45086070b1617ca0e0c13109b246d20c7d3e703723f9a0bdc30f06360a2c03d8231067a1b1c0ec8319006a0f146c983170ca2048c33f847d031e14a43fa80670a1a05ec581868b0ff6200c3e287bf0382005c57d41c183824e9c60741c1993e3f7461c418f83b20c6418d828b00f600d41d981c108fa) (q (ReplayFast.packedGroup 6 0x1e403b8de4804b1a2c001400f800a2152001c003000a2112001c11d000a215401d80030342000c0398077001e0dd46fd869b1c01003e01281810006011405886c30d8e003c03980a503ea013c02490210b1a05b4847836d0185029636186c7085a003e086807100f201cc03b84351bfe377405282a1053a003c30a8e171c4a41a471086a3125a2484730923a8163000c0228175083201c471d82a50162250a0bac6c3000601cc03c8ddd00ee37fc1ba8e1702fa0a9402286c700e601e403b8dff19b614cc7128e210d4605d449940b182fa4892022c00324f6001436380450d86000c0e0817f016205dc58240b180e201e403980770822077421a8dff01624aca0bbc0450d86000c363807900e60b9445c81c502ee38920e2c6c7008a1b0c45c81ef000607041ef8501081a1b0c03886c705ca07040c180731176179471a8519116219c466b81d2838301d403980771bba376c20893c71bc22c1445c81778bca22ea022c6c30d8e000c0fe8045033e22ec457807500e6115423a8dde808b1b1c0fe81d1008a13fc001807900e60762022c045000601c40e087f7053e071426d81768383011490984130306077a022c045266602ec0c181c10a06104c0efc07119ae1b4a0e2c16d05850706001807900e6192c32985011c4222c40e087732399070603c80731baa12843918e1a808b01c400186c70382007c0bf8045038a077c4e185d883bf01cc03b855710c2077c16282c307e63714701825f0af637ca0efc07900e617540ecce230d3238320e2c07900e601dc13781c51bfe17443f441c5a78e41ac16141c1830605fc1ad81c1006a048c1518e5d230609bc43341c183060d6c0bf80330a3a27ea022c17f0006431201dc00510d1000e3618002801b49bc152831f06fa0e440c340038d8e000c04e803b008a05d400681fd00f201cc0e0878303e105d603a8079122e240c46781d9247a433c3c18d3111b10036001803b008a024404b809d00ea01e403b800d11ea05d4485821724da147c0ef87d882eb49bc18881ee801b01c403a807702ea49bc1a582a5063e4a543de8efb06fa00348b58ef50a723bf20bac0790462230c47988c8808b01d403c8911126623fc45d925b0a261eac3d687d1102e216c456831727ae0dfc937838305764adc6db942510c100ee001809d008a05d401d88cd126611440e28383070e22b49eb88ba838b02740ba8091012e01d403b8efb1e0e0aec15c82e9038a42240e6871c838b07145c383668077025c04e803b013a086c22a88ae843701d478186991e1d05d694a8469238500ee03886f521123bac9da850d0076122c7d28755113201e403b81751192227433283871a1905d691e81750f0634ec45440458006025c04e807900ee244448b804503fa1bd484493b5121613ec2f2926d1f4a1f4445288151c6501160388509091a122c01d81fc80071b0c3638003008a06140fe817f0306086c0c2809d03a1086e048809706b6175c40e85dc808b1b1c361809d00f201cc02281fd03821e0c45d81f1884e22ba0e0c8b30eba01d403c925b117d011600186c70d86025c04e818103e20114286852f219e085c0e0821b046224ac47f90df11ad08c603a807900e6109c0ba87831c9a23ea10dc07500f201cc499890311b2109c9229318842f01d4463890b1222245c14c88f483e30d6c057404580061b1c361807500f201dc022890b1222245c47a926d0bca1f6427981df8f5a237427b90cf007d011604e807500f201cc0e080450ce2433c0ef893312062364213924509ed077e0ef88fb02ea23fa0efc09700e201e403b85131f5e0ddc1ba82a1223e463a022c1d903be01141af888e83b301d403c80731266240c4788427248a4512001c6c70d86027400181d8808b01140efc07900e6109c0ba87830eba2062022c07511fe22b41b588ea8007077c36183df012e111436181df057618b404e8003116a0aec02288610cde155c1698404808b08340f888ae800702740228181000507c603c80730a8e3b720efc07103be11743618097013a18b492482a3076a1a5c66983d483bf1b0c363809d03b307640e081c5030a10620ecc07900ee242c488891724da1f4440a92d903fa22940c28673062e106a0e8c1c1038b22ec45c8175117d070603c88cd119e232447988c3030a22ba0bbc07300ee38020bac07900e601dc9338426823b001444a40859292021408e845102ea1a2a08ec563004e05dc01b91ad286204740fe4177838a021416a865f1292114434381758ff6200c3bc87bf085636ac04181cf034502164a48017006e02145288a7f0cbe1a1c40187bf14c605d428687db14fa143c2898a7b15124304362894f095a495a0bac037010a294453f865f0d0e1fe482690a310b612b43628a88810b00dc0138563286246b4042811d819a11748db858c819b0a947e3834b222a176a042c949004e00dc00b935100821a0c0bc8085012e013c24d817503463154273408592921a0c00b80370ac605e40139351235a50c46c990a70bae17845e9874117b6005c4a480270d0604ac3f986c88083193c241847f0902011427282ed0069005e00b84c1007d005e260803703820474228868b002e05dc3fd8801100612743e287790eea1efc2a5856d084610ac1fb8dab088203340208085243a0fa20dccc43037241020e2c005148107060028b0682ef) (ReplayFast.packedGroup 6 0x92c36286830d5e026412d85510aea34240b14181863a3cba0b1c5bf079e0f1c49c86b524d610c40d04099802e064400f824b030e001484b870304720f1c00b824b003e425c0c886c5030e00143818239004e15443578683031e463c76f8d7f07221ad432a84df287a262c8d89198802f06441258187002e007c12d822f2321005e0c880170496061c00282251485007e145801f04b608bc112401f8516007c00e824b02fa06040c281910d8a061c0138683009e0f3c024816303b602649ef838f0531026600f816300920264836829d0ee646241b784e90b2623f214ec01d04ba16fc85441db804e1a0c306860920da076a14cc5d90ca237aa145c24b0322009c0c7829905160644013807d049606040c2818f04b64eb488f83771521096e0c880170496061c12d428b8496064400b8187004e00141458a428533060403e848705560ddc88f8034851701f41128487078e0aac1ba918e830f009c006c2a504de0b1471d82ff044e061c1a580810019061e152826f058a089c71d82ff00fa061a137c07b0122025c0068187830205f40c3424b898a03dc0c88017032b001457d41918d8a092c0c88831032a001451d84c114850656125905b0556427c0c08381062e063c0ca91b9044906561c085a2832300140c88175000a09ba0c8c00515e20654002828b03de092c0c784c115f61a2c40187bf10021b6c0028b0108aa52e429b8191039e17841c993c5263a0aec0d1428b800a08941374281800a2bc2125c24b01ee1c02125c0050d8a09bc8a9838d0d16200c3df88010db61fec1258281164e1e543e2823d274e325a140c18f25120a0401f424b800a1b141379153071a1a2c40187bf10021b6c3fd818f049602b4140c457032109be57984c115f5096e0028a42848320c44ef418f848219b40c786570d1219e401f8017004e19dc0028b1b16421b141fc8587160e096c7328b1c831f19e412080170cea19dc002826f0502186c145818f16ad0a2e120828104de001432b86890cf2009c0f78587000a19dc4928b088503090400286c5015909ce0028b3e84df001432b82410d121fec3ca8679004e096c33b823d21362cb212dc6490c96223435c92688483001433686c507f22ca433b8b3903de19d412085ac84b340ac81c84ef1e2501ce8d780728497322c3d2803e848f351c1ec4243999a086c4ad901482973644770814b1e95088e00280188413006412482f6803316e412185b9254e1b14104801923b2004c72d830104520a74163850b04462282121c65119e5006603f8019005a02fca528243047f02f429a4209847e091c2dc92a7062e5294104854f0aa60c0411482c7009a1d9483e8d56848f08fc36285b9254e004c18087ef0452193c324855305820b1c83e829d009a13540fbc1f72365090e7d086510c9a35fca5487a2847f16e411f8cf280cf3a6c033423f8d8a193c14d86c70a0609244f9823f00f2137a11fc5b9064508c607980d705363b6c8ec937123bd08ae2a882a52522471210dc0051665085e1b291da83eb0f3c112417582ea28da0f8c013245107ae1d28d208007000c74741df80061eea0eec003120d0766001910683a7000c37e41d1800620220a9c4e7005213a2090ca190c22185c0a98120838b0bc431786168383115c55e41b9a8de16b20bfcd4b173d05de2b185fa823b001451f41058d860292061cfbb0e0e3fc2052c005169101e61148a0c80ef12cc561407582be3a9a039c67b27c101c633992be808b00145a3403b854a08ac9374025a0c23b02007d3b326c5000e0018dd9000a215401d800f0f4e0094001800503de211408586f510e606e443b400f808a003c3d3807300e200140524071804a01c4047803a80e7001443640458ef2030a012c025000609346f1923a804b009448e804510c6001408689ee808b000c012891d044a08a443140258006378c0128003004e05dc4308073008a493c0f5892080e700940bb8861020a01d408e8003004e19f403c807300ee153c74e85af04b6070418b817f08363ec471182bb247d070603c807721fe3ec477f8e47076105fe2a785af03163a7400180270cfa01c403c8077062e447c421841703f63ec203ac1050006009c012817710c201c403a807900ee247c4668933044a43442e687fb0c861e9c82988bb11fe0c5c81286bf111d04160018027004a05dc430807500f205fc48f893321a21fec3d388bb062e041447f84f71182235c12188ea820b0414429417f8006009c012817710c201e403b81c10a8a18fc34387fb0f4e07140bf85e10b95071603a8079124222d407988f909ee23044688fcb11c1070603c80770b9905fe2b4800282ef01e403b81c0804b05fc0bb8861004a1fec3e98779000601dc0e28dd110c6242c91e8851021a23220e2c6c500f201dc49581c18a9a17320bfc17710c2000c03b891d1ba21b1448f4177804a1fec002887f0006009c0bb909f0006009c18b902508da1e9c002807500f205fc28684fd09f221da0bfc003004e1f4c0028e1f0bc2493c44441778006009c03c807702ee40948968d090b660874a268fb10bd63bfa0bbc1770b6630aa0bbc003004e0c6c038807900ee05dc19d8d090b664eb43a783bb1f6105de03b85b31f5905d608689de823b001443f40c380f201cc21440a580ea01e405240b1854a0c5424c40a590e213dc43b40458006))) (q (ReplayFast.packedGroup 6 0x21649a892ff09ce16fc4d682e7028a1a920c9c61b1ca5061e2818044830717e402240ff800a26cc0028a370ac603fc34587fb0f8a060c4538fca8307021400289c7146e28f40c189bb0089060e0028a41010a28dc0c190a11885060e5268a37010a290434583170a261fec18687c50c8615920b1cb5f03de0e1c6ac4151a7e2011208bc26f0b19044e1e683a0821f043c8d140af8732090c52a89d516fe143c47240a58d621952012c025000a03fc0528229138d02ae1148024814b03fc0128027000a5244114829f146d02361e49491233a0a7c1578183053100960138025008a03fc1128a0d011a043400285411475009607f8551141a005c9248225011a043401280050e3610440558841040e0294236848516da20d434340a5911a1614549408d8c6603fa012c02701fe16e407f94912492009407f808d022600148328117015e178400b883d014a1a2402287fb0ff21e548268150815f1544924863d08b602ba0a8c017047a00fc4658b2a822f10b4317926a811b03fc11282290119044e07f8079011b03fc34186c5034d009610e8229045e1544a2985ff143a0ed46c9859b232a023401240ff810a001457281f5020a03fc36281130216430455c8ac915161fb2089c105000a03fc0fa86c515f6061c22c8ab9153e2b2491c8044820b0014521800513d6001457280ff02162db40028027020a00145bb41058d0e1fe48268afb16621bd45af80450a3e433207fc0050d06005c0138b2101fe290c57d86f5020a0cd40224105a1a22f02061c1f9193902be13a84a2814b15440c5924929220f1c2088a0b01560bac0fd874b006a503493483ff031a1acc40e884111ce1fa2046d4911dbe3a6c0c68961235647646e3407380e6118c8d78a66808b001405280af022e01140468b3f0cde16c44a940a59682030c08280a48187030c59680450d8e2d1422f81ee820b1b0c02240af822e030c5968045015e2b8426e81ef163a044c082411783de030c0578ae1014201143618192818701140828045011a2cfc64680a1008a07bc0eb808d167e1b1c5a28457015e2b8435085430f6e28fc8268af71c660c4c05884ae815f01143638005015e023459f8b4510f2170402285bb06c60b5c3618b410c22178c7fe40af800a02bc08c808d167e01142dd831706360c643298551008a19cc2ba91b704523bc2057c005168a0114057836503de115c06185a50b221b0c5968b1d24ca0292061c005008a02342dd8b3e815f00140468b3f008a16ec0028119011a2cfc2a880450ce6195443c8575015e19cc9d5921b011102be0468b3f051649d40868a3e811b00140468ae1008a1b0c05286c7168a02bc2f085e70bca2d041e08118815f023457080450d8e2d142b1828b015e2d042db81ef224e2c742c88116815f01143638b45015e1b0c0528547018608ec1d187708187023457080450d8e2d141b186c3014a1d440228673018502be0468ae1008a1b1c5a283630ce61b0c05280af168219842f386210fce1f8c3e0904d057a4c9c11d80c387061ebc57b40af808a1b1c5a286c3014a095c2db80af0bc217949fe8118815f01143638b4503de16dc1b1845701863ff2046c005147e001457b8163000a2d1402286c3014a0e1c332832f02a22c2c0d882a503de11540468651249602bc2f083fd1c66188c40882f30ef20eac161408d854a0de47d082f1011906c600281511616058c5a280450d86029408c85490bca50020a8c223063a0c7c1458163000a2d1402286c3014a0e1c332832f03620f6c08c81510199088e145809d02c600145a2832f008a1b0c05283db023224fc17c8e3a8363001411381b10d4e04620c9c0a5070e2cb46f68336831f179408c41638d8e011208bc5b706c647d408b8010823b02442c64045808a0294362829c808b063c0b18045023a009c350828b032600144108af683270a2c59f819317ed063e0b186a1053a0a2c0108aac82c70114042811d800a2bdc14e8163023a1704111818e84e702741548317294a1224515938d024605f41c585a0831f09cc08e88ab0089058e08e85c105160304534411d82c604720a9c09d031e1dcc0a980050bf61cc497f42ad85ea34820b1c005055a2bdc08c829d02c60a2a156c04501ee0a2a151c82100310a76022828b023a03dc022829d0d161fec3e2800502324e9c59f429d800a2d1402282ad21a21fe48268005023a0a8c5708a81094e178414e8af685470474002887905450ab600280a5147e0014145800d15ed0a8e145839515ed0a7e1e483cb0e6a4eb214ed3af16810a660108415068d06e62f085e703710a2e00289e684b7262415284e507160e240188e8484970014432820d0d161fec3e289c713d63c9498889ed09ea27ba120c55f005e0aac18e8181015639ea11cc00516bd07d6197894883e30f6c060400f801e34520c8c513032102c60bd88210161064623887c6812302441f140998bca02620c7c2fb0ffd058e2fd853c81331f54409884c803f16e4953800504120b2429540178d8a005c00289f1003e026400b800513de277c29189ec803f1a0c00b801e8133063c04c854f02c618242ef836924d637a41dd919503220aac2cd81db845e07d20c8c09902c606442d9832c8323004c04c4163813200140f84099802e00144f58017000a13044f1401f800a03fc12089c6802f005c0c88027003e) (q (ReplayFast.packedGroup 6 0xba49c682c121e209ea08ec053037e047400f812b03ca078c070835d1c760062095c5b928660a8a08ec5b9037e0474077824903c9014e0298129800a023a08ed19b0c79014e02980cb800a009a029d36f01960e0c08e838f05e20ba41c482a90c7a0b04029801f217a06641069097000e084c2da803101a61ef412685250081047606581bf0252079c07086c51c760b0c1b8800505460472094d36f18a9047608980b381660f4a089d33704623502065c1bf01de07949b780cb26d61192065c2e9271a032a07bc0270167082408585fb0166027404780f30a5e0a6c244812300b902ce0478095021602cc07f824d0412001c2a481050132093402280c908ee100c8f8830901ed04160c2820a8167023c104824d000e1524082810b062e02cc06480f7808a093407b8041012a1eac3d6866308061f4440b86a925761732082c10b0131038e3ed8044800f001c0714103800e06e207fc0070a4103de003812881a7001c2d640c9800e1672056c007020502a60038a4a8137001c44b4099800e2ce204ac007162d023e0038b02811b001c5764085800e2ca203cc007189101060038b72804f001c4f94025800e2dcc0c783f8802f0dd47244007804a005c002800713d601e44e34025802e00140038025004e01045218afb294a023c10c805c80cb11fc0224041804e0f2c00b4027802e00940028085004e19e402080f7141a52442a881db043a41140564041804e02140028007012a010457d4027810a005c0028683004e03dc506821d0119009e0328085295a005c0128021000a001c5218017004a0214a568021000a1a0c50680270119021604c8017010a11fc0128005000e290c57d810b03c102660428eeb002e4d9400280f7141a08748ce4085808a02640428017004a001407b94a5146d026600b8025000a026407b8a0d043a08bc822809b015202b651b80ab862e1952054c09901ee005c012868b0ff241343fd87d3000a193433c867d148a28dc5269133148d026e00b8a0d01ee00144be4099808a02160038017004a1a2c0028a4315f6042c18b8b31035602140b9909f0471021600b8007000a290c0858b3118862d2a010c53d0729005e0108005000e27ac010800513be008404282290d161fe482687fb0fa602ac0098017000a14ac18b8119226627b2042c0210afd009e1559304802f005c3b78021802e0084013800501ee2932010c005004e03dc51d8027002e001401080ad03de43443fd8795227a011404c850d010a42bc08c40858aa2076c38c821d044a1d140424099800a02b40f786590ebd01960038194804f001c0028afb0042005c00280070472009c4408a43072a0412013c005015a1ea408c4021800a005c0f7800700421c3c11c888115f643443fd87f910061f4c82687bf012a3f142038099023201940138b0f062e36149dc804508c22d5c3a58eeb0fe22cc204cc007000a220437a853d008a058c5724095800a001c5214085847a124c022846d0e490086341802080cb001c0798027008a1a2c18b82730ff61ff41fe82310f4a3f048fe8c5e8083005c4188024807711fc240864f00ca0102003c08501fe0ebc04c800710ca032408e868b10021b6c3fd87790f8a001401d80950aca501c2a28afd100a04ac580409981fe0ebc9af403b81a6001c04a868301fe05e401d809b004e1a2c18b87fb10021ff43e287a701524c4404c820d10ca0cac58c909f22a605cc022910f0bc2387c28690c3161102a600380950d0603fc0bc809b184e19740138317262e0834195811881371a0c07f803b0c36021441886c8807700ec00280070d8a02a201dc03b000e026a059c47f016500ee01d81fd000e025434180ff02f22f4c86888030f7e0ab201dc007012a1a0c07f81790076434440187bf02a630a461981eb0225054e01390d10ff241343fd87d30d42001c04a85630d0603fc0bc817703261d4c0a9850d27724944125812b08f5064e00380950d0603fc0bc802702ee0c5c86887f9209a1fec3e987a70f8a0e0c9eb837902e60a4c0c9931127724a0c10686a310ca04ac0c2821b218601120c9cc27186245140229019141d05de350817707064f5c1ef819682ef43443fd87c5000e4e9c0a9cc270dc230c201dc007012a1a0c07f8179010a26241c187530736178472e803b008a34fc53c403b862e529422c803b009e2192089cc290dc230ca069c0070501026632c8098815302a457840c98d161fec3e285650c7e0014064409b800a2c6204ac563000e0f4a047d113054201761e28112806f52941f140078d161fec3e2800501a6001401b868b10061efc07f873100ba054c25b81770d8a02540478411128207bc003801b01361af4518843508da112c71f853b1656146458d4007882207543a5940d0a061c9490890d30c92001a04ac03702a603fc180800500ba05dc3628193054a3c647418e3b1d0a02543bd4193800a01744ef417782ee03fa0a9c05d000a00dc0a994a513bd054e002805d006e277c056868b10021b6c3fd87c501fe0a9418b8f191d060dfc047883110961024824801b10ae219c2a28567041a0b04179862112a227d202ec03701fe0174a5293370729017607f80370e62001434587fb0ac61a0c02e84ab0bf6054c0c986ad008a1e945794193860240847e2847319ad017607f809d006e1cc420f85630d06186c0c9801700ba) (ReplayFast.packedGroup 6 0x434c0204179800e19bc2d38a5f224505de0038fed0d2e3fc20b8c697000d058e22b8c4682a73b7c1508378829700145aa413b86c6001a09ac6c7000d04ae2868513014904a63308663043504862dd8006823b144c012411788ae2812089c0070ce2143428984d5252e061a088c6c3000d042e013837a810b2cdc5b8808515d504160028b628207001c33785b121d103de07b8caf136903de28f80f681ff086c5d98519178d03e670c918905dd03de28989a281e716dc00340d78b7a001a045c08b000d034e3ce821080a70f9c28f814a800f014c0038128819b15cc266406580ca061a065c0c50a6901860e6806081930fd449d8e6c81670dcc1fa8fe11e0213bc7ed4019816216dc058857304ca006402786730166193c32884c70d860d6a059c365016215cc132801901660324027867306ae127c3de8ce90d86469a064c0b3294602c413280190432335c8db8385086a1b0c09040b3816602c42b9826500320c648db86730ca6127c18b82c3056a02ec9ac40b38162099400c8573009e0d943398655223e472c8b7835501f21b0ca5581c902e2335c3e69203193502c61b281450d8e02c47f1806708c6107c21986a481630d942d2922280cf019c6bd40a994e6041c09d40a5804e010204dd0cf02f2001486780a8813316ec9674035805e00cc2af8035055640fc2ee4095806a0edc8564007800a001a01bc027006d024601381a080ef01dc020408f804a061a046cdad132e3492045c6c708c5021628c8387066d020e46f846a80f3019424d406787ea3fc2030c4eb0a65011627590e08083141402240378a0e0112014c1890089009e0c28044804b12140224021a53e45ea00fc6c7046d0036100800c803319cc10b400f8d6a0712006c24f0405001e013800f0032007c0338085001a093408682a7000e3fa404c401f804e011400f808508e20064006824d021a3e64003401f80320f2c00786c507f207bc22b800d01160264287853b0f721f1412693a7000d0066006824d001e1b141fc809503de115400c80450806007c045913f0131007e04a824d008a437c0424019801e006415380268033006404c81ef012a003c36283f9003e1e24042401f801a04140134019801e0254006824d07fa100c02280271d161adc414400f80320fe4047800f001a023a00cc08f003e010400c8007011e003412681f1004d007e04a861b0032001c00680250105006600f83f90026006200fc08f0042026c2dc800f003e04449244019811e0084020861b0162034c126854d0bce025400c809909e201140148799102a366c28680372136021201bd25107fa114c2e340298f9e199a00cc24d0052011400c81ee8053034c242802907fa295c01340299eca143493080268033009c00c824d021a025422a8ad3010a042c04c82610a2a44fa00cd147012a0064010c10d004d006600c80850a26457c003401988ae070c04c80290cb60232007c0270d8a010401b81ef01ee02140108e8b008a003c1be837902e60c5c559808c801f00dc0108e8b008a1b1407b80850ab607bc1268019000e1524020829327be003c0468665070e06443c2830902e61682007c03700423a2c02286c501ee02140f7824d0032001c2a4804127ae09cc0b9800f0129008601b824d0032001c2a486c500820ff406b829b07860eec28683df1eca0dec9eb80d30c9a02347ca866514e1003604d82a5001a0fe401b80271f8e4db41be9337276e05f48b28aab00c10036013809b001a1b9c03c400d80420034020402190220a9404d81031c660084046407980f201143e287a7012201046998099021602146c581ee8123208400390a5022e4e3c069408388a601049bf87e3209a1da41268083070638cc04789890119020e22994010c7e1f7203cc6f50195019e1e2847f00ce0074017831d054223a425480a503fe1bfa033c3cd00ce1adc8d54061a9461322029c0050151012e79b869d1e9100e63c0907c806f1b140298037000a03da01bc05302f200e4a52838b006e459471d40378166014c362803700720c5c1bf94a50122183c030804b266601e4928818d08261d9203cc6c5016600dc01c94a50122183c025822d04b500e605986c5006e237c01c80610dea4f2c06640619d5a183a01bc6c500c200dc066933708620aa4133802680c30c0c965405381663594362800501e602cc1c1805300c216e41154061808249040698007041a151c0f7856b004e1f0c37a904d1b6e0112029c20d000a03cc05980530706093400c8007004e0184069807902e60614064804480f3093403c804500823afc201809480f3152409a83fd033e3afc0418edd00f101860798005004e02cc0308185026a20941bf8e8d039a0c5c2da8a8280c303cc002820d049a0064003804500c205cc064c085012a11c44894061800a009c059805306fe018404b819a815b0c7c2584061808a09340028019000e15242fd820d01e602cc1c18309062e3b7c18085b50586020c03080ad07d6280454140ad808a032405680ff0f8d01862a4806100f103ce00280f30166014c01391ff271a0a4431d811281670014013800501660dd402991ff019502ce15280190d8a02ca029c30100a604740df86c5245904760df80cb023a0b0c1ba919900a7014c1b0812a823b04ac1c680cb000a4dbc08e8091013a02ca095c053019606fc362839f05e2)))) (q (q (ReplayFast.packedGroup 6 0x3f4a038c135231201c40d08193013313340738050811b098c134944880e3064408c405b807a430a020c1211cce064c04c81190c9a01c441681a1026a01041bd92c7015e023470c91d90376016a057c12102321934038804106f2064c09a81110fbd023602081210326068408c864d00e22b04324818b035615d47338135011a02bc8c481e501ce0332057c0c1152a463a046c1210342026408c864d00e201041bd92c71cce064c4168649035604d4088853500b60efc95a846a80b706841f8901d201e05fa020c0710242046432681a10132044402081c9258e4a6a020c121023219242ba81a103260fc409a81110132020c06688df00a205140bb81ab234e434c32680711cce20b4325808d00820dfc94d901700b606942eb83b5236e40fc21880f51fc610e47d38eef0f0e40f481c82db09420762046c11125824f147d080c120de05aa038c121023219240d584c48067333c582402b826a012a00ec03300560074046404b809600d401981c502c9012e03c804b0242399a025c04b006600d407591ad01be10d406780070172026c42f907b01d200bc24d864b0346039408881230482034c10080d127b601c409e8197015d01c6088807102b602ba069c111235a00d406f801d006603ac21a80cf005600bc853809b20f602ec06940e5806a0a14025c01d005600bc019803501d646b406f8435019e429c00380b90136217c83d80bb0222126c0d182410096034e0e188668097044481980b9006641ec01a8007005e080467481431bfa01b46668cbd127900d6069804b01ca0aac00e802b005e429c01a80bb0222219a072c0e5009600cc015801d02a600142ad89c681cb039408888de81cb039404d8033003a00ac0258edf000e02e401781570276093c905915681a7035c06940e5a9820484069c035026a034c86b809b08c61332069c0d3005600bc00c40d3806a044402580b9298246b404d84cd01e20394216853500ca048c0cb8033003a00ac76f80b9017600bc94d8fa1288a0aac099404b81da03bc00380b901a601c402540d381da044407780052066001c05c802f005604f404480d281df03b404d871f043a5302076c0ed003a00cc0158ee502ae04ec12781110b0103b605c80070242035ca60809b009600bc0a180bb072e00cc01a907d00f233d442f8111001603dc666901b0309012e03a872a806b03cc01a404583720fd40254035805600bc00e8579029200d4102907f01f616a201ac111026a02ec019803501da0114210881f20f6130c30a814f030240ca022c111017205240228653006a03b494d802b005e00742bc800704a216a4261816919ea11ba022c033008903b605c803309c6011201ac033006a011683d81c2806b001c0ce8025017200bc022802b003a03b401a80938126068a076c4010181038680d902c807b143c28f814a800f044407780e70066072c04d907b003a070c266812107ae035c07680e11432061c0af8435039a093c01e8007050d073607380ed039a410c4cf41cd806600bc00e87bd019e01e20e5d4c1038b048410e871e8387052407987a08033048413540078032001a025c04b000d06e61988006816302c400340998132001a038c071000d06c6185800681130224003401f803e001a0d5ccc3000d046e08d8006834f10fc00341a1859e001a0cfc2d7000d06666628006832f4b3c0034195a956001a0c9d075000d06463478006831f136c00341878d32001a0bec693000d05d6348800682bf1a3400341578ce6001a0a8c671000d0526337800682331a7c00341158d36001a080c4dd000d03ee1d9906520f6026c75440b79afe05d203ac36d000d0186003800502ee01d40308077022a127405b87b90f2a0e1c07d869b02ee02847738e9102024eec08c81490e2e3e7c6d090eb220609e47b9411982ee02840a4826d1b4102de00381150ce20624002807500c2333c2a1853b039e1434289802502a2133c26d80b6822b00140c4806100ee0e1c9328ade811b24e42ad4061800e01d4030800502ee39f476a818f0292051c8038d8123263d1203ac061000a05dc03a8157037a26146678187200d01d6003811900c200140c4817700ea057c03b8ccf02a211c40c881451d4e26140c98e4503960ff47a9902d029a1a7408a808c82bf05dc804900702be146a03ac1770a1a144c0a88ccf00ea3d1a08cc00702ee0db405b4061800e05dc03086a1068207241cc836d015101860038189000a018408c817d02ee0d8c1c186a107322b742f7802682fb001c0bb836d0142075c00381730d4205dc2a187b90f4e345401381948233001c0bb80fb06c602da030c06101f7001c1b6817680c3018407d80b7800e00140c480a124ae277405b87b702321b1c82692d913e103ee003836302ed01861c18005031205f4050849700c203ec5528040832b0d8c1cc40fb8ca600949588af480c31a8428980611d263ba40a381491ea603ec6d1417d870600140c486a102ee05140be851300c23ba4786849725ad05f600386a106ca0e64a568f3503420674943929b0ca601040be819525ba025c51a4195800e434c0e691870ce2009426883bb1b8d06460c880068327296456e80770bdd06460bb818f86da02820c6c0ed0041062600281ee80ef0e1c56e4075800e0d8c1b680750a3601da0c3c00702ee1a748054185934a086ca2a89a882fb) (q (ReplayFast.packedGroup 6 0x4090809b038a001c0c791d505c2024612e80bb00a101c60008121045206cc170402b800204d40038005009a063c0388041149200ac0f740718002048408881350bce3ff40d88a190332154406189fd10f501360008135000a2cbc51e89e5005704340264001800e001401580710122063c09a800104362cdc5988221024900060388135000200ac0038091031e04a400281ef0a32024c1f390b6812700140059264800304d40388001007e00ac0038091031e001458d849508be2c9a048c005014200140f7809300e2024409a802b000a0094096811715cd024e0488071005619941c3818903ae00942e1409180020056270800680030004003810101450006003810100e21a840158001019e02e40bb809b000e04041f886a111aa032409a8215232624a44dc86a31af90006003810119d6418c00080039da23cfc0a38e768003026c0158007020233ac1f890e300e21a8406b8271050609f40048091000600046f38f1700a2005450c8f408007001c08090e31ba63aac028801514323b4a000c1770872051c0d4809b000e04041f880511cc639440008a1911be4e7400140919d923cdc0a38e6c80e3044403840898296118c0b1817680e301c40158007000a2d7c5778089014204040c78b2b07c22cea044c5470296001c002814501122cec04d8a1f16e2115c2b285f524ad022624e83e7023e0fc47644071805600140888b6680bb03c41834057822200140078fd6808300144f8402b8312044409a8005009a010435784570056271c4ef89dd13ea256433289ef070e1b52015c1350312010422b81771c3201343578005005606240208457026a01340bb81350079010609a8189009a044400289f1025a2c045248b71112219941c384010082112c04185ed27ea042c329812a8083001452489f1013a2c046a0805d07fa0104593404d800a118c0e081768083358c048403da3124aca015ca37245226648c48092804b04740894021800e0404231893502ed0036006814a8003438c000827d04e239445118008801f27d41c389dc801b12442f38cac800f001c088800d02ee04d470c80250a6a064c1f88005001e3f7c7f98021197e0f9c64340218a322cda007c007032600941f88135194e008463c4007822200340bb81351c32009429a80410326001c002802b001e086c79d8ff3007a14640f7403d80ae32da007c193004a0fc400780210079003e00681770326001c2f38ff7001e1c1c4d5403d8222001459d402b826a00340bb84630d5e00ac002803d032600941f88fdf07ce2c6a01ec111001a05dc09a8e19004a14d40c9821b007a00fc82b8c66807b04d4006817708c61abc015d2ff005611aa012c00503de009404d8193092a0134012803d026a01040c9800d02ee001c79d81d700ae01c44db4057a5120ea49cc4025804a015c0264025807a0444012814b026a01040068177000e3cec0eb89bd00e3465c0b74057804a003408880570296501c3e587c50f7e1f94312853e80af044404d8193026a00340bb850d052a501c2f087cb0f360f74832808f1bee08f42eb88d2804b064c006804d000a00940f7404d832604d401e800d02ee001c0888f3b08c64194219804d0262068c119402582a228142868513004a3bcc047404d82a20ac4235403d822204d400681770106001c79d83a51fa500861f38fde801b00140f78111026a001422b8b7108ae04d4010800d070e04b201bc2cb08ae32fc1c38bc4801b00140c98135001604440108193026a3f4c00691a720ca41e2006c399001a1d8201ac0cb0c2d00860cb8193006a00dc138800902ae00848ed806b04fa0a0c0208135065e112c08883f11f723da422783050c22083c0bd90a71c2211743f44037843e07ca010c0350326001404494a7004100d602081930896001c04d8333034e53041e98035043e00dc02691511fbd00de0c9844b00820ccc00381a7013653041e98035043e10d494b8fde806b012487189fe801707bc22b8b62800f04d48c4800b000e05140388193026a04440bb802101ce01ac0aa828304fa09c40048fb91ed23b3473980dd03da00dc1f8907d093a05441de86cb28063f4c8dd8034806f3b340bb8193026a04442278fdf234e1f7c21c8fd3201e173c7d54035873245dc6e580ad058200763de80c0801701c40c98135022200148c481770042039c4ba828304fa09c41a7937722ee469c2ec82c12451001e0388193026a001c04d81512312078c8fa817700160ccc00e8271004335dc1fa90651fbd007694f8111006e25d40108035003900de1aa834f062e2ea200ec1e3008206344ba8021050e015c1e9400b826a001c8c48177253e078c0c9809b093a072c12e91bf0222033c807800b1fa603340da84571305002e7828ecd201e453a003c193026a044400283f10172002c10a929f11aa001c05e81bf037a02240e5825d201e3fcc83c80fe800f4a7c0f180410326044400281e70f66507c05a800701c2022412e917d24120a1c9a180af236e03dc01b400b83c6001400591f50111002e00e8111245e02e40c983f1241200f4073800a807b48bc46a929f1a02060c0288a2f01c200f452a401d8172010409a8111000a078ca56801124120074067c8df2401007608894ad02ee007497f8935019a3c2c1bd40cd8376507c9a140b9826a4622057c1110732002e08893430016) (ReplayFast.packedGroup 6 0x5400dc171016100560008157000e000c002815d02c209a49bb83fb069e02ac1718e47033a277a006c001000e000c0a2832f001a35f47de8ffb1eda05747698e7908ce1c5c8758305001209c47fe400d801a001c0018001002a35e41438d61002e05641a48d2f074e35ba00bc007000604040a28d07036e0154168844900020cbc1f883d31ae212840938713121e074c668843301a90056006800102ae001c001810100d6005400d801d002e01ec001806d000e01ac0ae800102ae04d401083f1005209c4015817708c6386494a82e7070a09fc9028ee514c900ae015805f034a077c7dd402b80aa0164764402980024ddc22e85d6804300040ab8cef06aa39541a7401d802a0b0400dc07b0006001c0b0806b02ba027c00d8003000e05840358005146e265400e401b8002055c00d8201105e0f9418b89950129006e000815726ee0fec1a780ab287d0056001800d002a0b1c03f800700d60574000815702020f4c00d882f0566476c318401b8002055c0038101002f0c5c8e540158006001c0b081a3000a0afc4e3400d8002055c00380030202001409080b1280a0a240ae806b02c2094c2ba8353262a065478d810f1c8e005c4ca85c8801700144f64003826a00340bb80030ac60004002800b0022006c03e802d0102529c83e80b2801b000c2b18001000a118c35780108007001c0018135001a138400a84570d0a05da00fcf371e7a12847504015800e13840018135002a0f2c0444015802a04d400f83e70209007e00a800d0a32007c00384e1000604d400081570796022c0bb81d717be0c5c36b8fe111aa3cda00fc00709c2000c09a83cb0041003600384e10006007c0018135001a04840d84015800600540028b2e802b001459d821b026a04a400a802903ae00ac00f8611190617c43158f4117e2078c46a80e2803f00040908157000e007c9248317243500ae22b85e702ee462428b86171e8100a610d8135134a115c2f381770a2e185c0908ffc8007000c41c8001000a0042001c001000a000c49180108007000c00080050016006c008802d016a02f405f94a711c641f49d881e700a5006e00384e1000200140c1807d0021002e0008005047e0042001c001000a246c0084001826a001c0b88001000e000c0c7811100163a9ca1180568007001c001817d0002006c01b802902b24b1c0028121005600c4959802f1c3203e4a1e81070caa42c493789de805f0004003801b00560564001812100624acc01b800513da00040018121000e006c080803707e200a40bb917d028603140ac892f0222185c022802f00120014413853903dd00c6003801b02020f4a015c003024200ac0018121000e006c01781010052001414380871a8d00ae0038001003604044df8030800700bc01480390a2e00ac147800300b900ae0008007003600e470c802b028500e601b83f10052128a01bc02f000e006c08080010292040c07981112446169c2d48557267200c68be8142805f00bc079801b005200c407c9223094500c60008007003600bc0a48101020e042432a854f22f900be000801b00520fc40188037028600bc12e8517094500de0038101018a072c12e40318002001c00d8101024200c40a180c529820972018c121000e006c015c10122f9006e000813f0062006c0178141018a04440fb8a150c0100a600c81110002001c0ae8ea712ea438c0cd800b00ad00660b88006801707240548398800708a46848121142d00060148019093a000409a80070006040c12a82630016118c70c86850d5e00e4270400b8002006424e8003001646540148103299a49ac11487008017000409080030052006424e8a670205000e0008029045e00640908135000e000c0a2802b04ea098c83880a7007e145c0bb8049001200dc21d800a807f000c015806d000e0004014822f20e2098c13a8145045200640908009007e05dc01b843b0092002e00583e71fae3b2468882d903b9002e09a800500150126014802b04c6000409a8121022200148d38dcd001500de00c849d00020484088803721a63fe201bc001005200ac1318019093a04840888135009200d46e680371fad012600081211ff100fe09a8111000a3864885861724d648a2015c001024200fc2518001005208a409081350055000e00080290452048409a8003007e128c015c517005500fe05380188007006424e800709c200a40008121026a521c1e58003004100a600081211a12399c170802901224752014c0010242342473382e1026a01b42358111026a00140bb802916aa115c5b84029800e000468481211cce0b842ba80490c9204d4a02810123e61abc087817323460064088804d021a023401f828921361e4c3ae805b00524892026c00102424924380403f807e284422f8a12805701742f440198002048400c8d09029204d4015809b079643a40108ed11cee098c11a402b800200646848121029204d40038005005643a4270825504c617140bb84631c321abc01cd08b02cd00ae00081210a9e342410e818b029204d40028073078e1abc05b40198002006410d8093045200145224019805601340008121022204d40038005013605440c781c501120f1c3578019003601c4049806f015a410c3b0825f03d21e8c94f85170072019c2bb40ad82220a3c4a6907d1b9901be088806f04c641f450c8dcc8127))) (q (ReplayFast.packedGroup 5 0x5601e846280272a940524011801a04d4005801100a2012ca5385588023026c001800d00164c3c009801119ea0054088800d0136005c07080f700f1005e04d8111001a1a0403c40158136488a008c015013600340008011026a118c91186af0f424bfa00ac09b00060034005930f002600040888135099a112c0418e1908c614d4216879d00ca096480880f702e606d498d81848027000409a800d013600240059189013100060c38000802305d4000400981e60024006c1150001002600080750292078c8fa929f001204d4088800d25f2126c08d8097013a334c01d82512881003600480b9001a004c1e9400d8026078c04e8d41076a05b4123400b80ea0002004c13523120014817800908ae2902004c1351491001e575838716e1000e09d80018222000400180090016002400181350002095c07994bd051a1d0c003834f0a5a3c5418d8dbf0e9e40cc1ce931f14d6474405e83bb19ad001e000800304ae00340798009051a52f409a8007002200548a191c9068a155c15b8eed097a05e2008c001000a02f409c819f002100560008157000e0d3c1a8802325d241ca006c001000e272c25983fa801703cc05840098006001c004824502ba0584000825701e614b40ce93a91e2a363c6df4009826a465c09a804102ee001422b89e88007001c0028003031e04d4005800921c6011ca4380eb02ee068c020845703dd0026004800c80170024005800d803235ea005c0070006063c00691d5000e000c0c790e30242464c0d1800b026a010400289eb03de29b422b8294801b09a40038003031e438c00281ae80134194001800d07ea05dc00a8017029a00240038001011610cc2168e37097204e409b81a3011e39bc73a94451a99005e004800702e23cfa00ac003000e063c051400d800e05c47f14009800e063c000842f2251000e000800700060024031801a8013000c0048135006a00040ab8135266611ac0bb823f0196051406388d521a604bc0e383ef06a60c6c006806b0c620ed407e400d80020cbc6be8d2f1ade341c68d843d01b60b7430c4009800204d4003800302020024308800d016204848d386170fbe41ac12982872982008c02783ac801b000409a8003000e05740068271234e0d3a006c003000e05740068001026a00541298616802b04d48358288801b000409a91a7052d00260008135000e000c197800d002a057413e826302c201b400483f108d637340bb821b0686007c03482db01b607440d681a91d9d00560068001000602c46bc8d7d0242099413b8d61002e000400482cd1afa35e42248007065e056469780d9035a07441f88042801b00040038003001a) (q (ReplayFast.packedGroup 2 0x240018145001e115c2a187b9070600cc00b87a5002500360eb81ee801300441978145022207bc00681cf0012033c8c4801516e202145b18a27004a2c040de8984802b115c805400d83de075c0068f58802304440018aeb15de277451a801103de115c00a8060802f004403b8b2a8027042c01386530025) (ReplayFast.packedGroup 0 0x26a000400580050142001408880090006001c00681ef0222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40646 : (runProg 6 (evenMask 217) (s40646,get4 s40646 0) p40646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h98 h100 h103 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s40646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7780 u52 52),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4970 u14 14) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,(R (R Z5570 u29 29) u112 112),Z1877,Z1877⟩,⟨Z2853,(R Z6978 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4292 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5262 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2117 121),Z5810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3069,(R Z7152 u74 74),Z3069,Z3069⟩⟩,⟨⟨(R u1 Z402 1),Z4642,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R (R Z5337 u26 26) u29 29),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,Z6750,Z2339,Z2339⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z631,Z4807,Z631,Z631⟩,⟨(R Z1499 u125 125),(R Z5427 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2635 u52 52),Z6851,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7588 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3963,(R Z7832 u52 52),(R u65 Z24 65)⟩,⟨Z897,(R (R Z5037 u14 14) u112 112),Z897,Z897⟩,⟨Z1928,Z5713,Z1928,Z1928⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7024,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z295,Z4334,Z295,Z295⟩,⟨Z1054,(R Z5280 u22 22),Z1054,Z1054⟩,⟨Z2207,(R Z5839 u112 112),Z2207,Z2207⟩,⟨Z3211,(R Z7192 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z514,Z4691,Z514,Z514⟩,⟨Z1282,(R Z5376 u26 26),Z1282,Z1282⟩,⟨Z2423,(R Z6775 u44 44),Z2423,Z2423⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4868,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1605,Z5475,Z1605,Z1605⟩,⟨Z2659,(R Z6874 u44 44),Z2659,Z2659⟩,⟨Z3719,Z7624,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R (R Z5201 u22 22) u26 26) u112 112),Z935,Z935⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R (R Z7051 u52 52) u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4518,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5296 u22 22) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨(R Z3263 u125 125),Z7243,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z544,(R Z4746 u14 14),Z544,Z544⟩,⟨Z1373,(R Z5392 u26 26),Z1373,Z1373⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6796 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3501,(R Z7452 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z740 71),Z4899,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R (R Z6891 u28 28) u74 74),Z2719,Z2719⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4235 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R Z5221 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2072,Z5779,Z2072,Z2072⟩,⟨(R u57 Z3029 57),(R Z7106 u74 74),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4599,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5319 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6732 u74 74),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨Z590,(R Z4783 u22 22),Z590,Z590⟩,⟨(R u84 Z1428 84),(R Z5408 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2556,(R Z6829 u28 28),Z2556,Z2556⟩,⟨Z3613,Z7517,Z3613,Z3613⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4941 u14 14) u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1768 36),(R Z5541 u29 29),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2825,Z6931,Z2825,Z2825⟩,⟨Z3825,(R Z7751 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7788,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4975 u14 14) u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1896,(R Z5574 u29 29),Z1896,Z1896⟩,⟨Z2862,(R Z6992 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R Z270 u22 22),(R Z4299 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1018 84),(R Z5267 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7156 u52 52) u74 74),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4658 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5364 u26 26),Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),Z6757,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3415,(R Z7366 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z638,(R Z4820 u29 29),Z638,Z638⟩,⟨Z1590,Z5458,Z1590,Z1590⟩,⟨Z2643,Z6855,Z2643,Z2643⟩,⟨Z3675,(R (R Z7593 u28 28) u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R Z7837 u44 44),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z5041 u14 14) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5722,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u128 Z2909 128),Z7028,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4355,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R Z5284 u22 22),Z1064,Z1064⟩,⟨(R Z2212 u44 44),(R Z5845 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7200 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4706,Z519,Z519⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5380 u26 26),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2440,Z6779,Z2440,Z2440⟩,⟨Z3469,(R Z7434 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z4875,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5479,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2663,(R (R Z6879 u44 44) u52 52),Z2663,Z2663⟩,⟨Z3737,(R Z7630 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4065 u14 14) u29 29),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z942 u20 20),(R (R Z5205 u22 22) u26 26),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),Z5752,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z7075 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4539,Z334,Z334⟩,⟨Z1129,(R Z5300 u22 22),Z1129,Z1129⟩,⟨Z2235,(R Z6713 u74 74),Z2235,Z2235⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7250 u28 28),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z548,(R Z4750 u14 14),Z548,Z548⟩,⟨Z1384,(R Z5396 u26 26),Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7470 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4922 u14 14) u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1746 98),Z5503,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6896 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,(R Z7723 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4259 u26 26) u29 29),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5227 u22 22) u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5783,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3033 57),(R (R Z7126 u52 52) u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4610,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5323 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6737 u74 74),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3355,Z7284,Z3355,Z3355⟩⟩,⟨⟨(R Z594 u74 74),(R Z4789 u26 26),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u84 Z1435 84),(R Z5412 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z6836,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3644,(R (R Z7527 u28 28) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R (R Z4945 u14 14) u26 26) u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1791,(R Z5549 u29 29),Z1791,Z1791⟩,⟨Z2831,Z6941,Z2831,Z2831⟩,⟨Z3829,(R (R Z7755 u28 28) u44 44),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R Z7792 u44 44) u52 52),(R u1 Z16 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5016 u14 14),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1905,(R Z5579 u29 29),Z1905,Z1905⟩,⟨(R Z2872 u103 103),(R (R Z6997 u28 28) u44 44),(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z287,(R Z4304 u26 26),Z287,Z287⟩,⟨(R u84 Z1022 84),(R Z5271 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2136,(R Z5821 u112 112),Z2136,Z2136⟩,⟨(R u128 Z3104 128),(R (R Z7163 u44 44) u74 74),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4663 u112 112),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u121 Z1268 121),(R Z5368 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2403,Z6761,Z2403,Z2403⟩,⟨Z3424,(R Z7392 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z647,(R Z4852 u112 112),Z647,Z647⟩,⟨Z1595,Z5464,Z1595,Z1595⟩,⟨Z2647,Z6866,Z2647,Z2647⟩,⟨Z3696,(R Z7601 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R Z7845 u44 44),(R u65 Z32 65)⟩,⟨Z907,(R Z5047 u14 14),Z907,Z907⟩,⟨(R u98 Z1957 98),(R Z5734 u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u128 Z2913 128),(R (R Z7032 u44 44) u52 52),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4387 u29 29),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1073,(R Z5288 u22 22),Z1073,Z1073⟩,⟨Z2217,(R Z5850 u112 112),Z2217,Z2217⟩,⟨(R u128 Z3244 128),(R Z7211 u44 44),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z529,Z4726,Z529,Z529⟩,⟨Z1355,(R Z5384 u26 26),Z1355,Z1355⟩,⟨(R (R Z2449 u103 103) u112 112),Z6784,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3475,(R Z7440 u44 44),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z719 7),(R Z4886 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5488 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2694,(R Z6883 u52 52),Z2694,Z2694⟩,⟨Z3754,(R Z7676 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z88,(R Z4107 u14 14),Z88,Z88⟩,⟨(R u84 Z947 84),(R Z5211 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z2041 36),Z5757,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2962 121),(R (R Z7085 u28 28) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4567,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5308 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2239,(R Z6721 u28 28),Z2239,Z2239⟩,⟨Z3325,(R (R Z7255 u28 28) u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4774 u22 22),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1389,(R (R Z5400 u26 26) u112 112),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z6813,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z7479 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z765,(R (R (R Z4930 u14 14) u22 22) u112 112),Z765,Z765⟩,⟨(R u98 Z1758 98),(R Z5532 u29 29),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2758,(R Z6900 u74 74),Z2758,Z2758⟩,⟨Z3801,(R Z7736 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z194,(R Z4275 u26 26),Z194,Z194⟩,⟨(R u84 Z1006 84),(R (R Z5231 u22 22) u29 29),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u57 Z2089 57),Z5791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R (R Z7132 u28 28) u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4619,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5329 u26 26) u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6742 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,(R Z7289 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z598 u74 74),(R Z4793 u26 26),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1484,(R Z5416 u26 26),Z1484,Z1484⟩,⟨(R u98 Z2596 98),(R Z6841 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3651,(R Z7548 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4949 u14 14) u26 26),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5556 u29 29),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2836,(R Z6955 u44 44),Z2836,Z2836⟩,⟨Z3835,(R (R Z7761 u28 28) u52 52),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3895,(R Z7823 u44 44),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z5024 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1921 u103 103),(R Z5583 u29 29),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2877 u103 103),Z7004,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨Z291,(R Z4311 u26 26),Z291,Z291⟩,⟨(R Z1049 u29 29),(R Z5275 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u98 Z2164 98),Z5833,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u128 Z3115 128),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z497,Z4674,Z497,Z497⟩,⟨(R u121 Z1276 121),(R Z5372 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,Z6766,Z2407,Z2407⟩,⟨Z3430,Z7404,Z3430,Z3430⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R Z1601 u96 96),Z5469,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2655,(R Z6870 u44 44),Z2655,Z2655⟩,⟨Z3712,(R Z7616 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R (R Z7849 u44 44) u52 52),(R u1 Z36 1)⟩,⟨Z915,(R (R Z5197 u22 22) u26 26),Z915,Z915⟩,⟨(R u7 Z1984 7),Z5738,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2923,(R Z7046 u74 74),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z320 71),(R Z4407 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z5292 u22 22) u112 112),Z1105,Z1105⟩,⟨Z2222,Z5857,Z2222,Z2222⟩,⟨Z3254,Z7222,Z3254,Z3254⟩⟩,⟨⟨Z538,(R (R Z4737 u14 14) u29 29),Z538,Z538⟩,⟨(R Z1364 u28 28),(R Z5388 u26 26),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R Z6789 u44 44),Z2463,Z2463⟩,⟨Z3493,(R Z7448 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z725 7),Z4890,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5492 u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u84 Z2705 84),(R Z6887 u74 74),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3759,(R (R Z7693 u28 28) u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4213 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R (R Z5215 u22 22) u112 112),Z958,Z958⟩,⟨(R u36 Z2048 36),(R Z5770 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),(R (R Z7097 u28 28) u74 74),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4587,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R Z5313 u26 26) u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2272,(R Z6727 u44 44),Z2272,Z2272⟩,⟨Z3333,(R Z7263 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z579,(R Z4779 u22 22),Z579,Z579⟩,⟨Z1393,(R Z5404 u26 26),Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3560,(R (R Z7484 u44 44) u52 52),Z3560,Z3560⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4934 u14 14) u22 22),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5536 u29 29),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6913 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3808,(R Z7740 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4284 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5258 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2097 57),(R Z5799 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3057 121),(R (R Z7136 u28 28) u74 74),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5333 u26 26) u29 29) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2321 u61 61),(R (R Z6746 u52 52) u74 74),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z625 u29 29),(R Z4797 u26 26),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5423 u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩,⟨Z3661,(R Z7568 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R Z4961 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R Z5564 u29 29),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52)⟩,⟨Z2849,(R Z6969 u52 52),Z2849,Z2849⟩,⟨Z3858,(R (R Z7766 u28 28) u52 52),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7781,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4972 u14 14) u29 29) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R (R Z5571 u29 29) u112 112),Z1879,Z1879⟩,⟨Z2855,Z6981,Z2855,Z2855⟩⟩,⟨⟨Z247,(R Z4295 u26 26),Z247,Z247⟩,⟨(R u84 Z1015 84),(R Z5264 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2119 121),Z5811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7153 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),Z4647,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1224,(R (R Z5338 u26 26) u29 29),Z1224,Z1224⟩,⟨(R (R Z2342 u110 110) u125 125),Z6751,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,(R Z7357 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z632,Z4810,Z632,Z632⟩,⟨Z1553,(R Z5429 u29 29),Z1553,Z1553⟩,⟨(R Z2637 u52 52),(R Z6852 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3671,(R Z7590 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3974 u14 14),(R Z7833 u44 44),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5038 u14 14) u112 112),Z899,Z899⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5718 u112 112),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7025 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z296,(R Z4342 u112 112),Z296,Z296⟩,⟨Z1056,(R Z5281 u22 22),Z1056,Z1056⟩,⟨Z2208,(R Z5842 u112 112),Z2208,Z2208⟩,⟨Z3231,Z7195,Z3231,Z3231⟩⟩,⟨⟨Z515,Z4692,Z515,Z515⟩,⟨Z1316,(R Z5377 u26 26),Z1316,Z1316⟩,⟨Z2426,Z6776,Z2426,Z2426⟩,⟨Z3446,Z7416,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4869 u112 112),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5476,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2660,Z6875,Z2660,Z2660⟩,⟨Z3722,(R Z7625 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4058 u14 14) u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z5202 u22 22) u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z5749,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R (R Z7058 u28 28) u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5297 u22 22) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2230,Z5869,Z2230,Z2230⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7244 u44 44),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z545,(R Z4747 u14 14),Z545,Z545⟩,⟨Z1375,(R Z5393 u26 26),Z1375,Z1375⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6802 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3503,Z7454,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4901,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2731,(R Z6892 u74 74),Z2731,Z2731⟩,⟨Z3775,(R Z7714 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4239 u22 22),Z141,Z141⟩,⟨(R u84 Z999 84),(R (R Z5224 u22 22) u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z5780,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z3030 57),(R (R Z7118 u28 28) u74 74),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4600,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5320 u26 26) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2291 u112 112),(R Z6733 u74 74),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3351,(R Z7276 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z591,(R Z4784 u26 26),Z591,Z591⟩,⟨(R u84 Z1429 84),(R Z5409 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,⟨Z3616,(R Z7518 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z4942 u14 14) u26 26),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u36 Z1770 36),(R Z5545 u29 29),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2826,Z6933,Z2826,Z2826⟩,⟨Z3826,(R (R Z7752 u28 28) u52 52),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7789 u52 52),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4977 u14 14) u29 29),Z859,Z859⟩,⟨Z1897,(R Z5575 u29 29),Z1897,Z1897⟩,⟨Z2864,(R Z6994 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4300 u26 26),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1019 84),(R Z5268 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2126 121),(R Z5817 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7157 u74 74),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5365 u26 26),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2347 u125 125),Z6758,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,(R Z7388 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z641,(R Z4822 u29 29),Z641,Z641⟩,⟨Z1591,Z5459,Z1591,Z1591⟩,⟨Z2644,Z6863,Z2644,Z2644⟩,⟨Z3677,(R Z7594 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u29 29),(R (R Z7838 u44 44) u52 52),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R Z5042 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5725 u112 112),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2910,(R Z7029 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z308 7),Z4358,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R (R Z5285 u22 22) u112 112),Z1067,Z1067⟩,⟨(R Z2213 u44 44),(R Z5846 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7205 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4711,Z522,Z522⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5381 u26 26),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2443,Z6780,Z2443,Z2443⟩,⟨Z3470,Z7435,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4876 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5480,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2664,(R Z6880 u44 44),Z2664,Z2664⟩,⟨Z3738,(R (R Z7648 u28 28) u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4067 u14 14) u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5206 u22 22) u26 26),Z943,Z943⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7077 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4542,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5301 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2236,Z6716,Z2236,Z2236⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z551,(R (R Z4768 u22 22) u26 26),Z551,Z551⟩,⟨Z1386,(R (R Z5397 u26 26) u112 112),Z1386,Z1386⟩,⟨(R u57 Z2515 57),Z6809,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,Z7471,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1755 98),Z5505,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6897 u44 44) u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,(R Z7725 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4270 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),(R (R (R Z5228 u22 22) u29 29) u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),Z5785,(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z3034 57),(R (R Z7128 u28 28) u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4611,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5324 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R (R Z6738 u28 28) u74 74),Z2295,Z2295⟩,⟨Z3357,(R Z7285 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z595 u74 74),(R Z4790 u26 26),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1436,(R Z5413 u26 26),Z1436,Z1436⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6837 u52 52),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3645,(R (R Z7529 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R Z4946 u14 14) u26 26),Z811,Z811⟩,⟨Z1805,(R Z5553 u29 29),Z1805,Z1805⟩,⟨Z2832,(R Z6942 u44 44),Z2832,Z2832⟩,⟨Z3830,(R (R Z7757 u28 28) u52 52),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z7793 u44 44),(R u1 Z17 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5018 u14 14),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1914,(R Z5580 u29 29),Z1914,Z1914⟩,⟨(R Z2874 u103 103),(R Z6998 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z288,(R Z4306 u26 26),Z288,Z288⟩,⟨Z1023,(R Z5272 u22 22),Z1023,Z1023⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z5828,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3105,(R Z7164 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z462 u14 14),(R Z4666 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5369 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,(R Z6762 u52 52),Z2404,Z2404⟩,⟨Z3425,(R (R Z7393 u44 44) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z649,Z4856,Z649,Z649⟩,⟨Z1597,(R Z5466 u112 112),Z1597,Z1597⟩,⟨Z2649,(R Z6867 u52 52),Z2649,Z2649⟩,⟨Z3707,(R Z7603 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4018,(R Z7846 u52 52),(R u65 Z33 65)⟩,⟨Z908,(R Z5050 u14 14),Z908,Z908⟩,⟨(R u98 Z1963 98),(R Z5735 u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2914,(R Z7034 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),(R Z4391 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1074,(R Z5289 u22 22),Z1074,Z1074⟩,⟨Z2219,(R Z5851 u112 112),Z2219,Z2219⟩,⟨(R u128 Z3245 128),(R Z7213 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z531,Z4727,Z531,Z531⟩,⟨Z1358,(R Z5385 u26 26),Z1358,Z1358⟩,⟨(R (R Z2451 u103 103) u112 112),Z6786,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3488,(R Z7442 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z4887 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5489 u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u84 Z2696 84),(R Z6884 u74 74),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3756,(R (R Z7683 u44 44) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4111 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z5212 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2042 36),Z5758,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2963 121),(R Z7088 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4570,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5309 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2240,Z6724,Z2240,Z2240⟩,⟨Z3326,(R Z7256 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4775 u22 22),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5401 u26 26) u112 112),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R Z6814 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7480,Z3546,Z3546⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4931 u14 14) u22 22),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z5533 u29 29),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2761,(R Z6907 u28 28),Z2761,Z2761⟩,⟨Z3803,(R (R Z7737 u28 28) u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4279 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5232 u22 22) u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2091 57),Z5793,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,(R Z4622 u112 112),Z386,Z386⟩,⟨Z1182,(R (R Z5330 u26 26) u29 29),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6743 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,(R Z7292 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4794 u26 26),Z599,Z599⟩,⟨Z1485,(R Z5417 u26 26),Z1485,Z1485⟩,⟨(R u98 Z2602 98),(R Z6842 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3653,(R Z7557 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4950 u14 14) u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u103 103),(R Z5557 u29 29),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2838,Z6959,Z2838,Z2838⟩,⟨Z3837,(R (R Z7763 u28 28) u44 44),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R Z7827 u44 44),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5026 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1922,(R Z5584 u29 29),Z1922,Z1922⟩,⟨Z2878,Z7016,Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4312 u26 26),Z292,Z292⟩,⟨Z1050,(R Z5276 u22 22),Z1050,Z1050⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5836,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u128 Z3116 128),(R (R Z7170 u52 52) u74 74),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z499,Z4676,Z499,Z499⟩,⟨(R u121 Z1277 121),(R Z5373 u26 26),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,(R Z6769 u28 28),Z2409,Z2409⟩,⟨Z3437,Z7406,Z3437,Z3437⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4864,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1602 u96 96),Z5470,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2656,Z6871,Z2656,Z2656⟩,⟨Z3713,Z7618,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R Z7850 u44 44),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5198 u22 22) u26 26),Z917,Z917⟩,⟨(R u7 Z1986 7),Z5739,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 Z2924 128),(R Z7048 u74 74),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4411 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5293 u22 22) u112 112),Z1108,Z1108⟩,⟨Z2223,Z5864,Z2223,Z2223⟩,⟨Z3255,(R Z7223 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z540,(R Z4740 u14 14),Z540,Z540⟩,⟨Z1369,(R Z5389 u26 26),Z1369,Z1369⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6790,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3495,(R (R Z7449 u28 28) u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z733 71),Z4892,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2707 84),(R Z6888 u74 74),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3760,(R (R Z7695 u28 28) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4226 u22 22) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5216 u22 22),Z961,Z961⟩,⟨(R u36 Z2049 36),Z5774,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3020 57),(R Z7100 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4594 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5316 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2278,Z6728,Z2278,Z2278⟩,⟨Z3335,Z7272,Z3335,Z3335⟩⟩,⟨⟨Z580,(R Z4780 u22 22),Z580,Z580⟩,⟨(R u84 Z1422 84),(R Z5405 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z6822,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7491 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4935 u14 14) u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5537 u29 29),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6920,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3820,(R Z7748 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4286 u26 26) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1011 84),(R Z5259 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u57 Z2099 57),(R Z5800 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),(R Z7138 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4635,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1212,(R (R Z5334 u26 26) u29 29),Z1212,Z1212⟩,⟨Z2332,(R Z6747 u74 74),Z2332,Z2332⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩,⟨⟨Z626,(R Z4798 u26 26),Z626,Z626⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5424 u29 29) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2632,(R (R Z6846 u28 28) u52 52),Z2632,Z2632⟩,⟨Z3663,(R Z7574 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R Z4962 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R Z5566 u29 29) u112 112),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,⟨Z2850,(R Z6972 u28 28),Z2850,Z2850⟩,⟨Z3859,(R Z7767 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7783 u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4973 u14 14) u29 29),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z5572 u29 29),Z1893,Z1893⟩,⟨Z2856,(R Z6982 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4297 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1016 84),(R Z5265 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u121 Z2121 121),Z5814,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7154 u44 44) u74 74),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4650 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R (R Z5339 u26 26) u29 29),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6753,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3412,(R (R Z7358 u28 28) u44 44),Z3412,Z3412⟩⟩,⟨⟨Z635,(R Z4817 u29 29),Z635,Z635⟩,⟨(R u32 Z1558 32),(R Z5430 u29 29),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2640,Z6853,Z2640,Z2640⟩,⟨Z3672,(R Z7591 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3982 u22 22),Z7834,(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R Z5039 u14 14) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1947 u34 34) u54 54),Z5719,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7026,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4343 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z5282 u22 22),Z1058,Z1058⟩,⟨Z2209,(R Z5843 u112 112),Z2209,Z2209⟩,⟨(R (R Z3232 u61 61) u64 64),Z7197,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4698,Z517,Z517⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5378 u26 26),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2427,(R Z6777 u52 52),Z2427,Z2427⟩,⟨Z3447,Z7418,Z3447,Z3447⟩⟩,⟨⟨Z705,Z4873,Z705,Z705⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5477,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2661,(R Z6876 u52 52),Z2661,Z2661⟩,⟨Z3733,(R Z7627 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4059 u14 14) u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R Z5203 u22 22) u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z5750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z7061 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4526 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5298 u22 22),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2233,Z5871,Z2233,Z2233⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7246 u52 52),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z546,(R Z4748 u14 14),Z546,Z546⟩,⟨Z1379,(R Z5394 u26 26),Z1379,Z1379⟩,⟨Z2507,(R Z6804 u52 52),Z2507,Z2507⟩,⟨Z3505,Z7456,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4903,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1743 98),Z5500,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2735,(R Z6894 u74 74),Z2735,Z2735⟩,⟨Z3776,(R Z7716 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4246 u22 22),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z1000 84),(R (R Z5225 u22 22) u29 29),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z5781,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u57 Z3031 57),(R Z7121 u74 74),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4602,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5321 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2292 u100 100),(R Z6734 u74 74),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩,⟨⟨Z592,(R (R Z4785 u26 26) u29 29),Z592,Z592⟩,⟨Z1430,(R Z5410 u26 26),Z1430,Z1430⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z6834,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4943 u14 14) u26 26),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u36 Z1771 36),(R Z5547 u29 29),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2827,Z6935,Z2827,Z2827⟩,⟨Z3827,(R Z7753 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z7790,(R u1 Z14 1)⟩,⟨Z864,(R (R Z4978 u14 14) u29 29),Z864,Z864⟩,⟨Z1902,(R Z5576 u29 29),Z1902,Z1902⟩,⟨Z2866,(R Z6995 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z285,(R Z4302 u26 26),Z285,Z285⟩,⟨(R u84 Z1020 84),(R Z5269 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2128 121),(R Z5818 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3102 128),(R Z7158 u74 74),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4661 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5366 u26 26) u112 112),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,⟨Z3418,Z7389,Z3418,Z3418⟩⟩,⟨⟨Z644,(R Z4824 u29 29),Z644,Z644⟩,⟨Z1592,Z5460,Z1592,Z1592⟩,⟨Z2645,Z6864,Z2645,Z2645⟩,⟨Z3689,(R (R Z7595 u28 28) u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4006,(R Z7843 u44 44),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R Z5044 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1951 98),Z5729,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2911,Z7030,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z314 7),Z4359,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R Z5286 u22 22),Z1070,Z1070⟩,⟨(R Z2214 u44 44),(R Z5847 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z3242 128),Z7208,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z523,Z4719,Z523,Z523⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5382 u26 26),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2446,Z6782,Z2446,Z2446⟩,⟨Z3471,Z7437,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4881,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5481 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6881 u52 52),Z2665,Z2665⟩,⟨Z3739,(R (R Z7650 u28 28) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4094 u14 14) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z944 84),(R (R Z5207 u22 22) u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z2035 36),Z5755,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2957 121),(R (R Z7078 u44 44) u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4543,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5302 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2237,Z6718,Z2237,Z2237⟩,⟨Z3319,(R (R Z7253 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨Z557,(R (R Z4770 u22 22) u29 29),Z557,Z557⟩,⟨Z1387,(R (R Z5398 u26 26) u112 112),Z1387,Z1387⟩,⟨(R u57 Z2518 57),Z6811,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7472 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4927 u14 14) u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1756 98),Z5506,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6898 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3787,(R (R Z7728 u44 44) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4271 u26 26),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),(R (R Z5229 u22 22) u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨(R u121 Z3045 121),(R (R Z7130 u28 28) u74 74),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4614,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5325 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2306,(R Z6739 u74 74),Z2306,Z2306⟩,⟨Z3372,(R Z7287 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R Z596 u74 74),(R Z4791 u26 26),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u84 Z1440 84),(R Z5414 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6838,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7530 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4947 u14 14) u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5554 u29 29),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2833,(R Z6944 u52 52),Z2833,Z2833⟩,⟨Z3831,(R (R Z7759 u28 28) u44 44),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R Z7796 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5022 u14 14) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1919 u103 103),(R Z5581 u29 29),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2875 u103 103),(R (R Z6999 u28 28) u52 52),(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨Z289,(R Z4307 u26 26),Z289,Z289⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5273 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5831,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3107,(R (R Z7165 u52 52) u74 74),Z3107,Z3107⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4670 u112 112),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u121 Z1271 121),(R Z5370 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2405,Z6763,Z2405,Z2405⟩,⟨Z3427,Z7400,Z3427,Z3427⟩⟩,⟨⟨Z650,Z4857,Z650,Z650⟩,⟨Z1598,Z5467,Z1598,Z1598⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u112 112),Z7847,(R u65 Z34 65)⟩,⟨Z909,(R (R Z5193 u22 22) u26 26),Z909,Z909⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5736 u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z2921 128),Z7035,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4399 u29 29),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1075,(R Z5290 u22 22),Z1075,Z1075⟩,⟨Z2220,(R Z5852 u112 112),Z2220,Z2220⟩,⟨(R u128 Z3246 128),(R Z7217 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z532,(R (R Z4734 u14 14) u22 22),Z532,Z532⟩,⟨Z1361,(R Z5386 u26 26),Z1361,Z1361⟩,⟨(R (R Z2452 u103 103) u112 112),Z6787,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3489,(R Z7444 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4888 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5490 u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u84 Z2699 84),(R Z6885 u74 74),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3757,(R Z7690 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4191 u22 22) u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z5213 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7090 u74 74),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4578,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5311 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,Z6725,Z2241,Z2241⟩,⟨Z3327,Z7260,Z3327,Z3327⟩⟩,⟨⟨Z577,(R Z4776 u22 22),Z577,Z577⟩,⟨Z1391,(R (R Z5402 u26 26) u112 112),Z1391,Z1391⟩,⟨(R u121 Z2542 121),Z6815,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7481 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z776,(R (R Z4932 u14 14) u22 22),Z776,Z776⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5534 u29 29),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2764,Z6911,Z2764,Z2764⟩,⟨Z3805,(R Z7738 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4282 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5233 u22 22) u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2093 57),Z5794,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3055 121),(R (R Z7134 u28 28) u74 74),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,(R Z4623 u112 112),Z387,Z387⟩,⟨(R u32 Z1191 32),(R (R Z5331 u26 26) u29 29),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6744 u44 44) u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4795 u26 26),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1487,(R Z5421 u29 29),Z1487,Z1487⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6843 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3656,(R Z7559 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4951 u14 14) u26 26),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1825 36),(R Z5558 u29 29),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2839,(R Z6961 u28 28),Z2839,Z2839⟩,⟨Z3840,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R (R Z7828 u44 44) u52 52),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z5028 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1923 u103 103),(R Z5586 u29 29),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2888,(R Z7018 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z293,Z4327,Z293,Z293⟩,⟨Z1051,(R Z5277 u22 22),Z1051,Z1051⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨Z3117,(R (R Z7172 u52 52) u74 74),Z3117,Z3117⟩⟩,⟨⟨Z500,Z4679,Z500,Z500⟩,⟨(R u121 Z1279 121),(R Z5374 u26 26),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,Z6772,Z2411,Z2411⟩,⟨Z3441,(R Z7407 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4865,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R Z1603 u96 96),Z5472,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2657,(R Z6872 u52 52),Z2657,Z2657⟩,⟨Z3716,(R Z7621 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R (R Z7851 u44 44) u52 52),(R u1 Z38 1)⟩,⟨Z928,(R (R Z5199 u22 22) u26 26),Z928,Z928⟩,⟨(R u7 Z1987 7),Z5740,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2927 u118 118),(R (R Z7049 u44 44) u74 74),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5294 u22 22) u112 112),Z1114,Z1114⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨Z3256,(R Z7225 u52 52),Z3256,Z3256⟩⟩,⟨⟨Z541,(R Z4742 u14 14),Z541,Z541⟩,⟨Z1370,(R (R Z5390 u26 26) u112 112),Z1370,Z1370⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6791 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3498,(R Z7450 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),Z4893,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5495,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2710 84),(R Z6889 u74 74),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3761,(R Z7696 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4230 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z5218 u22 22),Z969,Z969⟩,⟨Z2050,Z5775,Z2050,Z2050⟩,⟨(R u57 Z3021 57),(R Z7102 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4595 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5317 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2284,(R Z6729 u52 52),Z2284,Z2284⟩,⟨Z3337,Z7273,Z3337,Z3337⟩⟩,⟨⟨Z581,(R Z4781 u22 22),Z581,Z581⟩,⟨Z1423,(R Z5406 u26 26),Z1423,Z1423⟩,⟨(R u121 Z2550 121),(R Z6825 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7497 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z785,(R (R Z4937 u14 14) u26 26),Z785,Z785⟩,⟨Z1765,(R Z5538 u29 29),Z1765,Z1765⟩,⟨(R (R Z2770 u118 118) u125 125),Z6926,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3823,(R Z7749 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4288 u26 26) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5260 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2112 121),Z5803,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7140 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4638,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R (R Z5335 u26 26) u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2334,Z6748,Z2334,Z2334⟩,⟨Z3385,Z7340,Z3385,Z3385⟩⟩,⟨⟨Z628,(R Z4799 u29 29),Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5425 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2633,(R Z6847 u28 28),Z2633,Z2633⟩,⟨Z3665,(R Z7578 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),(R Z4963 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z5567 u29 29) u112 112),Z1871,Z1871⟩,⟨Z2851,Z6975,Z2851,Z2851⟩,⟨Z3860,(R (R Z7768 u28 28) u52 52),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7787 u44 44),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4974 u14 14) u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5573 u29 29),Z1894,Z1894⟩,⟨Z2858,Z6989,Z2858,Z2858⟩⟩,⟨⟨(R Z269 u14 14),(R Z4298 u26 26),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1017 84),(R Z5266 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2123 121),Z5815,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7155 u74 74),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4654 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R Z5363 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3413,Z7365,Z3413,Z3413⟩⟩,⟨⟨Z637,(R Z4818 u29 29),Z637,Z637⟩,⟨(R u32 Z1560 32),Z5456,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2642,(R Z6854 u52 52),Z2642,Z2642⟩,⟨Z3674,(R Z7592 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3986 u26 26),(R Z7835 u52 52),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z5040 u14 14) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5721,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7027 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4350,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z5283 u22 22),Z1060,Z1060⟩,⟨(R Z2210 u44 44),(R Z5844 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7198 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4702,Z518,Z518⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5379 u26 26),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2439,Z6778,Z2439,Z2439⟩,⟨Z3449,(R Z7419 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),Z4874,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1614 32),Z5478,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2662,(R Z6878 u44 44),Z2662,Z2662⟩,⟨Z3735,(R (R Z7628 u44 44) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4060 u14 14) u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R (R Z5204 u22 22) u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1996 7),Z5751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7072 u28 28) u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4527 u112 112),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5299 u22 22),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2234,Z5872,Z2234,Z2234⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7248 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z547,(R Z4749 u14 14),Z547,Z547⟩,⟨Z1381,(R Z5395 u26 26),Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z6807,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7457 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1744 98),Z5502,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6895 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,Z7718,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4256 u26 26),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1001 84),(R (R Z5226 u22 22) u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5782,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3032 57),(R Z7123 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4607,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5322 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6735 u74 74),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3353,(R Z7283 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R Z593 u74 74),(R Z4788 u26 26),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u84 Z1434 84),(R Z5411 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6835 u44 44),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4944 u14 14) u26 26),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u36 Z1773 36),(R Z5548 u29 29),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2830,(R Z6936 u28 28),Z2830,Z2830⟩,⟨Z3828,(R Z7754 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7791 u44 44),(R u1 Z15 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5008 u14 14),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1903,(R Z5577 u29 29),Z1903,Z1903⟩,⟨Z2869,(R Z6996 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z286,(R Z4303 u26 26),Z286,Z286⟩,⟨(R u84 Z1021 84),(R (R Z5270 u22 22) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2131,(R Z5820 u112 112),Z2131,Z2131⟩,⟨(R u128 Z3103 128),(R (R Z7161 u52 52) u74 74),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4662 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1265 121),(R Z5367 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2402,(R Z6760 u44 44),Z2402,Z2402⟩,⟨Z3422,(R Z7390 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z646,(R Z4825 u29 29),Z646,Z646⟩,⟨Z1594,Z5461,Z1594,Z1594⟩,⟨Z2646,(R Z6865 u44 44),Z2646,Z2646⟩,⟨Z3692,(R Z7596 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,(R (R Z7844 u44 44) u52 52),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z5046 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,(R Z5732 u112 112),Z1954,Z1954⟩,⟨(R u128 Z2912 128),(R Z7031 u44 44),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4379 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,(R Z5287 u22 22),Z1072,Z1072⟩,⟨Z2216,(R Z5848 u112 112),Z2216,Z2216⟩,⟨(R u128 Z3243 128),Z7210,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z525,Z4722,Z525,Z525⟩,⟨Z1341,(R (R Z5383 u26 26) u112 112),Z1341,Z1341⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6783 u28 28),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),Z4882,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5486,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2693,Z6882,Z2693,Z2693⟩,⟨Z3750,Z7675,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4102 u14 14),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z945 84),(R (R Z5208 u22 22) u29 29),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2038,Z5756,Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R (R Z7080 u52 52) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4551,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5305 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2238,Z6720,Z2238,Z2238⟩,⟨Z3321,(R Z7254 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4773 u22 22),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,(R (R Z5399 u26 26) u112 112),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z6812,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7474,Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R Z4928 u14 14) u22 22),Z758,Z758⟩,⟨(R u98 Z1757 98),Z5508,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2757,(R (R Z6899 u52 52) u74 74),Z2757,Z2757⟩,⟨Z3789,(R Z7734 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4272 u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1005 84),(R (R Z5230 u22 22) u29 29),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u57 Z2086 57),Z5787,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R (R Z7131 u28 28) u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4618,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5326 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z6741 u74 74),Z2310,Z2310⟩,⟨Z3373,(R (R Z7288 u44 44) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z597,(R (R Z4792 u26 26) u112 112),Z597,Z597⟩,⟨(R Z1443 u96 96),(R Z5415 u26 26),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u98 Z2589 98),(R Z6839 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3649,(R Z7535 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4948 u14 14) u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5555 u29 29),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2834,Z6954,Z2834,Z2834⟩,⟨Z3833,(R Z7760 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7821 u52 52),(R u65 Z19 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5023 u14 14),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R Z1920 u103 103),(R Z5582 u29 29),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2876 u103 103),Z7003,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨Z290,(R Z4308 u26 26),Z290,Z290⟩,⟨(R Z1046 u22 22),(R Z5274 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z5832,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3114 128),(R Z7166 u74 74),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z496,(R Z4671 u112 112),Z496,Z496⟩,⟨(R u121 Z1274 121),(R Z5371 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,⟨Z3428,(R Z7401 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z651,Z4862,Z651,Z651⟩,⟨(R Z1600 u96 96),Z5468,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩,⟨Z3710,(R Z7614 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4026,(R Z7848 u52 52),Z35⟩,⟨Z910,(R (R (R Z5194 u22 22) u26 26) u29 29),Z910,Z910⟩,⟨(R u7 Z1981 7),(R Z5737 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2922 128),(R (R Z7043 u28 28) u74 74),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4403 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5291 u22 22),Z1103,Z1103⟩,⟨Z2221,Z5856,Z2221,Z2221⟩,⟨(R u128 Z3247 128),Z7220,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z535,(R (R Z4735 u14 14) u26 26),Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5387 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2453 u103 103),Z6788,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3491,(R Z7446 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z4889,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5491 u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u84 Z2701 84),(R Z6886 u74 74),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3758,(R Z7692 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4210 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5214 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z2047 36),Z5760,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,(R (R Z7091 u44 44) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),Z4579,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5312 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,Z6726,Z2271,Z2271⟩,⟨Z3328,(R Z7261 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z578,(R Z4778 u22 22),Z578,Z578⟩,⟨Z1392,(R Z5403 u26 26),Z1392,Z1392⟩,⟨(R u121 Z2544 121),(R Z6816 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,(R Z7483 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4933 u14 14) u22 22),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u98 Z1761 98) u100 100),(R (R Z5535 u29 29) u112 112),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6912,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3806,(R (R Z7739 u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4283 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5234 u22 22) u29 29),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2095 57),(R Z5797 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3056 121),(R (R (R Z7135 u28 28) u52 52) u74 74),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4626,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5332 u26 26) u29 29),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6745 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩,⟨⟨(R Z621 u14 14),(R Z4796 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1490,(R Z5422 u29 29),Z1490,Z1490⟩,⟨Z2613,(R (R Z6844 u28 28) u44 44),Z2613,Z2613⟩,⟨Z3658,(R (R Z7562 u44 44) u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4952 u14 14) u29 29),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R Z5560 u29 29),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩,⟨Z2848,Z6966,Z2848,Z2848⟩,⟨Z3854,(R (R Z7765 u28 28) u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3947 u112 112),(R Z7830 u52 52),(R u65 Z23 65)⟩,⟨Z895,(R (R Z5036 u14 14) u112 112),Z895,Z895⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7020 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨Z1053,(R Z5279 u22 22),Z1053,Z1053⟩,⟨Z2204,(R Z5838 u112 112),Z2204,Z2204⟩,⟨(R Z3121 u122 122),Z7181,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z503,Z4683,Z503,Z503⟩,⟨(R u121 Z1280 121),(R (R Z5375 u26 26) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2413,Z6774,Z2413,Z2413⟩,⟨Z3443,(R Z7409 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4866,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1604 u96 96),(R Z5474 u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2658,Z6873,Z2658,Z2658⟩,⟨Z3718,(R Z7623 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R Z7852 u52 52),(R u1 Z40 1)⟩,⟨Z932,(R (R Z5200 u22 22) u26 26),Z932,Z932⟩,⟨(R u7 Z1990 7),Z5742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7050 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4419 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R Z5295 u22 22) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,Z5867,Z2225,Z2225⟩,⟨Z3257,Z7241,Z3257,Z3257⟩⟩,⟨⟨Z543,(R Z4745 u14 14),Z543,Z543⟩,⟨Z1372,(R Z5391 u26 26),Z1372,Z1372⟩,⟨(R (R Z2478 u46 46) u64 64),Z6792,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3500,(R (R Z7451 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),Z4896,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2713 u100 100),(R Z6890 u74 74),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3762,(R Z7701 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4234 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5220 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2054,Z5778,Z2054,Z2054⟩,⟨(R u57 Z3022 57),(R (R Z7105 u52 52) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4598,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5318 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6731 u74 74),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3339,(R Z7274 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z582,(R Z4782 u22 22),Z582,Z582⟩,⟨Z1424,(R Z5407 u26 26),Z1424,Z1424⟩,⟨(R u121 Z2551 121),Z6826,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,(R Z7508 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z795,(R (R (R Z4938 u14 14) u26 26) u29 29),Z795,Z795⟩,⟨(R u36 Z1767 36),(R Z5539 u29 29),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2771 u125 125),Z6927,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3824,(R (R Z7750 u28 28) u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4291 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5261 u22 22) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2115 121),Z5807,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),(R (R Z7141 u44 44) u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4639,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R (R Z5336 u26 26) u29 29),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,⟨Z3386,(R Z7341 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z4806 u112 112),Z629,Z629⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5426 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2634 u52 52),Z6849,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R Z7584 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4969 u14 14) u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R (R Z5568 u29 29) u112 112),Z1874,Z1874⟩,⟨Z2852,Z6976,Z2852,Z2852⟩,⟨Z3861,(R Z7778 u44 44),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40646 ok40646)
