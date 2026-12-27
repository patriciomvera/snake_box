import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s39630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8191120062033862934548) (lf 90117)) (node (lf 123708011454623) (lf 1053954472319729740) (lf 8781650087062056714310) (lf 123708011454623)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1035947767908565082) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3391859) (lf 8191291199919214952470) (lf 1269899)) (node (lf 26940786663433) (lf 1053968763756265483) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630151012419) (lf 8265006135112823734324) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071983720075411622) (lf 5903633718300100444168) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 837761898996252712) (lf 8191237162221244547104) (lf 1543675923)) (node (lf 95119165653132) (lf 9150449837458353291292) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449747535) (lf 8265105217603160948794) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 8781541966586139164680) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957989897410068490) (lf 1080962875676033076) (lf 7969786166841337839658) (lf 85232590957989897410068490)) (node (lf 12148170899) (lf 9150422822457658785832) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 9150566957436944203852) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 8191102043237306908684) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3391821) (lf 8781650059574266019860) (lf 1335431)) (node (lf 11208532131) (lf 1117009263874179083) (lf 11208532131) (lf 11208532131)) (node (lf 35738356260897) (lf 8043699245025388494892) (lf 35738356260897) (lf 35738356260897)) (node (lf 1843297) (lf 9150639026026098540640) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3359103) (lf 8191102050933888303130) (lf 112711552966797)) (node (lf 92919941079177) (lf 7822176177757792567324) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973270537) (lf 8265096207105371308084) (lf 5973270537) (lf 5973270537)) (node (lf 7584129065) (lf 6272613635771236352008) (lf 7584129065) (lf 7584129065))) (node (node (lf 46731190509573) (lf 1053934681110429736) (lf 7453277329477995986980) (lf 46731190509573)) (node (lf 16040468655) (lf 8855401011470265925660) (lf 16040468655) (lf 16040468655)) (node (lf 6510223377) (lf 7896125303430559924288) (lf 6510223377) (lf 6510223377)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 981886982677020730) (lf 8781623050071129653290) (lf 18143888187405)) (node (lf 99517749035156) (lf 8855355982071061905448) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 8191210129628363997196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 7453232285785140805654) (lf 4630618117)) (node (lf 55528894275589) (lf 1008926172627337306) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 8634040091381441675308) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 855765300913094676) (lf 15101206689) (lf 15101206689))) (node (node (lf 1187975) (lf 837755301926486044) (lf 7453376403172240179226) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 8486276978811053899804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 8634058110177997701172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7010510420318724866056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136348821) (lf 1008900880973791243) (lf 7305676356389798494246) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 1116978477548732444) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 9150548936441364922432) (lf 6107586627) (lf 6107586627)) (node (lf 2040024) (lf 8191029985643268849676) (lf 2040024) (lf 2040024))) (node (node (lf 720662262378037388) (lf 954868683447631936) (lf 7674728344649111994430) (lf 720662262378037388)) (node (lf 4362510377) (lf 9150548923247225389096) (lf 4362510377) (lf 4362510377)) (node (lf 15101272277) (lf 1117009263874310228) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 5682272796012252938260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3506533) (lf 8781505945485701529622) (lf 319495)) (node (lf 810742502202318980) (lf 1035951066443415563) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042021443) (lf 1116987273641754668) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604253569890156580) (lf 5682227753418909384712) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5435957257) (lf 85771235917852) (lf 7010528447911373914144) (lf 5435957257)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 12248998395249496195084) (lf 9150639001836842729524) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 7231979435594699227144) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563844233) (lf 918833289358835764) (lf 7453376409769309945894) (lf 14563844233)) (node (lf 106114751733905) (lf 7527082322370501181480) (lf 106114751733905) (lf 106114751733905)) (node (lf 14564368581) (lf 9150639008433912496192) (lf 14564368581) (lf 14564368581)) (node (lf 3178761) (lf 7010483400919983849484) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 1053947875249963072) (lf 8781650082664010203198) (lf 10671579287)) (node (lf 102816351084699) (lf 8634112146776456478760) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569931) (lf 8855446079352376918102) (lf 14698569931) (lf 14698569931)) (node (lf 3260721) (lf 6125039689778361270292) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7969849205141493235732) (lf 548875)) (node (lf 106113677893777) (lf 963886874261880843) (lf 8781623070961850581072) (lf 106113677893777)) (node (lf 4228341791) (lf 8633913990591875072044) (lf 4228341791) (lf 4228341791)) (node (lf 6510338135) (lf 8855473103149164445786) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3539315) (lf 7010483408616565243930) (lf 42333143932933)) (node (lf 2751782921) (lf 1117019159478976523) (lf 2751782921) (lf 2751782921)) (node (lf 117661100425350) (lf 8855301945472603127860) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584145509) (lf 7305586267904576503816) (lf 7584145509) (lf 7584145509))) (node (node (lf 10134659219) (lf 954855485616750603) (lf 8191264183819008819232) (lf 10134659219)) (node (lf 3288719399) (lf 7896161312436369653788) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8634058113476532584506) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 8781559980984648679432) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 102815008776339) (lf 1116991672695062580) (lf 7674701312056231444522) (lf 102815008776339)) (node (lf 1482805) (lf 8043645199630836695080) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1035940071327170636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3178833) (lf 7010456384819777716246) (lf 1597579)) (node (lf 11476983971) (lf 981902375839809622) (lf 11476983971) (lf 11476983971)) (node (lf 4362575905) (lf 8633995055385167888428) (lf 4362575905) (lf 4362575905)) (node (lf 53332287299617) (lf 1117019159478976612) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 7969759136447480545306) (lf 7527046286980976582794)) (node (lf 96768366002340) (lf 756690506016423964) (lf 96768366002340) (lf 96768366002340)) (node (lf 5436383241) (lf 8855392017465150701620) (lf 5436383241) (lf 5436383241)) (node (lf 991345) (lf 7453205256490795139080) (lf 991345) (lf 991345))) (node (node (lf 10182981059645083369476) (lf 1116985075625295912) (lf 7453340379872779288612) (lf 10182981059645083369476)) (node (lf 12819226791) (lf 8486484144393913319452) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 9150503900445091135552) (lf 132506252353681) (lf 132506252353681)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 10478020865789331144716) (lf 1035930175722176523) (lf 7969849220534656024624) (lf 10478020865789331144716)) (node (lf 516135) (lf 8265096200508301541416) (lf 516135) (lf 516135)) (node (lf 66526963769431) (lf 8486484175180238897236) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 8191237151226128269324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 7010528442413815775254) (lf 9463472261)) (node (lf 95119098552483) (lf 1035947767908483083) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624713411) (lf 981879283478380588) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 909815093511405600) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 918820090991050763) (lf 8191264180520473935898) (lf 1433739)) (node (lf 129205167038635) (lf 6862999529118679597084) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 8486511179185817124916) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 7969741112153366380552) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10256777031044682629126) (lf 1035922481624170540) (lf 7969786164642314584102) (lf 10256777031044682629126)) (node (lf 97318524526761) (lf 8855491083462813499420) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 9150566950839874437184) (lf 14430134467) (lf 14430134467)) (node (lf 25636487262) (lf 6272586616372495335436) (lf 25636487262) (lf 25636487262))) (node (node (lf 4228128799) (lf 981890277923356683) (lf 7453376422963449479230) (lf 4228128799)) (node (lf 1531963) (lf 8634058103580927934504) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8855491114249139077204) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 6493929535256949604372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3441003) (lf 7969876227838769135638) (lf 1368199)) (node (lf 127005338443943) (lf 1080987065200279648) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 9150638997438796218412) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 7010393326728413020168) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 1053928081825431563) (lf 7969786161343779700768) (lf 9731940489)) (node (lf 33538393350157) (lf 8633913981795782049820) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 864793389747929146) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058031) (lf 7969849198544423469064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118757323341960) (lf 963869282075574283) (lf 7674755353052736733222) (lf 118757323341960)) (node (lf 7084346957107568115856) (lf 8264952085320225423400) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761367) (lf 8486457149184428113996) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7674566187574735667212) (lf 3293449) (lf 3293449))) (node (node (lf 14966579351) (lf 1116998268757737483) (lf 7969903274725300846660) (lf 14966579351)) (node (lf 102816283967642) (lf 9150638995239772962856) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 1080981565830103126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473717) (lf 7305631310497920057364) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8191237155624174780436) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 1008922873824018516) (lf 123708011454609) (lf 123708011454609)) (node (lf 864796144299262110) (lf 7896071249239915102252) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 1035951066443448416) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7969714100451206758426) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 1117021359777448042) (lf 2751766537) (lf 2751766537)) (node (lf 5436399685) (lf 8265060178308352278580) (lf 5436399685) (lf 5436399685)) (node (lf 8121098343) (lf 8191029983444245594120) (lf 8121098343) (lf 8121098343))) (node (node (lf 10403111059) (lf 1008898684568207400) (lf 7231871364596804927524) (lf 10403111059)) (node (lf 4228243499) (lf 8486457122796149047324) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 9150593969139103825978) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 8781623031379431981064) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 864793392365174842) (lf 7453367404769078444074) (lf 8043492070650799079562)) (node (lf 4094074917) (lf 8633941009990616088616) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 9150621000632472748108) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326231) (lf 7010555458514021908492) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7010483406417541988374) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 117656804687958) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 954857685714108460) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738332016672) (lf 9150639029324633423974) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385041) (lf 126452897726475) (lf 7453277323980437848090) (lf 385041)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 729169) (lf 963869283015376948) (lf 729169) (lf 729169)) (node (lf 1925227) (lf 7010501413119470108680) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 810742500255236140) (lf 7453367401470543560740) (lf 99516339626131)) (node (lf 35737416605737) (lf 1008892085149630492) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653840) (lf 8486457142587358347328) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130775) (lf 5682272791614206427148) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813403) (lf 1080966172666970123) (lf 7674755358550294872112) (lf 10805813403)) (node (lf 4228177943) (lf 8855392010868080934952) (lf 4228177943) (lf 4228177943)) (node (lf 8120901717) (lf 1008922871475208276) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 8781541968785162420236) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 7010555464011580047382) (lf 10000375941)) (node (lf 95119098552453) (lf 1080983766665396314) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161600707) (lf 9150566939844758159404) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 909820591069544490) (lf 15772475619) (lf 15772475619))) (node (node (lf 783713206245867654) (lf 963856087935844363) (lf 8781650062872800903194) (lf 783713206245867654)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 1035926877187637300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071985919098699946) (lf 7231889363602151653384) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805764245) (lf 1116987274648551468) (lf 7453340380972290916390) (lf 10805764245)) (node (lf 132503030849705) (lf 7084324435803647606824) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 1008911878976176192) (lf 7674755366246876266558) (lf 6375596059)) (node (lf 32439015923739) (lf 8486511172588747358248) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 981902373222563926) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 6125012668180596998164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11342585993) (lf 3162479) (lf 7969885235038023893014) (lf 11342585993)) (node (lf 1035923583082487942) (lf 126450683117579) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112163408068740) (lf 8264979113515059462196) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143526567) (lf 7674476113383164837896) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 7674701306558673305632) (lf 10805715081)) (node (lf 11068316684945203691532) (lf 7822284264148849655836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432133) (lf 918836585276473402) (lf 14027432133) (lf 14027432133)) (node (lf 131957436235950) (lf 7674728314962298044424) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 32437673631771) (lf 98965107015732) (lf 7969930279830390702118) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 9150395800859894513704) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7453223273088327909388) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 963882476215304203) (lf 8781650085962545086532) (lf 53330676293661)) (node (lf 4094124077) (lf 7822230229749414133804) (lf 4094124077) (lf 4094124077)) (node (lf 1794205) (lf 8855491115348650704982) (lf 1794205) (lf 1794205)) (node (lf 3211577) (lf 7453223277486374420500) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 8191264177221939052564) (lf 1335429)) (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 105565935485086) (lf 8486367059599694495788) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708973726) (lf 8634112177562782056544) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 112711552868493) (lf 3441021) (lf 7231871359099246788634) (lf 112711552868493)) (node (lf 401449) (lf 6346436651858344083484) (lf 401449) (lf 401449)) (node (lf 5973352519) (lf 8855355988668131672116) (lf 5973352519) (lf 5973352519)) (node (lf 8121016361) (lf 7305604282303086018568) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161240211) (lf 92365687947275) (lf 7010528450110397169700) (lf 14161240211)) (node (lf 7449600047) (lf 8043744272225569259548) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1116994970223149114) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 954865384912748602) (lf 7674755355251759988778) (lf 18143888236565)) (node (lf 93091568025196665124454420) (lf 7896125290236420390952) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 8265105231896812109908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 7010501420816051503126) (lf 2483101701)) (node (lf 29140078370853) (lf 1080981565829988363) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624206496) (lf 9150539918246993887276) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179297) (lf 666609718516678668) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647199) (lf 810733703893778460) (lf 7453340374375221149722) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7822194192156302082076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473105837752328) (lf 9150548929844295155764) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1630363545429098570) (lf 7969732104954111623176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147925125) (lf 918828891312324652) (lf 7674755351953225105444) (lf 12147925125)) (node (lf 62126769446953) (lf 9150593952646429409308) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 963875880085143616) (lf 6107603027) (lf 6107603027)) (node (lf 991321) (lf 7010438364923710062604) (lf 991321) (lf 991321))) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 7969930285327948841008) (lf 88521223348365)) (node (lf 991285) (lf 963862685945610280) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 9150593983432754987092) (lf 14564384981) (lf 14564384981)) (node (lf 3227941) (lf 8781559983183671934988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 7453340372176197894166) (lf 13221666949)) (node (lf 810742502202319010) (lf 123154362826848) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8338874188302428700867) (lf 9150593961442522431532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 999910175803162698) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473613) (lf 981870490002604060) (lf 7305658338692754096160) (lf 3288473613)) (node (lf 1417261) (lf 8486313007608072929308) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8634112153373526245428) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 7010555456314998652936) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14563942551) (lf 864790093561856052) (lf 7305793449980110340134) (lf 14563942551)) (node (lf 132503030833321) (lf 774711501595705384) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623764) (lf 1080969471202197568) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1035933474257109003) (lf 7969930293024530235454) (lf 10805829787)) (node (lf 11584825526706189451290) (lf 1035920280117870632) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558295504352788506) (lf 9150566962934502342742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7305604288900155785236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 221195) (lf 3408241) (lf 7969903249436533407766) (lf 221195)) (node (lf 2751782949) (lf 131950724382820) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5903624711100845686792) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 810740300963545128) (lf 7305793446681575456800) (lf 14027071633)) (node (lf 97318390243469) (lf 864776897073512476) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 954865382295502906) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210993) (lf 7453376393276635529224) (lf 7584210993) (lf 7584210993))) (node (node (lf 85231410240267290920763402) (lf 1035926877187244043) (lf 8781623047872106397734) (lf 85231410240267290920763402)) (node (lf 3959857203) (lf 837761896379007016) (lf 3959857203) (lf 3959857203)) (node (lf 12617996333166656897046) (lf 9150548943038434689100) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244303) (lf 7010510422517748121612) (lf 3244303) (lf 3244303))) (node (node (lf 10805829789) (lf 1008918473160097803) (lf 7969930297422576746566) (lf 10805829789)) (node (lf 4362575901) (lf 810742497637990444) (lf 4362575901) (lf 4362575901)) (node (lf 1745101) (lf 8486511200076538052698) (lf 1745101) (lf 1745101)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 7453277320681902964756) (lf 155653)) (node (lf 10805813393) (lf 1117004865827602443) (lf 7969930299621600002122) (lf 10805813393)) (node (lf 4362592315) (lf 7084387488397454164012) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034775) (lf 1053962166686482522) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3424627) (lf 8191327228716233981974) (lf 1400971)) (node (lf 3288670247) (lf 1053968765970890854) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 864790091213045812) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108012517094375590) (lf 6124994647185017716744) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 864783491727163403) (lf 7453376406470775062560) (lf 1812111379)) (node (lf 96768634421388) (lf 918820092602056732) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214727) (lf 963872581550260282) (lf 5302214727) (lf 5302214727)) (node (lf 16175186128) (lf 7674755336560062316552) (lf 16175186128) (lf 16175186128))) (node (node (lf 102815008792731) (lf 1080962874132037643) (lf 7231979454286396899370) (lf 102815008792731)) (node (lf 12550824099) (lf 7527136365566029725736) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1008918473428697164) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 8781397853597086302220) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3440973) (lf 5903651740395191353366) (lf 1597575)) (node (lf 11476967587) (lf 1117009265149542484) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 8265060173910305767468) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 9150666047623862812768) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 7010528444612839030810) (lf 6346382602072256233604)) (node (lf 97318121824393) (lf 7895963154052764991516) (lf 97318121824393) (lf 97318121824393)) (node (lf 581641) (lf 954862083760619572) (lf 581641) (lf 581641)) (node (lf 991333) (lf 7010483398720960593928) (lf 991333) (lf 991333))) (node (node (lf 46732801187861) (lf 1080956277062172679) (lf 7969786163542802956324) (lf 46732801187861)) (node (lf 11745452199) (lf 9150548916650155622428) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 8043699256020504772672) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 1008908580441292858) (lf 7231979457584931782704) (lf 33537050976269)) (node (lf 12148048020) (lf 9150503887250951602216) (lf 12148048020) (lf 12148048020)) (node (lf 5973401685) (lf 9150548947436481200212) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 7453367388276404027404) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 7969741119849947774998) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 119853479051271) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6644359235) (lf 8855401020266358947884) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 765696606900404250) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302673) (lf 864776899422322716) (lf 7969885237237047148570) (lf 1302673)) (node (lf 102816082665643) (lf 8633850931400998748188) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 8855419039062914973748) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 7305658325498614562824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283269) (lf 1008900883859898412) (lf 7453250308979743342630) (lf 117110136283269)) (node (lf 91882494649641645491191824) (lf 8634112140179386712092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 8265123235300205346880) (lf 14430150867) (lf 14430150867)) (node (lf 958525) (lf 8781325796003048243212) (lf 958525) (lf 958525))) (node (node (lf 1302559) (lf 963875882433953856) (lf 7969876249829001691198) (lf 1302559)) (node (lf 8120705077) (lf 8265123222106065813544) (lf 8120705077) (lf 8120705077)) (node (lf 16711885013) (lf 8634112170965712289876) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 5903633724897170210836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3539301) (lf 7305793441184017317910) (lf 581639)) (node (lf 6912532515) (lf 1053965465221333003) (lf 6912532515) (lf 6912532515)) (node (lf 5704884293) (lf 8634112148975479734316) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 1035913685262712860) (lf 7453250305681208459296) (lf 3288604689)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 9150666023434607001652) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 7305766411889671651336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563942537) (lf 954862082686615563) (lf 7674737338654227218470) (lf 14563942537)) (node (lf 132504104607913) (lf 7822230227550390878248) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311307415701) (lf 9150666030031676768320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7231844329804901122060) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 1080969471201902603) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 104466155454634) (lf 8855473075661373751336) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698504347) (lf 9150593984532266614870) (lf 14698504347) (lf 14698504347)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3457347) (lf 8191210134026410508308) (lf 286739)) (node (lf 123708011454621) (lf 963886877818667092) (lf 8781650092559614853200) (lf 123708011454621)) (node (lf 516155) (lf 9150422824656682041388) (lf 516155) (lf 516155)) (node (lf 6510338127) (lf 8855491117547673960538) (lf 6510338127) (lf 6510338127))) (node (node (lf 42334217805837) (lf 3252619) (lf 7231844337501482516506) (lf 42334217805837)) (node (lf 3288670245) (lf 1117019160754192486) (lf 3288670245) (lf 3288670245)) (node (lf 126457193447558) (lf 9150449850652492824628) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121016421) (lf 7453160220494521352200) (lf 8121016421) (lf 8121016421))) (node (node (lf 10403094675) (lf 963862688562855976) (lf 8781559994178788212768) (lf 10403094675)) (node (lf 4228259887) (lf 8043735265026314502172) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 9150566947541339553850) (lf 7449731143) (lf 7449731143)) (node (lf 16174940336) (lf 7969930263337716285448) (lf 16174940336) (lf 16174940336))) (node (node (lf 120409073901723) (lf 1116991671687872523) (lf 7969849217236121141290) (lf 120409073901723)) (node (lf 4094074931) (lf 8265006128515753967656) (lf 4094074931) (lf 4094074931)) (node (lf 135804653068487) (lf 1053954470105088076) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3375445) (lf 7453178242589612261398) (lf 1335443)) (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 35738221944865) (lf 9150503889449974857772) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401457315920) (lf 1080992560946430052) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 8191120065332397817882) (lf 7527046286980775231620)) (node (lf 92919873962120) (lf 8633832917002489233436) (lf 92919873962120) (lf 92919873962120)) (node (lf 729157) (lf 9150539922645040398388) (lf 729157) (lf 729157)) (node (lf 8121098281) (lf 7674566185375712411656) (lf 8121098281) (lf 8121098281))) (node (node (lf 10537312403) (lf 1116985074618007563) (lf 7674701308757696561188) (lf 10537312403)) (node (lf 16040452263) (lf 8634058096983858167836) (lf 16040452263) (lf 16040452263)) (node (lf 131956429430988) (lf 7896161332227578953792) (lf 131956429430988) (lf 131956429430988)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549))) (node (node (lf 10478020867438799912972) (lf 1035930178205564986) (lf 7453367408067613327408) (lf 10478020867438799912972)) (node (lf 516119) (lf 954855486690852904) (lf 516119) (lf 516119)) (node (lf 8120901719) (lf 8634058127770183745620) (lf 8120901719) (lf 8120901719)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7453250300183650320406) (lf 10000343173)) (node (lf 99517145063587) (lf 1053962166686400523) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161584323) (lf 8486484153190006341676) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 909817292534661156) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302663) (lf 918820095219302428) (lf 8781559990880253329434) (lf 1302663)) (node (lf 129205167055019) (lf 7084360458003596869660) (lf 129205167055019) (lf 129205167055019)) (node (lf 981896882577490058) (lf 8634085131775761973300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130857656139946) (lf 8191102041038283653128) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14429642899) (lf 1053936880133685292) (lf 8191147093527231856678) (lf 14429642899)) (node (lf 106114751783085) (lf 9150638988642703196188) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1008911876358930496) (lf 14430134419) (lf 14430134419)) (node (lf 25636487230) (lf 6493947545257412608012) (lf 25636487230) (lf 25636487230))) (node (node (lf 6375612447) (lf 981890281211904064) (lf 7674737351848366751806) (lf 6375612447)) (node (lf 33539064487963) (lf 8855419032465845207080) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909905995) (lf 9150639019429028773972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195179) (lf 7010438369321756573716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8191237156723686408214) (lf 1630343)) (node (lf 783718705347707014) (lf 1117015861950873696) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 117111747289221) (lf 9150666019036560490540) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 7231754255613330292744) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715085) (lf 1053928084040663068) (lf 7231979448788838760480) (lf 10805715085)) (node (lf 33538124849165) (lf 8855274910680699322396) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432139) (lf 8486367067296275890234) (lf 14027432139) (lf 14027432139)) (node (lf 131407411994799) (lf 8781505937789120135176) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118757994446984) (lf 981883680853491723) (lf 7969903258232626429990) (lf 118757994446984)) (node (lf 8855301943827497320616) (lf 810740298614734888) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 48934106587159) (lf 8634031101774372962380) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178765) (lf 8781370831999322030092) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 1116998270033264704) (lf 7969930296323065118788) (lf 14966841503)) (node (lf 855786745484361882) (lf 9150666016837537234984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843419) (lf 1117010363385938006) (lf 1843419) (lf 1843419)) (node (lf 3506485) (lf 7453205263087864905748) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7453376399873705295892) (lf 1106053)) (node (lf 8265006124671624773776) (lf 116554944118795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105565935583406) (lf 8043645201829859950636) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025195735) (lf 1053965465221365856) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 7453223280784909303834) (lf 81000834017453136196747268)) (node (lf 335909) (lf 1117024658043895920) (lf 335909) (lf 335909)) (node (lf 5973270597) (lf 918833286741590068) (lf 5973270597) (lf 5973270597)) (node (lf 925799) (lf 5903651732698609958920) (lf 925799) (lf 925799))) (node (node (lf 12013723795) (lf 1008898681950502923) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 7449468971) (lf 8634031075386093895708) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434573) (lf 1035930175722520634) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 918836583665713163) (lf 7674728333653995716650) (lf 8043618171440365453450)) (node (lf 4094074901) (lf 8855301938875533361192) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 9150639015030982262860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3490133) (lf 7453205264187376533526) (lf 1089541)) (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 106115624206496) (lf 8486457131592242069548) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401054597152) (lf 9150666050922397696102) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647185) (lf 756690501989793803) (lf 8191147086930162090010) (lf 647185)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973352457) (lf 8486466143189543338036) (lf 5973352457) (lf 5973352457)) (node (lf 61030076801099) (lf 7231862342004387381256) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117110136283283) (lf 837764098019508268) (lf 7674728330355460833316) (lf 117110136283283)) (node (lf 62125695672361) (lf 8486511165991677591580) (lf 62125695672361) (lf 62125695672361)) (node (lf 131956429430928) (lf 8634031095177303195712) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577781975) (lf 5903633720499123699724) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 1080966174479351866) (lf 7969903263730184568880) (lf 86322065875085)) (node (lf 1396149972701069334) (lf 9150539916047970631720) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8120967257) (lf 8486511196778003169364) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 7674755338759085572108) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7453277321781414592534) (lf 11074117765)) (node (lf 99517145063557) (lf 1117012563415990362) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235342531) (lf 1008900881242652716) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 909831586185822270) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 963856091493089308) (lf 7231862355198526914592) (lf 1187857)) (node (lf 8633913991695816810634) (lf 8043591149838238384156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053962173196812426) (lf 1053941275965554740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 10134659209) (lf 1116987273641295883) (lf 7969849215037097885734) (lf 10134659209)) (node (lf 132504104607919) (lf 7895981175048344272936) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 9150593972437638709312) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 105559827677195) (lf 7969903271426765963326) (lf 4228112407)) (node (lf 11584834534455804051498) (lf 8634085125178692206632) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558297154224275530) (lf 8486484176279750525014) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375405) (lf 6272586620770541846548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 8191246163922941165590) (lf 756683911430455428)) (node (lf 1035923583015338118) (lf 126453166162020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 116561454579844) (lf 837768493448773684) (lf 116561454579844) (lf 116561454579844)) (node (lf 127008828350631) (lf 8781280757807751200776) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 7969849211738563002400) (lf 11879456905)) (node (lf 11068316686594672459788) (lf 7896071240443822080028) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724033677) (lf 9150503897146556252218) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 7969876220142187741192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 32437539397651) (lf 98962757812235) (lf 8191291208715307974694) (lf 32437539397651)) (node (lf 8855301943827363070096) (lf 7084387486198430908456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 47834326425623) (lf 8265105227498765598796) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7674584201973245181964) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 963882479772155980) (lf 7674755370644922777670) (lf 10625612834976808796176)) (node (lf 4094124061) (lf 7896017206044386557996) (lf 4094124061) (lf 4094124061)) (node (lf 1843413) (lf 9150639020528540401750) (lf 1843413) (lf 1843413)) (node (lf 3227961) (lf 8191093040436098662420) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 8781559987581718446100) (lf 1597573)) (node (lf 2886000675) (lf 1053958868151468043) (lf 2886000675) (lf 2886000675)) (node (lf 105015844126878) (lf 8633941012189639344172) (lf 105015844126878) (lf 105015844126878)) (node (lf 123160269373598) (lf 8855473106447699329120) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 95118293049477) (lf 3473789) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 3288670217) (lf 6641584557038233780252) (lf 3288670217) (lf 3288670217)) (node (lf 663623) (lf 9150503893848021368884) (lf 663623) (lf 663623)) (node (lf 843817) (lf 7453178234893030866952) (lf 843817) (lf 843817))) (node (node (lf 7748434236364146507923) (lf 92368305684520) (lf 7453250307880231714852) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 963856088875843612) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 9150620990736868098106) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 963872580610506763) (lf 7969903260431649685546) (lf 18143888236557)) (node (lf 99517816152213) (lf 8043699242826365239336) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 963886875201421396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293467) (lf 7453340366678639755276) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 55528357437477) (lf 1117010364392734806) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953452704) (lf 8043744281021662281772) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 693631316280950796) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647215) (lf 810733698323546123) (lf 7969849208440028119066) (lf 647215)) (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 8191093033839028895752) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14295408773) (lf 954857688331354156) (lf 7969903257133114802212) (lf 14295408773)) (node (lf 62126769446929) (lf 1035913683048103964) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933443) (lf 8486466149786613104704) (lf 5704933443) (lf 5704933443)) (node (lf 16712122584) (lf 7305586270103599759372) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805813397) (lf 918839882200645643) (lf 8781623053369664536624) (lf 10805813397)) (node (lf 532521) (lf 8486466136592473571368) (lf 532521) (lf 532521)) (node (lf 136904298930391) (lf 1035944469373681748) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309861) (lf 8191291194421656813580) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 7674701301061115166742) (lf 13221798021)) (node (lf 774711505958748292) (lf 123152013983755) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 1035922479141126188) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 1071975466422616152) (lf 6778806341) (lf 6778806341))) (node (node (lf 5435957261) (lf 1008892084880637963) (lf 7453232291282698944544) (lf 5435957261)) (node (lf 26941055131685) (lf 8633886960198017777692) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8855473082258443518004) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 7453277314084833198088) (lf 7449960551) (lf 7449960551))) (node (node (lf 14563860617) (lf 864790088797028363) (lf 7453367402570055188518) (lf 14563860617)) (node (lf 106114751766673) (lf 8486276985408123666472) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 1116998268758032448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 8781343810401557757964) (lf 3416479) (lf 3416479))) (node (node (lf 10805829783) (lf 1035933476740448320) (lf 8191291221909447508030) (lf 10805829783)) (node (lf 105015911276715) (lf 1053934678895788072) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 1008923970986836054) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 7453178241490100633620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 352267) (lf 3457393) (lf 8191264178321450680342) (lf 352267)) (node (lf 22542605918217) (lf 136348502524004) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912794691) (lf 7822284277342989189172) (lf 6912794691) (lf 6912794691)) (node (lf 135805189808295) (lf 6124985639985762959368) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 810740295393411083) (lf 7453367399271520305184) (lf 14027202705)) (node (lf 792728653582860428) (lf 8486367050803601473564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8634031091878768312378) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 7674737322161552801800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 1035926879670681652) (lf 8781650069469870669862) (lf 85232590831888008332066826)) (node (lf 483379) (lf 8486340035802906968104) (lf 483379) (lf 483379)) (node (lf 119311441748167) (lf 8265123241897275113548) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 7305658327697637818380) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 112156897542155) (lf 8191291226307494019142) (lf 106113677910173)) (node (lf 4094074925) (lf 8486313016404165951532) (lf 4094074925) (lf 4094074925)) (node (lf 1745053) (lf 8634085152666482901082) (lf 1745053) (lf 1745053)) (node (lf 3391803) (lf 7674593213570546450452) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7231979442191768993812) (lf 286725)) (node (lf 12953329821) (lf 1117004867103031372) (lf 8191327257303536304202) (lf 12953329821)) (node (lf 4362592315) (lf 8264979109117012951084) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034767) (lf 1080983764853358682) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1663115) (lf 3473779) (lf 6125039693076896153626) (lf 1663115)) (node (lf 2751782921) (lf 1080990363735162982) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821735768159698950) (lf 8486367063997741006900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 7010438362724686807048) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812127763) (lf 864783496760524840) (lf 7674755349754201849888) (lf 1812127763)) (node (lf 1433647) (lf 8633995046589074866204) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150548933142830039098) (lf 6375989323) (lf 6375989323)) (node (lf 16175186096) (lf 7969903241739952013320) (lf 16175186096) (lf 16175186096))) (node (node (lf 102814874558611) (lf 1080962875944468532) (lf 7305766430581369323562) (lf 102814874558611)) (node (lf 12550824083) (lf 7822284270745919422504) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8634085144969901506636) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 7010528436916257636364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3457357) (lf 6051225692985136201750) (lf 1204363)) (node (lf 12013838499) (lf 981902375571374166) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 918828888695078956) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 1053968763756265572) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7453250302382673575962) (lf 7526974222789667537028)) (node (lf 97318121808009) (lf 8043537106642709839900) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973352517) (lf 8486457135990288580660) (lf 5973352517) (lf 5973352517)) (node (lf 8120999977) (lf 7231844327605877866504) (lf 8120999977) (lf 8120999977))) (node (node (lf 10182836931262867980292) (lf 1080956277062172683) (lf 8191147092427720228900) (lf 10182836931262867980292)) (node (lf 12819226795) (lf 8265123215508996046876) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 918839883811356736) (lf 132506252353741) (lf 132506252353741)) (node (lf 135255098540210) (lf 7305577262904345001996) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10478020867438799962132) (lf 102261292744715) (lf 7305766433879904206896) (lf 10478020867438799962132)) (node (lf 417831) (lf 7896161319033439420456) (lf 417831) (lf 417831)) (node (lf 66526426882133) (lf 8265123246295321624660) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473693) (lf 7674728317161321299980) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8191102048734865047574) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 119853479051275) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97322144410151951708749891) (lf 9150548925446248644652) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1013431976446263456) (lf 855768599447978010) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433745) (lf 864776894657298443) (lf 7674755346455666966554) (lf 1433745)) (node (lf 129204361732267) (lf 8855211860285916020764) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 9150566944242804670516) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957683957892) (lf 94567328940076) (lf 8781415882289246978086) (lf 7822230220957683957892)) (node (lf 91882494649641645491159056) (lf 8855473069064303984668) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698586323) (lf 981890278594658368) (lf 14698586323) (lf 14698586323)) (node (lf 25502318652) (lf 5903651734897633214476) (lf 25502318652) (lf 25502318652))) (node (node (lf 2214846491) (lf 963875879145439243) (lf 8191237178713918963774) (lf 2214846491)) (node (lf 8120606761) (lf 981877084455125032) (lf 8120606761) (lf 8120606761)) (node (lf 16711950553) (lf 8855473099850629562452) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 6124994653782087483412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3359083) (lf 7453367393773962166294) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1080987064931844192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6778626117) (lf 8855473077860397006892) (lf 6778626117) (lf 6778626117)) (node (lf 7449927751) (lf 6124949611188743929864) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 7010555469509138186272) (lf 5436088337)) (node (lf 33538124898317) (lf 8043618171436002656284) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495237412451287052) (lf 7822284280641524072506) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 7453340364479616499720) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87970997764232) (lf 954862086377865268) (lf 7969885243834116915238) (lf 87970997764232)) (node (lf 132503030800529) (lf 7896017203845363302440) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295802005) (lf 8043735291414593568844) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 7305631306099873546252) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 1116998268757737479) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 104466155454618) (lf 9150620980841263448104) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 1035945568885309526) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 7010483405318030360596) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 7453367392674450538516) (lf 548883)) (node (lf 12953329809) (lf 981901273039798283) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405487) (lf 7527136367765052981292) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909938767) (lf 9150639022727563657306) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 7305631313796454940698) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 1080992562758418538) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200121478) (lf 7822338320538517733428) (lf 126458200121478) (lf 126458200121478)) (node (lf 843877) (lf 7674521149379438624776) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 981877086803935272) (lf 8781623044573571514400) (lf 12013707411)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1008908577824047162) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 8191291192222633558024) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1116991672963498036) (lf 8191210146121038413866) (lf 120409073868947)) (node (lf 3557187605) (lf 864783494143279144) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 1080976068271964236) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 8191120057635816423436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3391829) (lf 8191048005539336503318) (lf 1597587)) (node (lf 15235080355) (lf 1008923970718318603) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 8043735273822407524396) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315872) (lf 1117021358502264932) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 139275) (lf 3539327) (lf 8781415875692177211418) (lf 139275)) (node (lf 96768366002312) (lf 8855193845887406506012) (lf 96768366002312) (lf 96768366002312)) (node (lf 5973254153) (lf 8043744285419708792884) (lf 5973254153) (lf 5973254153)) (node (lf 925737) (lf 8781370829800298774536) (lf 925737) (lf 925737))) (node (node (lf 12147925139) (lf 1116985075893731368) (lf 7969849213937586257956) (lf 12147925139)) (node (lf 16040583343) (lf 8855419025868775440412) (lf 16040583343) (lf 16040583343)) (node (lf 123159329734800) (lf 8265096213702441074752) (lf 123159329734800) (lf 123159329734800)) (node (lf 958517) (lf 8191020978444014092300) (lf 958517) (lf 958517))) (node (node (lf 88521223397525) (lf 1053944574500093963) (lf 7674728336952530599984) (lf 88521223397525)) (node (lf 319511) (lf 8486457129393218813992) (lf 319511) (lf 319511)) (node (lf 6510288981) (lf 8855419056655101018196) (lf 6510288981) (lf 6510288981)) (node (lf 3211553) (lf 7674737324360576057356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 7674611229068567592982) (lf 11074084997)) (node (lf 99517413499043) (lf 1053962168901124186) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 8634058105779951190060) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 909818392046288934) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433735) (lf 954848888546885643) (lf 8191291202118238208026) (lf 1433735)) (node (lf 129205167022243) (lf 7527082315773431414812) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053954476615417994) (lf 8855446060660679245876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130857655943338) (lf 8781397851398063046664) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14429708439) (lf 1080958477897957420) (lf 7231979452087373643814) (lf 14429708439)) (node (lf 132503030849709) (lf 9150666010240467468316) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 8486511185782886891584) (lf 14698569923) (lf 14698569923)) (node (lf 25636356158) (lf 7010456379322219577356) (lf 25636356158) (lf 25636356158))) (node (node (lf 2080595991) (lf 1008911878707740736) (lf 7969885257028256448574) (lf 2080595991)) (node (lf 33539064422427) (lf 9150566937645734903848) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 9150666041026793046100) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 7305586274501646270484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7453376400973216923670) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1117015860944044043) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561924366530) (lf 7822257255745224917044) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 1080949679992307723) (lf 7305766425083811184672) (lf 11879456909)) (node (lf 11068316686594672508964) (lf 9150422815860589019164) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724082829) (lf 8855301948771138011194) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 7305793433487435923464) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118757994430600) (lf 981883684142137396) (lf 8191264187117543702566) (lf 118757994430600)) (node (lf 8855234388183685070992) (lf 8486313014205142695976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 8855392030659290234956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7010501415318493364236) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 954875276826345483) (lf 8191291225207982391364) (lf 8191210140627843104918)) (node (lf 4362575931) (lf 7084360466799689891884) (lf 4362575931) (lf 4362575931)) (node (lf 1794261) (lf 8634112172065223917654) (lf 1794261) (lf 1794261)) (node (lf 3522869) (lf 7674566191972782178324) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 7674755343157132083220) (lf 1138821)) (node (lf 1335331) (lf 116557561495636) (lf 1335331) (lf 1335331)) (node (lf 105565935583390) (lf 8265006130714777223212) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025162911) (lf 1080987063388242016) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 95117487743109) (lf 3391869) (lf 6272640667264605274138) (lf 95117487743109)) (node (lf 2751766537) (lf 1117024657037197323) (lf 2751766537) (lf 2751766537)) (node (lf 581701) (lf 8486421107193269551156) (lf 581701) (lf 581701)) (node (lf 7584145449) (lf 6125012661583527231496) (lf 7584145449) (lf 7584145449))) (node (node (lf 14161207443) (lf 1008898684836642856) (lf 7453232293481722200100) (lf 14161207443)) (node (lf 4228243495) (lf 8855392004271011168284) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1053944574500438074) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 918836587893719098) (lf 7453376411968333201450) (lf 8043618172539877081226)) (node (lf 3557072917) (lf 9150449844055423057960) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 9150666036628746534988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195163) (lf 7969786150348663422988) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3539285) (lf 8191075027137100775446) (lf 872488965)) (node (lf 55528357404707) (lf 1035945568885194763) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953567408) (lf 8634031084182186917932) (lf 12953567408) (lf 12953567408)) (node (lf 15101321377) (lf 9150666053121420951658) (lf 15101321377) (lf 15101321377))) (node (node (lf 253963) (lf 756690508633669660) (lf 7231979445490303877146) (lf 253963)) (node (lf 32438613270563) (lf 7084324429206577840156) (lf 32438613270563) (lf 32438613270563)) (node (lf 663561) (lf 8634040095779488186420) (lf 663561) (lf 663561)) (node (lf 61030076604459) (lf 7453223270889304653832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537312389) (lf 864785690750451719) (lf 8191237164420267802660) (lf 10537312389)) (node (lf 62126769446957) (lf 8634085118581622439964) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 136356019618006) (lf 6124994649384040972300) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10537361557) (lf 1116994971229945914) (lf 8191264192615101841456) (lf 10537361557)) (node (lf 532533) (lf 8043744278822639026216) (lf 532533) (lf 532533)) (node (lf 123709622509781) (lf 8634085149367948017748) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178789) (lf 7969903243938975268876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7231979443291280621590) (lf 13221601413)) (node (lf 99517413499013) (lf 1117012562409111563) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 8486511174787770613804) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 936853183950094398) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 981870486713761799) (lf 7453223284083444187168) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 8264952078723155656732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1080962874132430900) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 7453250292487068925960) (lf 7584211051) (lf 7584211051))) (node (node (lf 14563860629) (lf 1116987274916986924) (lf 8191210143922015158310) (lf 14563860629)) (node (lf 106114751766697) (lf 8043555127638289121320) (lf 106114751766697) (lf 106114751766697)) (node (lf 48933972254741) (lf 1035933474257403968) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 7674539165976971395084) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 105562445217856) (lf 8191264200311683235902) (lf 6375596055)) (node (lf 11584834534455804051482) (lf 8855446054063609479208) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275482) (lf 8634058128869695373398) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 7010456383720266088468) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3309935) (lf 8781541974282720559126) (lf 1138699)) (node (lf 1384489) (lf 128652189450340) (lf 1384489) (lf 1384489)) (node (lf 954875284410613892) (lf 8633913994989921583156) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 5534689829625983565832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 8191210140623480274976) (lf 14026940553)) (node (lf 97318390292645) (lf 8043645193033766928412) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432077) (lf 7896161328929044070458) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 98965375451188) (lf 8781587019075087368230) (lf 50031738724379)) (node (lf 1466419) (lf 7896044225443127574568) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8486466156383682871372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7969732107153134878732) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884652048) (lf 981896874993221643) (lf 7969903275824812474438) (lf 10625756950164884652048)) (node (lf 4362575925) (lf 8043591158634331406380) (lf 4362575925) (lf 4362575925)) (node (lf 1843405) (lf 9150666042126304673878) (lf 1843405) (lf 1843405)) (node (lf 3277113) (lf 7010510426915794632724) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 8191291198819703324692) (lf 1138823)) (node (lf 3422904355) (lf 1053958870366240852) (lf 3422904355) (lf 3422904355)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 123160269340830) (lf 9150621011627589025888) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 112710479093893) (lf 3506557) (lf 7453232287984164061210) (lf 112710479093893)) (node (lf 335881) (lf 6862945485923151052828) (lf 335881) (lf 335881)) (node (lf 5436399625) (lf 7896161325630509187124) (lf 5436399625) (lf 5436399625)) (node (lf 8121098341) (lf 7969687068957837836296) (lf 8121098341) (lf 8121098341))) (node (node (lf 1220629) (lf 1035920282332479528) (lf 7969759141945038684196) (lf 1220629)) (node (lf 11879702695) (lf 8486466129995403804700) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 9150639005135377612858) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 963872584167505978) (lf 8191264189316566958122) (lf 15944730714125)) (node (lf 12148162724) (lf 8265060171711282511912) (lf 12148162724) (lf 12148162724)) (node (lf 9076798001593970114710) (lf 8486466160781729382484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326235) (lf 7674701295563557027852) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 7453223278585886048278) (lf 1409392645)) (node (lf 55528894308389) (lf 1117010364661170262) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 855760902866583564) (lf 15101272273) (lf 15101272273))) (node (node (lf 81605370723245044590002182) (lf 810733704162213916) (lf 8191210137324945391642) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 8043555121041219354652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 981883681524891700) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 6272640657369000624136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14295670933) (lf 963864887586111532) (lf 8191264186018032074788) (lf 14295670933)) (node (lf 91880723694654925561987088) (lf 1053928081826021404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 8634040102376557953088) (lf 5704933395) (lf 5704933395)) (node (lf 2040054) (lf 7453160222693544607756) (lf 2040054) (lf 2040054))) (node (node (lf 10805813389) (lf 918839886428602432) (lf 7305793463174249873470) (lf 10805813389)) (node (lf 991297) (lf 8634040089182418419752) (lf 991297) (lf 991297)) (node (lf 15101272279) (lf 1053958868151599188) (lf 15101272279) (lf 15101272279)) (node (lf 3162407) (lf 8781623033578455236620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3424613) (lf 7969849206241004863510) (lf 73735)) (node (lf 810740302977712260) (lf 123154631262304) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6778560579) (lf 1053936877919043628) (lf 6778560579) (lf 6778560579)) (node (lf 6778806309) (lf 5460866824533992112136) (lf 6778806309) (lf 6778806309))) (node (node (lf 2214731785) (lf 1008892087766876188) (lf 8191102054232423186464) (lf 2214731785)) (node (lf 33538393350187) (lf 8855247889082935050268) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 9150620987438333214772) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 7969786148149640167432) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805747849) (lf 864790093830291508) (lf 7674728331454972461094) (lf 10805747849)) (node (lf 132504104607917) (lf 9150359772062875484200) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 8855473088855513284672) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 1053947873035026439) (lf 8191327250706466537534) (lf 12819112095)) (node (lf 105015911276699) (lf 1080956277062664232) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070923) (lf 8486511197877514797142) (lf 14967070923) (lf 14967070923)) (node (lf 3211569) (lf 7969687075554907602964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 614411) (lf 3482023) (lf 8781559988681230073878) (lf 614411)) (node (lf 2751782949) (lf 136347495727115) (lf 2751782949) (lf 2751782949)) (node (lf 6912860231) (lf 7896071253637961613364) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720846534) (lf 7453151213295266594824) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7674638256168252833928) (lf 810740301231980584) (lf 7674728328156437577760) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 8633941003393546321948) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 8855392020763685584954) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 7969885227341442498568) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957989897477251082) (lf 1053941277911760948) (lf 7010555475006696325162) (lf 85232590957989897477251082)) (node (lf 12550840499) (lf 8633913988392851816488) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 981896875664425036) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 12953329823) (lf 1035940071326973963) (lf 8781587036667273412678) (lf 12953329823)) (node (lf 4094074909) (lf 8633886968994110799916) (lf 4094074909) (lf 4094074909)) (node (lf 1679517) (lf 8855446081551400173658) (lf 1679517) (lf 1679517)) (node (lf 3440955) (lf 8191102047635353419796) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286731) (lf 3522881) (lf 7453340371076686266388) (lf 286731)) (node (lf 15100813469) (lf 963886877550231636) (lf 8191327260602071187536) (lf 15100813469)) (node (lf 532543) (lf 837764095402262572) (lf 532543) (lf 532543)) (node (lf 6510338139) (lf 1117012562409193562) (lf 6510338139) (lf 6510338139))) (node (node (lf 1155085) (lf 3506547) (lf 6272613645666841002010) (lf 1155085)) (node (lf 335911) (lf 1117019160485757030) (lf 335911) (lf 335911)) (node (lf 127008023044291) (lf 8633941016587685855284) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7231799291609604079624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 954855489039663144) (lf 7969903254934091546656) (lf 5570256915)) (node (lf 3288719403) (lf 9150503880653881835548) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 981886980059775034) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 8191264170624869285896) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120409073885339) (lf 1116991671687872519) (lf 7453340383171314171946) (lf 120409073885339)) (node (lf 837768498751226002) (lf 7896071247040891846696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631495) (lf 9150593979034708475980) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293461) (lf 7305676342096147333132) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3490125) (lf 6125012669280108625942) (lf 1335435)) (node (lf 15235063971) (lf 981902372551442443) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 8486421102795223040044) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 1080990361923141732) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7674611231267590848538) (lf 7527046280383705464964)) (node (lf 792726454291169416) (lf 8264898035527627112476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 663621) (lf 8634031088580233429044) (lf 663621) (lf 663621)) (node (lf 827433) (lf 7305631303900850290696) (lf 827433) (lf 827433))) (node (node (lf 10182981046450943836164) (lf 1080956278874701864) (lf 7231979450987862016036) (lf 10182981046450943836164)) (node (lf 16040452267) (lf 981870487385358364) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 8633995066380284166208) (lf 132505178579089) (lf 132505178579089)) (node (lf 991349) (lf 7453151215494289850380) (lf 991349) (lf 991349))) (node (node (lf 10478020867438799962124) (lf 102263910334522) (lf 7453340386469849055280) (lf 10478020867438799962124)) (node (lf 417815) (lf 8043735271623384268840) (lf 417815) (lf 417815)) (node (lf 6510288983) (lf 981901273710936148) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 7969876222341210996748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8781397859094644441110) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 119856096378970) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 8265123224305089069100) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 909811794976522266) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 864776899690758172) (lf 7969903251635556663322) (lf 1302667)) (node (lf 102815948431523) (lf 9150359765465805717532) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 1008905279289163828) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 7674593206973476683784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 7453277330577507614758) (lf 1237015)) (node (lf 91882494649641645356941328) (lf 9150620974244193681436) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14698602707) (lf 8634058116775067467840) (lf 14698602707) (lf 14698602707)) (node (lf 7449862207) (lf 6125012663782550487052) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214846487) (lf 963875882702389312) (lf 8781532989073698357310) (lf 2214846487)) (node (lf 1405189058732654632) (lf 8486484150990983086120) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1117015867454570708) (lf 9150621005030519259220) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326247) (lf 6272568606372032331796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7674728322658879438870) (lf 1237127)) (node (lf 127004935774371) (lf 1080987063388209163) (lf 127004935774371) (lf 127004935774371)) (node (lf 6778691653) (lf 9150620983040286703660) (lf 6778691653) (lf 6778691653)) (node (lf 7449927719) (lf 6272523563778688778248) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219409) (lf 1035913685531148316) (lf 7453277327278972731424) (lf 5436219409)) (node (lf 26941055082509) (lf 837755299309240348) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 8265006138411358617658) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090799) (lf 7674701293364533772296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118757994446996) (lf 963869285364187188) (lf 8191246172719034187814) (lf 118757994446996)) (node (lf 132504104607889) (lf 8043591156435308150824) (lf 132504104607889) (lf 132504104607889)) (node (lf 972894631594852500) (lf 954875277900152908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260681) (lf 7453205258689818394636) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 1116998269764829248) (lf 7674755369545411149892) (lf 12819095703)) (node (lf 104466155389082) (lf 8855491090059883266088) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410684874907) (lf 1053959967663226966) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 7231844334202947633172) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 7674728321559367811092) (lf 548899)) (node (lf 15101075617) (lf 981901276328181844) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405471) (lf 7822284272944942678060) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376087639) (lf 9150666044325327929434) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 7453205266386399789082) (lf 81000833945388945089052676)) (node (lf 3288670245) (lf 1117021358502264843) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 8043699249423435006004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6913040425) (lf 7969669054559328321544) (lf 6913040425) (lf 6913040425))) (node (node (lf 14161191059) (lf 981877087072370728) (lf 7010510435711887654948) (lf 14161191059)) (node (lf 3154468903) (lf 954848889621086236) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8486511182484352008250) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 8781587002582412951560) (lf 958547) (lf 958547))) (node (node (lf 6862900449933387776138) (lf 864793387331960843) (lf 8781505956480817807402) (lf 6862900449933387776138)) (node (lf 33538661834789) (lf 8486367057400671240232) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804653068439) (lf 1117004865827799116) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3424597) (lf 6272613643467817746454) (lf 1597603)) (node (lf 12013887651) (lf 1008923973604081750) (lf 12013887651) (lf 12013887651)) (node (lf 11806208975238779502624) (lf 8265096202707324796972) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457250336) (lf 1117024657037197412) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253969) (lf 102263909990407) (lf 7010555466210603302938) (lf 253969)) (node (lf 96768365985928) (lf 9150341751067296202780) (lf 96768365985928) (lf 96768365985928)) (node (lf 565257) (lf 8265105214304626065460) (lf 565257) (lf 565257)) (node (lf 991273) (lf 6125057697579801018376) (lf 991273) (lf 991273))) (node (node (lf 14295408787) (lf 810742494416699403) (lf 8191210142822503530532) (lf 14295408787)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 131955422757008) (lf 954868680830386240) (lf 131955422757008) (lf 131955422757008)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 1053944576715079738) (lf 7453376415266868084784) (lf 88521223397517)) (node (lf 4228276247) (lf 8634031081983163662376) (lf 4228276247) (lf 4228276247)) (node (lf 66526963769429) (lf 9150566961834990714964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 8191246158425383026700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 7969759134248457289750) (lf 13221568645)) (node (lf 99517413531813) (lf 1080983764853276683) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 8855419034664868462636) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 855777395541000234) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433759) (lf 954848892238331932) (lf 8781623041275036631066) (lf 1433759)) (node (lf 6862972516324592599178) (lf 7822230220953321111580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053962173263995018) (lf 9150593965840568942644) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 129207784521898) (lf 7010528434717234380808) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 963857191810515078) (lf 1116987273641295879) (lf 7305766428382346068006) (lf 963857191810515078)) (node (lf 106114751783081) (lf 6641602578033813061672) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569875) (lf 8634085138372831739968) (lf 14698569875) (lf 14698569875)) (node (lf 210014103650366) (lf 7231817308207136849932) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4228112411) (lf 1008911876090232843) (lf 8191246185913173721150) (lf 4228112411)) (node (lf 34638576050203) (lf 1008898682219397160) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8265123247394833252438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7453160227091591118868) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3539307) (lf 7674737329858134196246) (lf 9740061023700435124228)) (node (lf 1035920284480454790) (lf 1117015862219309152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 954875284410613892) (lf 8043618184630142189620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526599) (lf 7453115184498247565320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 1080949681804935196) (lf 7453340377673756033056) (lf 14026940557)) (node (lf 11068316686594672508940) (lf 7527136358968959959068) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980237) (lf 9150449853951027707962) (lf 13758980237) (lf 13758980237)) (node (lf 131957436268718) (lf 7453367386077380771848) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269787) (lf 1008905281906409524) (lf 8781559997477323096102) (lf 1269787)) (node (lf 8855301943827497320592) (lf 8855247895680004816936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 9150539935839179931724) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7231862344203410636812) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 954875280517398604) (lf 8191327254005001420868) (lf 1318945)) (node (lf 4094124085) (lf 7527082324569524437036) (lf 4094124085) (lf 4094124085)) (node (lf 1794253) (lf 8855473100950141190230) (lf 1794253) (lf 1794253)) (node (lf 3424567) (lf 8191075026037589147668) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 7969903248337021779988) (lf 1204357)) (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299262110) (lf 864785693166534700) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373654) (lf 1117015860944076896) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 95118293082253) (lf 3416479) (lf 7010510430214329516058) (lf 95118293082253)) (node (lf 3288670217) (lf 1117024658312331376) (lf 3288670217) (lf 3288670217)) (node (lf 4765294601) (lf 8633995059783214399540) (lf 4765294601) (lf 4765294601)) (node (lf 991335) (lf 7010456377123196321800) (lf 991335) (lf 991335))) (node (node (lf 12013756563) (lf 92368037249064) (lf 8191102056431446442020) (lf 12013756563)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1080966172667314234) (lf 62128917192783) (lf 62128917192783)) (node (lf 1666395640378834994) (lf 5903624713299868942348) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1286173) (lf 954865381221548043) (lf 8781541985277836836906) (lf 1286173)) (node (lf 33538661720085) (lf 7822338313941447966760) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 8043744303011894837332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 7231979437793722482700) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 6125057705276382412822) (lf 1409359877)) (node (lf 55528894275619) (lf 1053959969877868630) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953567392) (lf 8855392013067104190508) (lf 12953567392) (lf 12953567392)) (node (lf 123710025179345) (lf 909801899371872264) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385055) (lf 774704907143184412) (lf 7305766421785276301338) (lf 385055)) (node (lf 58827831877675) (lf 7527046286976412385308) (lf 58827831877675) (lf 58827831877675)) (node (lf 729097) (lf 8855401024664405458996) (lf 729097) (lf 729097)) (node (lf 58830516477995) (lf 7674584199774221926408) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147990677) (lf 864785690750451723) (lf 7453376408669798318116) (lf 12147990677)) (node (lf 62125695672337) (lf 8855446047466539712540) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 8043744292016778559552) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 6272568601973985820684) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 1116994970222805003) (lf 8781560002974881234992) (lf 10537361549)) (node (lf 434217) (lf 8265105207707556298792) (lf 434217) (lf 434217)) (node (lf 136903762043093) (lf 8855446078252865290324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195173) (lf 8191264172823892541452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7305766419586253045782) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 1117012563684425818) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15235375299) (lf 8634085127377715462188) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 999903578733396030) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731789) (lf 981870486713761803) (lf 7010510433512864399392) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 810733701544968220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1116991671688265780) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 7674611221371986198536) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805764233) (lf 837768490630152203) (lf 8781505954281794551846) (lf 10805764233)) (node (lf 97318390276241) (lf 8264916056523206393896) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308436063486623812) (lf 1053947873035321408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293443) (lf 7969687071156861091852) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 1035933476472012864) (lf 8781560010671462629438) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 9150593959243499175976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1558297154224209946) (lf 8855419057754612645974) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506477) (lf 7231817312605183361044) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106507) (lf 3342703) (lf 7674755344256643710998) (lf 106507)) (node (lf 26940786663461) (lf 131950455947364) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366468) (lf 9150422829054728552500) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805726941351) (lf 5682263782215928414216) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879587985) (lf 774711497837576203) (lf 8781505950983259668512) (lf 11879587985)) (node (lf 97318390292621) (lf 8265006121918684200988) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758931085) (lf 8043735281518988918842) (lf 13758931085) (lf 13758931085)) (node (lf 7584211025) (lf 8781532959386884407304) (lf 7584211025) (lf 7584211025))) (node (node (lf 32437673615379) (lf 1035926879402246196) (lf 8191327237512327004198) (lf 32437673615379)) (node (lf 434227) (lf 8264979106917989695528) (lf 434227) (lf 434227)) (node (lf 12617996333166656897094) (lf 8634040108973627719756) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211535) (lf 6272640659568023879692) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 981896878281670732) (lf 8781560015069509140550) (lf 10625756967207516225552)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 1843357) (lf 1008926170010091610) (lf 1843357) (lf 1843357)) (node (lf 3309881) (lf 7305658332095684329492) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 8781587009179482718228) (lf 1204359)) (node (lf 6644129827) (lf 1117009264881107028) (lf 6644129827) (lf 6644129827)) (node (lf 4362592317) (lf 9150449846254446313516) (lf 4362592317) (lf 4362592317)) (node (lf 122610177982622) (lf 8855491120846208843872) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 112711552835717) (lf 3539325) (lf 7969741122048971030554) (lf 112711552835717)) (node (lf 97318121824421) (lf 7084306414808068325404) (lf 97318121824421) (lf 97318121824421)) (node (lf 729159) (lf 8043735278220454035508) (lf 729159) (lf 729159)) (node (lf 925797) (lf 6125039683181291503624) (lf 925797) (lf 925797))) (node (node (lf 46731190509587) (lf 1035920282600914984) (lf 7010555471708161441828) (lf 46731190509587)) (node (lf 12819243183) (lf 8634040082585348653084) (lf 12819243183) (lf 12819243183)) (node (lf 7584096337) (lf 9150666026733141884986) (lf 7584096337) (lf 7584096337)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 981886979388424203) (lf 8781559999676346351658) (lf 33537051025429)) (node (lf 12148162708) (lf 918826689671823400) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 8634040113371674230868) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7969849200743446724620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 7305658333195195957270) (lf 2483134469)) (node (lf 55528894341157) (lf 1008926169741606923) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 963864884968865836) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 909804098395127820) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187979) (lf 837755296490422283) (lf 7453367395972985421850) (lf 1187979)) (node (lf 90068884532266470469812234) (lf 774704904525938716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99739700883462732043010058) (lf 8486484157588052852788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626117) (lf 981879286095626284) (lf 7010528451209908797478) (lf 99516339626117)) (node (lf 91882494649641645491191848) (lf 1080949679992897564) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6107619411) (lf 8855401031261475225664) (lf 6107619411) (lf 6107619411)) (node (lf 16712122584) (lf 7674521151578461880332) (lf 16712122584) (lf 16712122584))) (node (node (lf 10537312397) (lf 954868679756480523) (lf 7453367415764194721854) (lf 10537312397)) (node (lf 991273) (lf 8855401018067335692328) (lf 991273) (lf 991273)) (node (lf 16711885015) (lf 1080980466318475348) (lf 16711885015) (lf 16711885015)) (node (lf 3211559) (lf 8781650055176219508748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3457381) (lf 8191210135125922136086) (lf 188423)) (node (lf 810742502000967812) (lf 1035951068658057312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412128323) (lf 1080958476085919788) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778560549) (lf 5534653800828964536328) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473609) (lf 85768618082315) (lf 8781397864592202580000) (lf 3288473609)) (node (lf 26941055131661) (lf 9150395794262824747036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 8855491096656953032756) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449960527) (lf 8191147077034557440008) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563942549) (lf 918833285130780683) (lf 7969876236634862157862) (lf 14563942549)) (node (lf 132503030833297) (lf 7084360464600666636328) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112149942421) (lf 9150620994035402981440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 6493974566855176880140) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 1053947873035026443) (lf 8781623061066245931070) (lf 14966595743)) (node (lf 105015911211163) (lf 1116985074618499112) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070875) (lf 8634085150467459645526) (lf 14967070875) (lf 14967070875)) (node (lf 3244337) (lf 6051252713483388846100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155211) (lf 3359091) (lf 7969930271034297679894) (lf 1155211)) (node (lf 3288670247) (lf 136348770959460) (lf 3288670247) (lf 3288670247)) (node (lf 6912925767) (lf 8043645206227906461748) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720846502) (lf 5682272789415183171592) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1204243) (lf 837761893560287243) (lf 7969876233336327274528) (lf 1204243)) (node (lf 96768634470540) (lf 8855301932278463594524) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 8191246156226359771144) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 85232590957988797898440714) (lf 1053941278180196404) (lf 7453277332776530870314) (lf 85232590957988797898440714)) (node (lf 12148170915) (lf 8855274917277769089064) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 8486484170782192386124) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 7674593209172499939340) (lf 3178773) (lf 3178773))) (node (node (lf 15100813471) (lf 1053954470104891403) (lf 8191327255104513048646) (lf 15100813471)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 1008926177527169180) (lf 9150593986731289870426) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3473723) (lf 7453250299084138692628) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p39630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eae13f93aaa76345449d7c3ad20b14eb6211917ea7570a1476d53a987520eac82053a78c1230ea40ec80510394e964478792a7470cac068520f8e72483a9d0c0f300e70194039523b809a48ea9cfc1db01a14e760178474a737054c2cc53998442096a9cbc14d0b314e3607982a300d24e3499f5319a6320b02911c08324454e5619386f2a727174491253918dea14ca9c7c0e709fe02f23bdc77b01794e3600c8072a71703cc06852fb81f60342048d2fb01214e262038ae08f0b21cc3c252d980ba02f402e8775111e1d8496c806ea70f18e42cc537188824dc26fdcdfb0c1237529c2c0fb2705203640688179122205a9c1c08306360342267c085099d4e061af80d08fc702f43f18148a6ff2f8c36d8be6a6fb01a418e80d0a6f70c7c20d53798582002c0bc53778d664892269c0850046134a9bac32d08354c7e193931ea683017401c821926820b029b9c05d02914dc635a84c0a6df0f44912536d8eea02f29b5c0bd0eea223c3ed842d0689098613082649103225c4408716a6d3017413d803900dd12262238488a6cf109c1a253658816263a965c011017a4b2c3a9536390961f429b0c3210de5204e4028812a5f74bec05e47778eee02f29afc3210e054c869908124a6274c4c0f9535d81860da29add3110edd0ae61e782b8a6b314fc30185d490f701a443d535780f60ae29aac8a50ff7225c3fd5353a5ce1eba9a8c8730f9d4d3e0f18329082d4d3615d934b811a4d263e8884b0ee54d1e07682f906d14d1603f80ed05f24c0a9a1c1ef086d4d063e8801110961d5a99fc31d04d54cf62ce81590b254cee2008436a673054421b487b863a21ea99bc5d5266b2294420c89710811df63be80bca66720f442b88aa905b225c416533181de1c2a92dc7c924b60cf2997c1e708354cb6304874ca657078c20d532988160fc4993c37b07a94c961bd840b07a94b9607592e4a647200c40488490ba91fe61ea875f8ebe1fe2990c78111221d8a98fc6830de54c761ca8242a63703a497c52b38186031c9595319817a4b2c3e55317911e1f2298ac41d06891f0644587c0a6271ebc988c88b0ec94b56030828125a94c3e45187f8a61b1f2c9758340a61722443b65309a56e0d02912c7170e8a489443f53078e4e4c163a688a18e8a4894450489991321d12981c05301454c0603d806104364bbc15d87bf25ff22443e5420b841610ea97ec06125dd4bee3ba888f0ed54be603f804901454bde5608ad9047e2cea97ac1e700ce0342979c7790179203e445880ea5e31ef4977c21b04c90d0e073850106854bb6046833d0eda4bae44887dca5d3021406852e791161e323f1c78d11161de21a1c0bd0df61df41a187598eb21f8a972c07f03724aca3c4c88f0f114b8e02f803901ba4ad603780bd256a1d82970c8730f314b7e102843aa5bb106c0ee843aa5b7107420952d984ea09aa96bc32908354b5601b806ea5a710b419e52d1911e1ef2967c8910f294b3605e8795259722443bb52c980f60c1c21680e3258f07cc05e92b50f554b164488780a587034c06852c181f2034295fc07f01a14af604284d28f8b1d643e252bb8d724ae64528867912e219a130c7c5017a1d643be425984b200641304195810204440ca52b7817a1f6c95ac88f0ee94ace02880a2a563030c957c0c508354ab6034832910f70884135475d8eba21ea918c04f24614aae0408194882b22943a54413882a033c20952a9841e10ea953c32d0de516de2db873ea54b08ac1168724a547170c39f52a181f2084a41bc8370ebf1d7c449c8930e894a3e94e862a912b11fc2bb462f8e8a18bc9478894a53f18b494ec8510eb71d6c44a8744a537493c0185299826e4a5294bc1eb0c394a561be839ea52718ac948c82d251f225c4285251877a305a3f3c74524a21f9a946c50f0e054a2e1be9289827a0e7a8fec6d708fe47f2943c7310b7e1cfa441c8830e2d4a163d1882f911a20ba941c72f0e794a064238857100149fe415883f914620fa93ec5d50e2e210c4468882a4f715dc4159279914620da93bc3e507ce0e0c1685275911a1f9a939c43924e30d9c1a980d0a4df0c94167526d86460b42935c72b0b4614dc2ab4225844a088c1f4526987ca0fa4933c08304460c9416852658b1a161c08d5263889e132a930c085089e134a92fd25f1e16126c77e525f8962127c77d525d86821ef492dc88f0fb549660f4858d0c31495e035848b0e6612223c7c8730f1d49561be839ca4a71d1442e9251911a2262927c225044e1c92926c06b0915492e0358488a4931cc430b473b80d61cec3978731091d491e19080d0a48b077c30c52438c0e18ba920c63b0a6548fe1b8923d819e084a91dc06501e60a940395239825a0934018459b86421bc2265c085099516562cd871b0b2948de29992358186186a919c06b088e122a918c06501ea01ca917c1df0c76186a916c065091548ae25e92298ba6489e3a2883f244b228c4495223864e0b4a910c229059d216e44b885aa43f0bb490ec7450faa21f444d521b897a176290cc6792425485e45188a099db33b46db85a51bc133b62d485af1b412bae67683ed07f22baa676caff07e633b260ec3f907fe3072562caff07ee2b1290ac37b23c3100c1f683d2a39f47848e7866d22a9484e114832304e54846301853f0ba5483e6a085a71aa5483628d851f1b0d) (ReplayFast.packedGroup 6 0x24603b809084c30184130489780f64d02448c1c725c5223e09c9238911b0c449a842b980f60ae2445c30b26cd222603e9370910703dc91f487d80d64bea43bc1c726e521d6187930080df017403746618e5219820bcc07902f1024e03b8092857f01ec15f42bb80f60aea0bdc07902f5060603c8180811b01dc046448580c612120bec07902f9099603082648293017c0a444bf80fa12fa047c077011d0e6639683988abb1cac2ae455b8e56156a2acc72b0ab10b0603d82c0898301f426045578e56155a15ec07b057905fe03c817e90e730745624871911a220a41dc88d10751fbe44687ee90bb223442e4821912e20823d0c8970f411d5644587548fe7222c3f947b991161ee23c1c88b0f05215e447936c8ea3223c3a84809911e21c2403c809100d200e40488028fdb20243f647d990121f623d4c8090f51215642b8854908f215c423483d90ae20f2419c8571065209e42b88268f4f215c3d3444590fa1112435c87d10d5209643e8824902b21f440a485f90fa217a3abc8a30ead21964518864900b201443b484d900a2132425c84b10e91fde42587f68f77212c3dd47f590e61fd23d8c8730f611d4e44887528f6f22443db4745913e1d12443c89d0e89221644d87448e2f222438b487f910e1c5a405c8850e2d1d5e43f8716888b202c22240118eae00423aac75500211d4e3a980108ea31d44008526d81ba0174989525b80ba071406f8281006e06649895241838a4efa910c069267d16de39885b6a433020c9365213810649ba414c0f50a6502ae03f80aa814f01fc05347cb80d24862135c06904d5133604284cc89a30214268427380d209ca137c06904dd09b6034826c84e301a413842d781060b5a167c083059d0b4604182d085a7020c16947798106488216ac08305a9053e033814e814b01fc05240a380fe028a054c07f015106460408190831f02040c741938102064a246c06b09191db6397873e8687113c925434180d2484a05ec1dd01d201fc0e6805f228e0c1c03d8343083a20a40cb82070f960aec15e800507921db4208888b065a1de43ef916f017a0d0428086f50a6645a23e5c0650f9622443ee87bd068120a60ee804901d21f2603f80a50f1b17d4109434382c645ac0ee80e900ca01fc08281cd00be451c183807b067a1f7c44580d10f1a0cb40a4916f0ade0d0c8b691690e0a49023dec6f922de1e0619680d08edb04143c18765876a0492244c8290eda45448d390b9230e0c2403c821b0f0243bc07184891f360b7c13f842d0f2512268d3878121de038c85c81c5230e086c03c830900c2394c03f87c91dca0a04215900700a205548e9842d0f260b6425991d101de12240518765032e222c3d781f28f27496c15d442b8502038c0e2821b00f20c24030810303324f0401b92d508561d8444787510f261ef400893bf02f64bbc327854126dd1f2603f91a70f0243bc07190b9038a461c10d8079061203a40248153200e10b40cc81f30f6221cc3e782bb05b24be42fe80a68f03461c10d90b900f2469c1848151200e1e047cd80d905be00f40ce934c8f0342e40a890070206461c10d8079234e0c240308e5300fe03ac0ab8ee501be0a0401b92d50ec21d8c44788910ea21ef43e4878100224bbc15d864f074a0b6416d82dd2252014c051879b832e1dd6093853b24491db6414879b27764ee4185876d0eea427474d8f53214a423c140807705be086c15d92eb27611dd61d48774a6274c4c037477580f20c2c8a18ec521b63df41e780df033600d416f934a8edb4f1c8528f8902a23ffc0ce91431daa0a0406f8061039e01e401b830b25aa1d843b18765111e224444587750eda1f7c05e808f27664eb41a253b389aa1bd428993b323314f1e0a8830b00f64f1c7ed909d1d363d4c10d82df05764f2e3e6888b0eca4ef29e3c1510616073c1e783a9278d4f2673e819d1cdd4f1e03d8f7d1ff20b7c081819d057a1e640bc53bba7764ee29dfc079020606640bc53bba7764efa9e2c65700614f0e279852ea783037c0cc931325a94efe1d491428fab21f43ea53bb8f3620a49dd83a906163b1484e90db01be073c1e78427277e3fe40aa84b722d54efe0cc9378a7770ea49dd53bd81be4b529ddc0eb00f60c2c3cd88291d8a427402e80df039e0f3c0a88ff9052e00dc081806f0ec2223c3c987c902f2065c981479b8f364ee61d491468f3720a41d4879aa76f4edc0cd81991e4d4ede7b3819d1fd51f4603d83cf05821f44425877326a2000c04653b18616038c213833ca6a301ec0e783cf26a205e23cdc30b2286427403d81cf079e055c86d80e3276e3df416f819b057a1f4442587730f364ec29dbc42701c60f3c0e7830b01d24edc16c92f9032e4de60f9879580f61ec43d6887311221f3c3ca9378a76f0c2c1e780e3084e073c03d82bd0f9622443d6815303e606647fc52eba5d61f2a9a5d34b05794ec6046800302f14e3e03d80e90f5e1f340f982bb032e0b6497c52f18c764912414d3a92761122606f806f007646fc03f82d9014e135427991d10a46127425991d52392474c035857d0911123e0308489091e1d84331888f25e11226037803b091246fa291d38f09fe189c3ba888f0f5620a40fb83350a45122e00f802d09154c0e03d807f05820af410c82d9260644529dac06b091d4d461608799a6a21e629d9c0f90a5d)) (q (ReplayFast.packedGroup 6 0x53a3ccc1790f320b02724c21d040e4be486a80531c9202f410d8061060e01ec2448feb02064ef401b87610ec64b4498b8751258a4bf415d82c10c9e0b6416e83d125c61dd29b6c7bd01454b8e1e481972562028a10ec207017a0874244433fa49e097a10ec0eb03ba037c10e92e5037205440af82d926da10741d69079089a12cc241421d843a014c075821b060e4b8c3df87c525fe1da415d93bd25b20b6405383ad09e63f3c80a8159067d4b8e10e805301d6086c18392fd0cc60eb43cd8e4b8ec24c5c9e082ba8f374ef43cd81591f9d1e6e9de92d9202e12849199012843b4be410d8061060e01ec1d6903d02b2054489d821d1fe20b6416e8103277a00dc3b087630ea24b4496292fd074a193c3cd8055095a44c23cdce4b01d61e6c05152d981be4ef4037803b20190cfe2599016843b037c10d83070c1a0aec9e58ff0840f02f410e80d9040e3d9c737833b82ae4f5219bc1511e4d081e10e80b301a602f4183848900fe081c7548065067621d497e83370f8e2014371910b065a4f0c068433b80ca198c33486672206442c196848d01a205343e4420781a602f49e992d900a64f0424480bd27a64b640738f0303ba02bc069821b060e0aec3e792ff25c21f741d68e8b02a239f40818207067e1074226819725c5081e0738f0303ba02bc06986f506764f640cb8207040a05e41e48411065a14c405086cd18354f6602993d0a5b34b649e68e7ca5b34b6475a53d381ce034c05e81bd02ae120c02493d189ea0292241c3ad20ed087605e821b060e08742418f671d520b7c15d93630ee64f447b393b7279e3faa241c21b00c20c1c03d93d31cde0b7c43a82bb0cc61f349b192e70ee64f5c0a88e8b039a04140a4877d0ad2120c77c93b5087a111c00880411ddd4f5e73793c9279e39f29e9c15d02ae4f5416f93d2a7ab0eb479e53d384360c1c15d93630ee60eb47e78f3d007a067404653cf807a023210ec0bd043a4f3c75493d182a61f229e7c15d279b05441d68e8a843b02f410d8489043a3aa40748049279a4d04986c307261a0aea9e6c04901d24cfc7f5821b009203a4032807f00c20c1c03d82d910ea0aec3e6936327864f1c9e6877d014a07440e69109206617dc2f892590cd2440a9e6c10301d2019403f93c70efa07440e69109206617d42f784f724b243ec8818045087e1d529e3c6d901a20cb488553c383ce1f261d69032843b02f424480eb043a39f496c8eb500a61f249e0c2d9037a028a3e4d2d91d6a086c03d8793083a06f402980eb03ba1f229dfc32d0831087610e82d9037a4c6a9ddd22d20d9494e9298660a7730eb47e753b3865a104210ec489017a086c183807b10ea0aec3c987cd0f0608741d683b52602040c09280450cc619a40ab9065246641b2980c1571f9d087610d807b0f26107402480eb03ba065c3e440bd817a436c10e930104ea0a2c88a804d085a038c0e28307275a3df40cd81f30f5a4c2c97f82df011a001415d53ad81d201ca9b7c105038a1dac3b893a50f6205e40f983c911371074208456b907e18142e9421d817a436c071821d1d8a15ac07181c5085a0e9c88a805326ce3fe49b682d926de00ec8ad889b032e028c077934d22d14dce3b087670ed2215c3d8875926e307dc28b8344913710b4071830703e61ecc3ac83450dea014c9a6889aa6df0174071830700f601bc93687610ece1da40cb88570f621d6405181f7068a03bc28b9168a6db0c1c03d833d0f261f7c00292eca6cf07140cc803724d94d4627980a6a69b12cc24e916b22c24d2e2b19349888e11ca44dd16901de4f0a306c21900724bba10ec0bd21b6038c244821d0ad73df40cd842d05be0c1c03d889b000a1e4a15ec03f0432087e04693490575087686d80e3038a3934183807f01d210b49a5811d02c2054c8b59041020a087416c931b032e07cc3d687b3259e1d640bd860d0689087608280e3085a0e9c0e2830700f60cf43c987df0fba1f8410e821f25ce1fcc97f87b102920af40fb856b079a16a43ab83c70fca0e629a5d0db085a012407480e3038a0c1c7fc819903e61ecc3ac833d26830b6499fd31b0f7b17f4053460d81c610b40f987af25ce019402f8149259218348b681eb0f794c4e16c819726350e9e03d82db04321e4a05ec0bd1efa0b7c06c83a7260205747fc819d020600f4046876f0f060edc09243a79efa036416f8307074e3fe40ce803d11363df47fc803d01b20674046876f0f06040c3b243a79efa036416f8e4d060e0574762803502a2057c037904122d61d840e681050f124c5c1d38149057a0aec2b583cd043e4892980c2971d89113632082128897113422587248f1b03ac20e8205067a0b6405140bd817a3b1414b80bd1d8a037c075848925f2445402993011ff206e4052878d02be01bc8b5803b0966456c2799168a603445406f803700de06f43c6c7690eb2014c07581dd060e028c05282d9067a10743c652f981be0c1c01c82db04324bbe15d87cd25db4c4403740bd853212240de80bca5c705e41e48412a5b30c1c16d804325a902f60ae8ff9009203ac98d80a505b2055c82080bd01ce13d48b452d584320e5415d926f84861ee43e6523f91421d2291cc19d113d307642a862a958b03e429648a389be209c443489f8206223244ec06925b1148e07385228f270c1c3c947d186221f4244dc07725d9) (q (ReplayFast.packedGroup 6 0x1d8c962844d03a246740ac815123363ffc081819d024e15548c88ed520f212848ca478d888e492a226c27f1daa00d40378763258a4c2c3b093a506120eb4825807900c2100442b815902a2466c7ff8103033a05ec0bc8125024e023c29c83ef071a15541e987ff1002209442384df09fe174a131c207017a0c24852827f0db23b541d6904b00ce12240ee807f01d641b472480b903a246743c0919f02a23ffc01b93bd0ec21d8c3b488090eb21e34852810301d601e418482630dc61bec8cc922f0be21132131c0610cc6098c3368753232a10f488350cb8612199c37c86e2a17f0e943db92c500c2085c1ca824704ca1d4c094864908c219b429d8445888a202a836c07900c200cc028805300aa01bc7ff911b23221d8c0818217072a4b143db8753025211841234e4981d601fc184827f075a412c03381dd00f201840a88fff02064ef43b08769274a215c3ac93e10f1a03448cc832d233e1434285919d232a18ec2c68e492489405e1ca808d024a1e0c3b74e4b875a412a3c9c6510d051b6605e820708570eb41d3c1572095081e05e821b06120e9c16f82bb0f9a4c4406c808700f6081c13f8793085a0eb4847902b02a24f0c0ab8e9a840f02f410d8309074e0b7c15d87cf0f62036410381c5033610b40f943a7817a10ac13f8f53043601ec2448e4b01c610b41d3879321260b6402986d9038e40ac80b8e9b217e4f0407790c502aa41b285fc6d9038609fc10d80e300f610b43c982d9074e424c1848fdb277a1d8498b82c107924abc029936ca02f01ec3c982d926360e9c849805301d21ef236cc0e304fe10b41d3909300a6086c03d879305b21b6474d90171fb64c5406280c301de431496c84b300de431c01d849d217e4d2c860501781c60c240308037277a49b43b087670ed2065c42b87b10eb2028c0fb834501de145c86246d984fe086c071807b085a1e4c16c807f0612018403280e926364e3c0cb87c1259207cc97e83ad0f6640ac3ac81e7068a034436c832d2195392e05e842b211e405c2158f53211e02f413f85231d364be4849805301d6086c1848fdb1c964ef2836c4b3218d405e0a883ad2055157e2c6848c8a470eb40ab902a885702f424482070a4638fc9ea855f1cde10ac7938155096e3ed22afd3d503ce07140f7855f1137054c9db455f84fe038c21681ef0612018496481f30f5e1ecc3d587c10eb24bf41a286d91f720cb421d93d28a47081c05e848927b6226c140807f038a038c10d807b202e01441d6842d0f260b6498a80c1018a030c077855f09664b64291806f00761274836815523d248148fa9079888e4fe2836d06520da4d2c83c455fa0ee04242af81552405157e14092f92272038c9ff806f007612848f391f3088e495c9a480310abe493a9ffc21b06124fae3b0931726e70b049b8c3c908354c5602893c0a5b3038c03d830900c24dc280bc28125f20714071821b00f60c24030842d075a496c3c98fcf1fe20b640338053262a03bc80a84b3202e148c80c937325b1148e10d80e300f61e4c18480610a46189c9f581f6a62b10b403f80a3014e065c964926d262a00ec279900c9137038c13f842d074e3ad4029821b00f61e4c16c81c506120eb474593ff032e06640518e7d01de3c0c0aa8f050c5207dc3d7889b0f821bd437d92fd1e12198c9ef53ff885a09fc071830900c24b240f987af0f661f043ac92fd068a198c36c86f527be3c229edc0e9017a09fc9ed42bd85c60af210fc03501aa087a9fec103248204949fdc37907a502f684e80bd22854fe62c6924aa7ef03bc187821b00c200cc01d91ab09e6029c16c82bb10ea4bfc3318777246611f48d753e7806e03740e28079061e4d9c037841d0ec24f9c06293d2a7eb03ac25784b7235646cc27986430a594f9e070830f00c201bc3b093d310ae03349f34e499c92084a9f0d3e109fa01ac8ca53d181de06fc9e853718ec21d9c3b4885727a61ec43ac841d26e14fce9e98760a5b34b6424e901327e3111c2be924aa7df111c23753ed805e11c29f5c0d300c20c1c03d87ab1136144c42b53e9a49e096a9a9c6250ade07d49a98148a4bb0c2433386f924ba09929f3c4ff27ce07ac8da53e78a024f8a9f2c66727c71e048db53e189fe4f840f5919ca7c31404068832d233d1c5e4018716a7bf0cb437853db840e02f410d804927b64f7616c936ca7b7038c03d842d0f254c5680a84ff0a02406480d92ef83d61e0244dc0c3018a0c1c3d987ab0eb24c549e947758f9e1ec444d81f2840f02f413f8206843b0b640534207817a086c183820701be08743ba92ef1ecd4f660a893d4a7a7086c98b93cb85824f1e1e48410a787037c9de806f006a3c9a3bac21d040e037c05e821b060e1dd40a893d525df0b7c01a92eea213158c239479b896e12d47da86431f651dd610e820701be02f410d8061060e01ec1d6879b05ba0b7c71f8f27020600dc9de87610ec64c4496893170ea24b1497e82c10c9e0e943ba8663087a12049268faa8eeb4bcc0b88774a20f16349da479b84360c1c43a82bb0cc61f34988879a9c9317240cb817a843b087410380bd091239241d69033221203bc88281550966441a884c3ad2066042497c90d500a601fc0aa910722120b649e0c1bf014544260f3806701be086c030830700f621d415d930d26c64f1c3be81d10942442488192e38b1a) (ReplayFast.packedGroup 6 0x28c052806f05b21d843b1860d262e1edc18882bf048a45441e4817502e61d4420983550bf217bc27b8ba708c2456a22ec045017a450c84e91b108ba42fa8dbc2ab06d11e5e0de934488bb03b4762845d03723fe40818037111a46cc10c8797222a4c4402982f900de029c070916909e612bc8ad51b3879e073c0bc51b1808a02f48a1909d032e117485fd151112f0c7c3dcc43103ba106222ecec5268a445401c80ed06220f3c98187cd262201bc070916908ba3fe402893d088bb4c0c3e687b900720864081839525aa225c12382d908ba028c02a915a817b011405e8293217d46be18883cf084a405a8d5d3c702f145ae079804900e5400e20780d089131b3c3908227073e097205ed09d2286400c86d80bd1efa011424490be8edf009c45a813704b9122606b819b038a086401f82e3011a1dbc3b887b90f62090c1da81f2817b011484e91432006436c05e91510092122405880e522d24f448bf9115009203cc7fc879180864d0496a478b863e07ac97d4489a2fe445403f81c501e601943c58489062645bc8d58ff902a60584820916b020a4d4c3c851ab8432040c0218395043a1dfc3c393a50f7649041598242a2ff012407987bda68a1eb617c87bc89131e2c03f831f038a03cc03287ad1ff2054c0b0904122d604149a984888f5b086402481c501e639340818043072a08743cc92d50efe1e1c96283cd05b21e249d287bb0f5a029c0bd824703ea224c41f92110cbe05248ad904109e6056c8b4862922d51e2e03f831f038a03cc032819703324c6c9a28ff905b244540a98161043241048b5810522fe02ec189916f0f161e46977916c8f1704140e2856f0c4a05243c5879125fe213415f81750c2145fe15d87cd25ce05242b78489891203428a3c6f10dde157e32886ce817b0c441e78425017a3df40cd80d7202d02f68bf914700920f3c08192410abe22343cb9115042a00143c182a5017945fe0cc91479ff2414e0a993a8a02f07149bc5003808a450c84e900303ba414c7be816302ae05748208ff9202e02c417490bea1cf1d0454842e9807a0ba280bc19d020a45ac18f80f300ca405c88a82a50e821ce449680d0a02f00f41719016a17f48ec88a5053863e03cc82950b1854a4d1a829c06503ba4afa801d1511db7055c9d4455f84320c440818043111a4c4c96a448983d645b205ec12505f20e2412b4045817a42c403c917f228e0c3c0308489008a3b6c9d583ad20a6079c2af90e7038a03748018f93006a066c037926d0ec21d8c3b3841d10ae4c2c3d893d3011e07d406284d50c42144429691b0a007079c03f90bf01de46c49f384b3200605548d950bf80fe03740e281e700ce01e41878061235646bc85f88570ec201bc9fb849d236146ae03f80dd038a01e41878061235646c49fb86d900de46dc3b091f310ad46ae0f393e720060424259814f0b0a46ca890c109029d157e8bf83ad20a6157c07080d523624fd47c9455f843601e418780610abe3e4c01a806f0ec21d8c98b930b258a0aec17181512242400c081819d0ea2049c047843d0aa2135422f91ab236b016c237455f83ce019c10d830f00c201fc07591f50cc648148da87810abe46dc33691aea40b03ac03f807903a2481428693e2a40b1ddc42b92ff0ec20aec03782d9006e4b9480151f5861e21d497e82d90f8a4b943b49003006e01ba8f9c30f017214349fb91b500de157c3b08663233f4b4497e46d983ce019c3c04045817a451c14380bd0db2439c8a3917f0912011406980d71f26012403f917f075a414c0f3806527ca4f7443a473b84360c3c0308043043a1dfc968875125fa10f4131c663249901168a390b1075a414c87381c5043601e4187806102a6056c80191b3020606643cc83c9233e0704022815b236603d48d88629094a12640fa91ab235e1eac223885704c6492a022c1532006056c8d9919f1f2600f4032830f0e76011424f91ae8e7701843bb8857258a1eac09385ad03e901168d98739008a00a439d88f4a33f079c032821b061e018403f80e9233e46bc022885704c21eac33181f50abe18948da404583ce086c187806101a20cb48db850d236a157c2c6866324964bf421e84470f7e1d4c02291aaa33f086c1878061217e215c13087ab0cda07cc8db841d276542fe28593e2a0f307d40478e49a6161eb2404c04d00e51b6605e9147075a055c82942e985c64b52131c4fd09fe46bc2c691b4843b010c1ca8124840f112c23940bd817a081c13f90a50912098c87181c5085a0ba476a821d1f12144e01a819b24d90876184827f01c6071421683ad2096496c7ff83a5233241b410e43a5896605548cd421d81c603bc1d2819703e649b43d9803b0eb2464419e84f304390e9607780a3014a0b64279833d23221f7c01d92ec85d3438c8528401074a429487180e3061209fc21683ad209607140cd81f30f5e1e0c3d6930b259e018403c87ab10ae1ecc3ac8345067a0ba40cd815302b63ffc8cd8103007a4ff404781270ffe144c2aa882509bd11363af83d2874b3e24074807f061209fc21683ad2096079c03281c501c601e47288401074a054c7ff8103033207cc3d787ad0f661f04967875924820cf41f883d301a21ffc19687d5233e0bc402190be84c702f4103826301be10ac76a4263891202f4103827f214a1b6476a83ad2096098c7c4803500de)))) (q (q (ReplayFast.packedGroup 6 0x79c20c473b802a009c3bf876b1cde0af475a8e7d27ae040c01e82d9024a0e2412f41298862079c18f830f032e05440ac8e7d27923c1408193451d6a09e4021839527a64b543bf82d90252028c2aa80551ddd05ce1878173010e1cec83d889b057a0a1c0f3831f21b6445603282a5009a1dbc06850db83ce019418f80d102a6056c0e0913b0e7212ac24f88f5226244dc3b692329137021c44d507b8e760c3c83d82bd247642fa3b7c8b50ede070285fc3ad207941ee0cd87c88e77055c0ee8431063e0c3c9e9876b08ba0af43ca903d054a05741b48fcf05b24f3a22ec19d02ba4ee20b9c45d02e642fc83d845d217e079c032831f00f6226c068815302b607047938fb5116a040c1528f710e76127c7d550bf83ce019418f92be82e705cc9ea507b84f248ec7b8482984f24352122c279207905ce03f8ff900ca0c7c187821b00f601840b983ad20660344122877d0ef64d8c3d882c103e60f2496d424583d641ec28684ff20fa120c38088290bea14ba0b9c0491ff20c7c187821b00f601840cb8173014a091416c81eb05764bfc3bb83ad20f613fc858c4f509053fe60e281cd206511760ab845c8fa30c3c10d807b00c21df49b193ca8f2b0774218831f061e086c0e681050ad74f1c3cc445d83ba0c7c9ea824580ca4afa05ec00b061e086c03d8061008a02f407980ed01ee03ec74d8ee51d5239bc12b8f03079e066c3ca8799058209140fa800325fe1dac3bb8511011d02f600580bd02fb0ea485c410782a63f6a05ec00b061e086c03d8061008a02f422e82571ff242c471b8ee51d520f3c44687d10f2a0b0408382e503ea1f3c97f92e10eee224c2b5817ca1630c3c15e90b1247644a2858c21b24720ec486d4ff9810e066c9db8ea921de0ec40a9903288bb086c22e8ee524720ec485f445d9ff2086c91c845ca13b021c0ce86051dca4f241d881511d15181622e815d200d11761d8815702ba3f3a05ec00b061e086c03d8061008a02f422e8257213a3b947378ea9079e0ec403f879505823a2c0fa87cf25fe019c31092e10eee05f42e486051e0e07a492c80d11df20c842858f08a13b42747cd91af1ecd4276005804522a2054c12b911521de0124187821b200e040c84e91d7064242c49a082baa1631f343e787830f6208740f99129083a42c284ed115200e040c0248073061e09d4152909ca2a34ebc88ac21b111a0ec408190dba1b6054c8d78feaa1b746bc819445d817a002c10d845d1dca22341d88103217f3a2c0a88e7c9c9b39347fc509da2520874333919f0efd410613a80729ff3055c9d74e4d843622341d88103260102f6022800b061e086c03d8061017a393412b8ff91dca39bc1e7807f05824bfc3bb83b11d16019c06881e91e0e13fc2868f031e121c048a34ff9875243bc0cc90071db7054c9d74e4d817a002c22e8ee51cde01fc1d88e8b08c3019c9cf445d8016055c9d493ae817b065c0058045064202f422e8ee51cde0f3c9a281731d6a0d241f386cd04f22df222ec45d1f364edc1d881531e7911760cb846084af073c0e290ee82e7065c98d80a31d5201440cc8e7c817b011419080cf061e086c03d806104ae084c05e863b02e63b947848f07079e073c286931882e701140ab846127523e6a05ec045064201ec22e817308c23b9405e8f0888c34c6c024834900e511768e88edb1e05095e1a5825707523e6a12bd31b043f0ea4772417380f63e6c7dc80bd879e073c28093188017011484e9143017a3b140b98f7d04ae0c7c22e91ab21b646c4005821f01f642fa10fc31322de071406a80351c9a45443b087630ece4e9498587b1011a07d416c82e505660dbc0bc817d11261c04083883f22d2189c2e9400b808a42748a180bd1d8a05cc7be82572356436c8d881c508ba0c7c06a82bd222a002c06180fb22d2035401a8461095212747fc915b22c2040c02d84470f7211c43b584d5011d002e8a18045213a02f476281731efa095c22e80d52356436c0e2803500ba01e400587610ec61d9c42b930b0f62023c0fa84d50c4214442969168801746c40e2845d063e035401a805d00f201bc8a8827522de0da416c821f011a002c3b58771274a215c3d8817b0a1a142c0fa85c922da458431081eb24b24dbc82051b1838a117401a841d053a49b28d5c045112e095a8a8c06f04ea0dc438090bf896a45a243bc6490cc11ee69d291aa88bb0c7c0cd87b921b5095e05e8ec502e63df406a803522864274022915106220f3c0e7845d057a091415f8795222a1dac13a808d011e0b6426a82571ff211848b4887701f6436c0fa86210a5921de05e8ec52286454418881731efa035422e82bd222a00d484e8245057e09d43b5808f011a0b6412b8ff908c245a426a80450f5b03dc320852c88c3015c254934d22b5095e122877f020648e40928127042a0e24231825700b6456a22ec173213a3df40cd90db033a3fe48a88151275105ce05e8ec5008a03b40b98291222a4d1402987ac82e70114076807f017a3b1484e914308ba436c06e8173057e454418f8461007200dc88a8ff9037e4d12230c0dd038a49b4037841d0ec21d9c3c493a50f6207d497a9041020a21dc0bc817b0c060f248b681eb08210afe122876100de000c002888c848b0f3c18893a5262e46cc00582c082e70374076805d00f2065c0cc93451ff2445402882190072) (q (ReplayFast.packedGroup 6 0x664414412584f23fc2084c08f032e4274084812502ae39ba092d34502ae09e475a410982124d149d783b1048904267cd83b11e79023e0cb821f021242740479345067504261d48124811f087c0cb909d011e055c85f810927aa010c98d817785b24b520b9ce7d03323aa20b8d03303323f3a092d007033243ba084cee507623a2a047c6051cf9000e0058045065e000c72890a5011e05cc14281251ffe04240b88f89006a01bc3b1930b075a023482581770466054487181c50a2610a490f417780060114005808f02e604947ff90a5050a05c47c4803500de0eb482581090ec64c2c04682d900da054487181c50a2610740bb80fb074a46620bbc31f236d05c618f807f01da0eb497a904a821304947ff90a5032e04247c4819b21c605447254109824a3ffc14290a501da41b49a280a3014a446c16c821700724da43b187b7075a090c8258389021217e40a24125850a1004852832f020600dc03787610ec64e9498592c502e2041c092812707260e340bb8f89011a0bb43e9930f107e0f4c0bc817f03a214e42e94177a14a0a1401b806f0ec64b140b8810722360eb482581e7063e1e5c8719367083a10620b8c285006e01bc3b187b7032e06747c480ed20da4d14051911b05b2085c98e40bd8752461a047c0030016011476a817302e20c7c76a80f3214a095c7c4808f017a0da41808177009a42947c4824709122aac21581c0848f06740cd8fff02ba438a05ed0a51f120c7c079841d0862438c0e2819b03e61ebc3c183ad2096079c0a991151ffe041c88d408f854a446c1d6904b017a00fc10b807900c2040c1ca819d020e1dfc3c387850ea21eec3b8843d048e023c32f84d52322013c238425784ae45ac76a42579daa429412b82bf038a07341d390e2857f3b548bf911b1c96079c15f80bd063e040c10e87b90efd0afe0ab90e3033202f212bced5009203cc1aa933e82ef0eb40a9904a82e309e40b841738006461c1d4800a82e348ec88d41078206087205ec1531ffd000e0058045000602f408381711ea60a1401a8e4708020c3c10d806f0ec24c5c16082bb07e20dec3fc4171820e03b403f831f075a4bd48154107850a05c40e281c3063e0c3c10d810702e63d9c01a93eb00dd05ce0b9810782e2074403f817704ae041c03383370f1612d415f43378f2e44f215fc7972271095e076807f063e4bd47fc417783860c7c187821b27d64da20b8c28502e20c7c0bb82570186086c18782bf26e5095e10d830f057e0aec16083c9063e4cbc12b42bd8fce0e6212bc30f05b2095c3b092d125fa1d9c3d887632616018403d885727aa1f2401a8513033610740fa808f06de14442418701075a199c83e425780de00ec01a8fa327aa128c25b8fab1f6a111c2c2924a82ef05c40b9c31f061e10c40ee93d30ec201bc01a8037066e4f520b8c171050a0c7c03f80ed061e05cc3b092f504364c5c15d82d905820f243b387b10f9205dc22293b882ef0c7c07680510146065c0f9841d082206fc9594173850a4da4037803301da1ef4076807f063e4bd485f4171863e0c3c21881dd27e60774076807f063e4da40688067020f1e5c85f40bd817a05f400540bd8006002c02280bd01da03dc07d810721de474414283ad088a12cc82c900702aa474a083c257061e086c1e782c1050a0afa05ec00300160a14001800b061e086c03d8061008a041c0b981cf04ae02f47cd803500de1d843b1931726164b1416082bb02e205dc1718151011e1d44894900709aa10f4093855108be46d48df40bd839e394c12b830f043601ec030832f010e02f49729007020600dc03787610ec64b4498b8751258a4bf416082bb0c9e0f441e68171024e14ec3ab87d3043a0bca0b9c0450016000c083830f043601ec03082bd057e0b041e783d11ca63e6c01a806f0ec21d8c3b392d110ae4c2c96287b125fa05cc803815121de066c04781f509aa188428891d10a621c0433391d682e74e940b942bf861e01ec03087cd25fe4c443e0877700de4bf401d803508fa198c7d192331f550af6022800b0006041c18782bd017a0afc8778445262a401a222c10326ce00dc0cc806f0ec64b143b242bf80fe019c187821b00f601840ed92e5200e040c01b806f0ec24b4442b875125fa10f424080d123920c8424791d70b1a14348ea42bd861e086c03d8061079e0afc16081970f9a4bfc9a293110f821ddc9b4806f25fa00ec23e8663226248cc89b4173820606743a8817b011e049c32784810a82117c2224107861e086c1d69059079e0afc16081970f9a4c449b4806f207a00d49a28f3c817b0b6417c860d2251000e0058045017a000c74d8173075a40ac07981e700ca0c7c18780d100fe3d4c0839093054a055c0a98fdb211e01fc7a981c1034222d2083c2e9020d05ce13c923b2125000e18f8003018603cc07680f701f639bc7548f0303360eb474581c5061e05cc20e93d30fa21eac27e84ff03ea3be478386210b1a18720b9c30f26e2405a001c28702e641ec75481c5061e0eb474581e700ce0c7c95f8e6f03360af40688eb5002a00a43b780030ed610749e9836f0f561cec0fa81551e0a1ce43148f030e021b34873476b838a0c3c0f987af0f824bf43318669249a3be2001c19b038a0c7c187821b05b20d5415d93d30eea1dac1e4808d00061e6283dc173063e10c41d68e8b1137) (ReplayFast.packedGroup 6 0x4932247c07900fa01dc4468a61091e28642fc85ed13fa1f44524488d8be6123c50c48758e5620a6270855c88ef0164238446d88da006c23b47f981de029a270c833110d123e3b58a8909c2298424785f5108627f44178463105113863b58a8900f201f403b87f904ae29242f789fd0a32118c2708823105e20a69358a3510231cc439f47f980fa01dc42288250ff229242f789fd0a32118c27047f9908620bc2d685390aae119c53847d18a321d94422882509c51f3e41284e48f9b181c31647c9830e1efe1be83e88f7b1c442ab47b988d213922edc60f0bb51e6e20283d68f330df41d046bd9126219435e479786c61c123cac5430acd1e46442878790d61afa3c2c37d0f070b241f4477f8daa1af23bac4e30d7e1dce432881e8ee320b4304876f90a218aa3b5c6a314e11d9630385d68eab095c39dc5390e2f210c337c82f0ab1193e1b1843a8c1b0c9420b46058f521d122e6c865112515ae1a693808a830cd417745238faa1ffa289c1230351123e03c807d0bd617cc247451186ba10ea247ca4904ae2862241c35d0871120616486ca88fb224c1bc930f07b111ee16483e288bf1464271445d87fe0ff44a38979088b0b24221c37d07c510fe1ae870688570de41ec43d184460b421d3ca81071a29c21d2c07d00ee0cda1c6c07d00f609e219dc35508690cde28e84e285d301e403b82c187f20afe0f881a6857721449a1862c84f3192c35f42578a721762123c32507be4caa122c8250f49087e0308811101e1f1497981f5800e09920f9c07d0a0e215a0dcc1f31c9202320bec055014905e62fa84ce82ef05e40e6817682f305e481481d5217905e60e981cf03ae40b20bbc1d1039e417a0b9c6510d9104a60948ea901aa3d9a094c0dd01ae39ba093c0490149041e0f08111031d02f60468e4903e902c608b837d031d02be0a7858102d902b612c825b06fe0e7a049c2db04324c32047c6592789011633786750e49002e22984510e49000e022800b0006023c0498ed501ba038406a90e323323e2403f80bd063e077443e84a32329024e0478003015a02bc058800b008a024c871810701ca466406b8f8900924f42083d0e3214a39440308fff2476040c0cc911b042e010c08383950efe1e1c9d292d10ea21eec920817b0a8209e410b82650c9e090c1bd83f107521c5c1e94093801610ac047c0030016011404780dd01c20354049908f218a3d4c03f817d063e077443e84a32181024e001808f01aa037405780b101a6002c02280931ece4f64793810307523e6c0ee8431063e086c09381970ad5049e0ee84310f36084a049c003011e038406e80d30016024c028812727a24412093c0510372054485880a48127000c047800b008a024c142831f00fe038406e821b015a02c40698061112e3fac8828103006e1f240f386d910fa442c881866d25fa21d43df82d90ea610fc87d805526a10496225846e8127000c04780dd0016086c05680af01620184022809321de3fac1e78103006e0b043cc87cd032e1f043aa9345087a435413d92fd08f6198c92691028127023c00582850006023c07080b101a6002c0228093024a00dc1d4812900a644a496a82d9037a049a094c0b101a606f49a280a302ee44a2093c4f5015104961d4900681270ea48e8408f8006002c022808f1d36024c7a980d70a46423a049c0490126057484780e527a24312049c049025245fc8498fdb008602c406992d505b20912047c003001601140478093024a049c73780d7279a3aa2093c15d02a6049a092c093024a01441d68e8b02a23aa407293d11e0504960a981248253034c820412581a6049402887c901ca4f442414093863e086c05780b10252024c73e93c91cde040c06b87991d520f240b8c43103ba105a049c31f043602b405780b101a6018404993b702f2040c3cc83d1079a0a1c09381e7222a05c406b8e3f1ee2010c083877f274a4b443a8817b25fa1504327922482e33d9c17490d4824f4f5406b87c88127055c218831f043602b405880d300c205c413a836905b20aec3e693630f061dcc9dc810327aa036c0ce803d0f2a049c3aa809320ee117c918906482e302c49ea845d0f2a3f3c174923b207904a618f821b016602bc05880d300fe05c471b8e7d020604a40b98ea90f3203941e883cd1e060a1c1d68e8b00ce079c36c878b10fa3c247838ef90cda4bf43df87c7259e204c0bd860f0b9a1214221922482530c7c21881dd0f2e3ad49e983ad0efe3a2c0948106843b21c40bfc8430ba505c606980492082034c058812500fe0c7c10d817103ce05fc072821f0db221f412282d9057621d43e792e1048e10441e492410439091e024835500e50916024933e843f012405880d3202a45fc3c89138843b406c336901282ff01247f5917f0f2243520b8c21b015a02c4030923b217e05c41d68fcf020e040c021877f25a21d4497e843d0cc619a49dd4171875a05c2092c06500fe0c7c084c1dd01a1023e005808f043e414c76d408f8016086c00180ad0162034c022808f021204940bf83a9200e43bc08180e523a248ec89482790092086c030804325aa087416c877f014e4b443a884f325fa10f48df8663245a10fc8e4417f82f2040c4468f9b01ae43ba0bccfeb01ae3c9a092c00b0436011400180b1011e3934084cee5113e39f2047c197011e04249db9345024a))) (q (ReplayFast.packedGroup 6 0x1fc0408f4d01aa00f404190a300520c3c142821b00de1d8496882650cc6128492690b693a300940638e3d07e627440a74e41a012102443c90a5004a031c0a780c908224a1c47a8e3d11ea0fcc1bd8e4110060f544e8c17514ae22844e84e4187e61d124e8c0850102274271ec07f01021cac3968e3d1c8a288c4c6819d027a39027e8c07f010242147e881a11e8d390e041808107b2390c3af50c790d61ffa7e9c07f010602047a4908703423f4a861c86b0d751026852840b081125362e686ba881321e48528409129a0dec393807f010642a485f88b705fe0d541df88b4a17f0dec06480850106424447590b1a28e1b32854c0850106427c45b83f1212223ac36686d30829427e03f808306ba0bfa848c3f120ed253620490a5018e032420d894c93c305d4526494d929a0fcc3938025018e053c042808106f61d6c3a288a510060f540ba83b912da27462a385e90c021d324a6c085010610dc21a8151073e0e8c1bd87210d9e2534127835d138327041df891a93831a9434e8926929b0054013825b06c627044a6869d128927061f989c1151a1a7453a49c18e4e41da463c24f0601102643c88c7018e03242088879214a00940a7808501020fcc20489e10a8e17a43009306937b01fc040895d9d3a427a204c3f306f60094063814f010a01fc04081751e9a42e41ea87fd105e0ef44ae89d10b7a17cc2fa8409138226f408e853909b6156a4e8c07f01023d3406380bf0426274484481a11faa055409e90ff1381402620590a491fb0ee41df88fc9ec340240ce8f9e9d3b42c47f2819d1ec1102620483bd0b622702204c8c7010602040ba9091215242ec0ab831108123a7284fd0bf21113f7640193249d3b0324042807f00ea009c0408fdd218e3d5c74e83bf075200f402e80d500de427c3b0827303e6215c86785030cf2430a881c0d5264201ba848c07f010242447ee5101a47610ea87fc07f010214e42d78559212342440d08f56a1f7200c1ea4a5194a21a7452349e1877a272a463c3bd118d25fe30385d492c342ec879819b1f3d21e685290fb10f2278443c80c721f617ec85280c900fe020420882050bfa17dc0e0811d026e17c4393808501060dec1dc896512c225bc4b685390b5e156441588330eae43fc32386cf12fd43fe0428083010212f48cd90c7079a221a4f0c9e11c9b081421b49e1810a17ec041808112ba04dc1cf85f70e4217f42f886cf077a39344de89cb13c212f48cd91d3079e431a726c9c10b5e27424aec3bd0772257243cc025018e43ec0a785fb214a21e410281511022288c4f5872b08060fb41bd808501060ed41dd898d125a0e8c1cf824f0e4225543679077152121e601280c721f6053c2fd808500fe020c04081c1026e17f42fb8811140a29bc511898d06f61cac1f783b5076e27ac4968e4d08761004197835506c6255454b851d0eb641dc43c8a910dfe1b4c36650fb80fe02040aa8159038143be43888a6a14b031c064841b2149439e2d790e38a72436e3378898a1ab13842ab50a5818e00940a790a5250e26e486a843506c626ce4d9869d134d43560638025029e4a1c4dc90c1877e240285fcfd503423d32858c19903363c82852c025018e053c8529287137142961de8990a13b0c8c114826ca1270a7c9cc508f863a088414f826c972f2eac2328b96a0fb1c442bb507b8db610563ad8414a0ef0adc2264231845e08c43925075908241b6428862ca0cb01ec183877c901b140c2208485101a130231cc6390c391f8e08287e2a0b313342f792bca0a70c540eb92f284f709ec10b8242a08704e41d1503da07a188c3149100a07b47bc31390fea06703dc084502b86360bd480dc223059d405e2a4858b08a61c927fcc0671ff1404e3258660a00f3f3c068808107d13ffe26c84d71e453fe603585949fe303e40758f289fd741d4333903e9fb719e4139408da6b602327e7c083064a03427dac6cb24c13e8e08081051e293dc608b92aa8fc7017c3f14f0984320b8c9ab433d860e0cf497593569e0f00640394f058df60d1276dc1e10222053a76ac57d09193ad61ef92129d37100415883e29cfb211c4558e6f8daa1d221b9c0ed014d0dae1b980c506d5394e15b86d5231d39360dd84369c97392c7268b711ca31a8466b4e4d8d561a745b54e4b99c62dbc3528cd49c934cb445588550b4e18b2524c4291491391e90b87489c7f10049a14e378b861d02544c60911290aee4ec85a10c1229c4200882d05752a061d5904294e314dc2d0855894c317143a049d98a6e2762524c5a1146b18249968a198c5a27f642a88aa93b316849968559135320bc453497988c6137a4a3c137073d239638e92888ed71c741cf448f8216063a22ec6d50e950e9e1d3845d10d90e9e1d3845d891e215441e88330ed62a242cf88e514c2170c2df845d143123963b585c5151122c6200932c88bb28d4304853724d627f431543a7874e22c444343a788ba0e9a458c72914e1117652488e5116201d41fc83ff07fa0fcc4ec894712f226a422e837d05920e7c1ce840f07d2015c126810b0062064432b84c90d9d2926524848e93fb167c4fe4a498be229243b58a89150217145304a818b3e1dac544807900fa181c3b28843108220bc41d88510c56170c2df8a19146a14e493589fd892215da44fc86b0efd223619284188f370fb43cd47d1889e) (q (ReplayFast.packedGroup 6 0x1fde79b8f351cbe3cec79e821b050a110400887f7078d23ae03f808113a2283a469d0610752411a001c8d30006285447585c50e7e27cc4a586b1007a0324063872f12921bcc20d86db081641841d6915691d728542fb803d0192031c0418945141623ac15b841b0816250a4a2ca15116a00f406480c7010225142e481750b8a1cfc4f9841b0c3e27bc4b282b70c1e28da4b2c083010242541d490a2928b102c4a282b712ca282e46789f3810a020c38c86ce92cb17ac5264945942a00f406480c70106106c4a1d13f075a4122001c8d30bee000c4aa88f50bea00f406480c700fe0204502808b1286251452b494394fe281406480c700fe00a400a85ed144611d420d846908163e5a469c00311a6250c2fc85ed14ae25544b285fb11e92596502803d0192031c03f8081011625160ba8f310756106c7a649438006234c4aa83f106f600f4511872b128a282c4f9894315222a5c53780bf0a66020c28f8964945319349124943810a020c4a149f38006234c01e8a2312aa03240138a2904d624b45118955005200540138a7f08e6096c23389f294531e5c4fb8a910dca29fc3468a8a941714e42f78a5693ef1cac50e49458006234c4aa803d128927ce11d893c92cb0dec15b9091075641324a2ca05144629bc06480bf00fe00a400a8083004e11bc296851908c625148c98fa504d60b7c17191ad053e44ca4a2c51908c645741d69066927b40ec1d6911091a729044b2893d250e234a49ec93d12ca285401e8945250e031c0408a290c3227da4a2d287128924f64b280bf00fe00a400a8a470bda4a1c2f8893d145e234c50585ef08de14b44f9808b08c614647d24a4792ca29449438a46941f020403f8a0f1fa20eb47e18fc094a34a1c5144a478c0e28ba520c0c9018e106c7264a158192009c941827292cb15a401e80c9018e009c4b286190e7a1cbc139841b12de102c500d05f075a45524fbc17513df40b41d690a092df18243078a4092cb15a44a2c9150e7924e628c862a922b031c04280810e3618742f448dd89c229c2467c5c50e7d22d62dd88108f7b08fc1cc40038f7a22d401e8939000623742f687270772233c520891512d9233e1bd83f100fe005404081750e8a390c40188cf07aa0b8c20083a9075610d481390932049237601e88dd077222f448ac5c1041e04f40b348fd86c64aa246cc20f086d233e1bd8f3107560f52465c40b1ca517463938a1480070dec01e87bd116a24e43938085010624542f585f500060adc2e888d9119612f44b2904a8ba30dec39382b707e242443a28e4308021f644a28f5c80071ef445a803d127224542fa85eb06f60fc4393807f0102233c00185d1010a005404180270d9e24ec390825b073a23f2467c0850106233c46c88eb0a72250a001c37b07e21c9c03f808100061746500896f01163cc43a283ab21f5000e39380c9010a01fc041802701021b3c323865104e6000c4f7808b244a283c2e88a5093df27bc912853913ed283e79883ad1e8d250e3678647244924561df8943122925961d59090928724ec52e869d14d124e62fb85fb1271248643f88330aad23be419887e916b1ef449088b50bf6248435188e0916f12f490848b5916a188449c48b5919e16bc45b885510660dec39389430bde232c1df88b512ca07bc319850f0a3a23bc1b1870a92cb22d421d836311de1a744704943919e1884042807f11b217fc29c855708b613e4287863303de10dc20090a9217d24e603f8081040a07042f8811d026e0ee44b249218f7a2484507872707e224e44499217077e1a743458942941f1c9c1f8874510060dec0cb8a0f0bda28744b79324943b0dec50ac40b2121283e1f887450fb2287415b90911c8610040ba8a0f0bde27bc4a2c43501160cbc177493986f60ee449c83f1142a29d42f682b7148e05d47214939810a020c50a897525121c8436749318da61d2a490c7bd007a16bc393808500fe020c1df8921123624c453a893b14f21a442af8a7292630fc43af893092430efc2d783f10e4e00f406480c700fe020c3a288931006485c498869d0d16250c49089391519250e0428083128624ec3678651123d250e0428083150a194436886d308161d2a49dc0c9018e24e61b1841b086924c61bd83f1056e42441ec83ab1e6e413c0cd819d205e057c7e348b787e21c9c44347bd9fba24ec7f188b7077224c4852894307e616bc3de893920121c9c4a288871066433e23385568f7b1c9c443889910662174867811d074608cc4a284690f7a1982867c55d08d22512852c0c9018e083c842c41b086d402629c85ef127d3f8e03f8081077224c4102813703813f762f6893f0e4e17ec45b8f3387e627860ba8fdd0e8910264f089bd079e10224e8c9d1033206747994fd38e8a1ea40d4440980fe020420489bc9f8706848114f6d85c60b6c7c84f5d919605d44fb4e459eda0b7c88f49e181063f4c4f0819b033a3f8a4f0cfd300fe020c78e81991eb925be4f088ea92cb0fc4393896f12ca439c4b64e41897a174a71ec5390ab127467e08f1303363f0a43cc2b7097a461c82583b1228520d625e86be8fdf1fb441a44099fa20ec47e0902303423cc201ece410192031c85288790812402420d803c876700d4037403d804a031c0a7928711ea0fcc1bd89d107aa1ff43f793390102051c4de8fd502b2055c85d8e970766) (ReplayFast.packedGroup 6 0x49642d38d9aa597169c6cf52c999061a8c64552c786ba10d2962c22906460b5a6e1cdc323fa367a95fc1f11ac54ace64483bd19c547f628f91fca53b0764109527d862a024292fc4670cc149761e18af0a4b74d543a54ae387de0ff45714c6d99462b3c6368ca70e52192c1f98790a4b3192c3c8524587862d02920c3c316953f4e39583fd02463f4a81ec3270ddd3db62cf8f6d0c4618a481e85551fdd3db67b691ed0c4a43f291cc6bf0e26192c1ec8c72a45f31cc1f98ad6a43316bc2d08cb8a40b0fe41f68ac8a03b31d41f98ada8b9b17343bf4f6d8aaa40743128fec817b035c05e40af83d202ba722cf6d1c893c160738f04a0a70184829520181c64b4a8fac28324b947ce39083e49ebb128c7ae4fdd89463f724a5c6d51295283e0e88a0e84f700e413d5033863e40ca31cc1df0c71176e29f85da85730c4415c488b81c6222a444c503111117960f285e4a0c317cc83049158e6224527edc32b1fb5475e203874ca3ab07ac9df51b187de46c28e8c04927591de61918778a3930b44193831b0e1146de32686bea3671c442ec51b180f201ec21551af818a0b4401784cca3570c9c068519f8c9a1e428cdc51d0c554666200874c848b0e9412282e8a32b0fd41fd8936a3270cbc21c519187f6461e11f82f08a8b01e403e85350a8a176451f517f83de0cbc21d517b904e45b623284e4a2d70c741385169802e00b423985f908e1459e110826ea2bb1c84341463183de18c28adc37d07c921ee14f887aa2af44840b6515581de02a28a8c2db2761450e02b8144a27f11a4809513d87fa0ffc6004f619ec242ea89dc0fb01ee191289cc69f0d261aa47144fc79f8e497a89bc2a501e60dc2898c3e905ea49a27e3c4a31f8d44a609189d8a23f1ab43548bdea237371c2348d90811b00d4046412781d2049a88acab7157e11a455c51118446096a887c6550061442e1f4841aa20b08a490c408d81aa023403745e78232179c95550ff81ba01ba2f2c5e50c3543ee32b84c50d912a6654c90fb156208f455f50fb847208ec56b4a9995322aa411f8a9aa1cf19f4399814ea183088413950bf85920bf2854c079020a07349654a07a15228442d48a06a15316bc2d28a2aa14b0fd4850c3772449291e3368a46a05f019c8178497093a419a84ac1af0149424e29c855684ef085c13b508da53a18ca842c1a10373035c0dc506180ce01ac2ca80cb0bda186a827c1d5209b15d40a4504b895e12d48f145618046004c2f7856108dd41260358065208f3d7477684a71df540ee03580690e661a0a817c06700ca3a1c2488e8c9ebb126c7ae502d856e4852813c6d7204b101c3a550098e461c742ce4fe3893e12ac7764fdd895e12dc8f24fd1843609827e4c30f25f909de13b8a509f8f12d425b91f89ebb125477846858e3e1c642cc46818d0a1c643404e799cf242340ce8f649cf306840cc8f509cef131c36447e3839a1f8a731ce631cf239740cd8e769cc73d74731819d1d253d760d081991cc1394e42a8a710c5a04740f7816491c7238c39e8e531eb93f162398e869f8707bc94f4fc18046004c2394f5d80d6019479dc49b096a3bfa79ac5370aad3cc6035806900ca12642598ec29ca7032c398861c91c7238c3a04e438182285e2f7852c93af275c8b3866522f5275e33486672401238e94180cb0b7e18742cf80cd00d2019c60e88e3083228044eb847f1ca5275e20389d691c7032c2df861d183a170c2cf873d0e3a1cbc7218e5308fe297c50b862b10a210dc416820502be29c4471839f024625da729ca2b146618ac42792170cca1d22721c4011c8611fc5468a2a9c872a3452f4c1d80d601a40339073075a459a546c74d150b30744554a7985ea0da253ac35d04b529ce2339158912b14dc44a862b24f2213a534c01904d5297636286c70cf929461848260948f0c5c1324a418ca21b4251bc0c50de528be22484ca82f7072421292c68207040c0ce817a942b4a941354a0f8b9e0602505c05f03aa1df24f7c54913a3115c39249b3863a0bdc11482d093471b044cec45709992666442886b0d712656435884492df0dec0ba927c92cb07747e7494b8c0e252c38886b925721d224a5c6071cfa24ca2a9c7110aa619824a1c3ff1285251641388609287022c49dc885104a139a499c6070ba5247e05082fe92370fdc11d833105e523ae02a80aa8abf0214041855e915f22bc001909f11d6249c34d8a8491d722bc3568693123d22be001909f11d61cbc499891b115d23ae001909f0e7a23ac499ca97077e249a475c8eb12371a74355891a91d71cf4457c92d0d4229fa08fc07f01060d5412782fa8007000c08f89b9115e26ca460c3ff0eb522be001811f137224ec860412182ba10ea08fc003214a285408f81210e791fde1d5910e824300f406480c70e622454924899d083625bc1d58a00823f2854001803d0192031c08f873f0e5e27cc4d5841b135e1bcc36d88d2823f000c08f92871339047e2cf8003214a268c08f820500fe02040e0811d0bf617c44cc89a10a6e29c4301882b24f215e208fc5c3000642944608569142a1cdc499803d0192031c01489992496047c0af9084823f01fc04188eb02c6047c7e28f131f8e0ea416f8fcb08623f2208fc569134622bc20e80c7010a01fc03a808301020484091811f0fee022c0ce89950bde268430c860313dd))))) (q (q (q (ReplayFast.packedGroup 6 0x176266fc8930f2220fc8d94c75856212ec636872b112620fc63a9259247231cc65e817515ad31d663a8cc115b605d412b4b4985ae00bc95e4b3783c20f160888190871703e4299417782ee0f142f784bb07152c2e1fe83f516012b7656f83f919150e2e15885f5071519be3c8866f1131227e2de85928eab4cfc35f473b86ee21c21c5cb0b0e5a2d2456e872d0e76227c1fe8b31166e2c943bf864b0a7221a41c588708e771cec3aa8cdf12961a745934cdf92962cba3aac72d07fa048c9b68791113216bc337c7110cdd1cee39d8755167d1cee39683fd02464db492c85af0e7638125a4cb491b92372c34e8dbc96932d247108e130d3a387a5a4cb4919be2d2c34e8b3c99bf1cb41fe8123199a16bc871869d1c0533366f68e0c9693382c5a48e350e2f47c429c85af0e2d2c2e66f8b0b2416331c667869d1999482e90592450d3a252c65e524592963312905ccc319aa1e1e3c391f099bf3384669869d19bd47f63969259248a2be284ed24115f906ae30281aaa04316b439dc73b23e1404623381230a721386270855a9fdf147c8464fdf8b3e20426f6d22723e1370e1ba83e4961b1b5c3a44b0b993e32a44a58ca095ff332457bc68d198d2b769b483fd16162c323aac72d0c96496435f83fd10da49f459646878a7242820bbc5ef257a00b400d81450892115c1e2903d058e0b0c93082b1097613542fa84ef09d64c740bb88830eaa482c3438e130d3e387a343d3a90e7a1d04398827315aa058c3438dc31bda182456e91fd16852b7609181f11fdd2b5615682f50555220e397867c8eab1d543968aff113e1cb492c93690b9a38147138b3f0c0e1b6c09190208eab2b54975872b1fbe2b741fc93468d0f38ac6e48e0b169240420bbd31d257a00b400d81450892115c81e82c70586498415884bb05b20974181837111061a1c061909d03224a1c9d783db029e05dc96a92db0e5a2bdc3aa83f526d14b6e97592db0e564d1a96ad2bd003600b40a2844925aa4c029d7c41907c92d265a481231b914e961da83b717254e7e3048578a63b4af4011931d06b64e0c207931e95bb2b4c4a58adca63f07f421b46878e5e4884343531da57a008c21a843b081e08347e74b0b9616252c58a53198c0e18246cb527f8daa1b6c66d520b99be33646608ccb0dae181c28f920aa4fb211c8f8c539126544d62ab857721a712443154ff3880e27627f6c5ad0b4632ba7f2c031070a3f862a587249fbf31fc6438c831902321430384670db647c27eac53904ae49fc2ab4ddd8c1e37727b6c05b08e50f162f783c5270213ac98c4e9d9fe6388257bc72d15ee1cb474e864b24b21afc1fe886d15ea2bcc42392109d3b0edc5c647558e5a1d541fa92591eda2cc409184071d3a3f527b6cf6d07822aa27b6c12303e23f947ef8fe71e2e3fbc7f68fe91fc2011c06d84ff00c649f23aac72d15ee1cb47b6875524b20ff48698a9e8eab2be46a287550246181c7f7819b1e59434e233823d226a434c3139132a6334af422b835906be00b400d814500460b0c930808526324bd4039896502c94c6616382c307ca1c74135931f0e054c0625d82b125d633046438ccb0a72181c49992ff908e22ac8eb52d5876a4ea27f9c6071c192e4690b91d687c3183c50043c58bde4af40168449271e0ac425d816f07c20f7c0c881d927020bd41ac8179275e4e7c275872d05622e441e292ed26010f165c8872d005a006c0a282b11fe60fd492c92d5179e0f1470b52d587ea4b549224ff3a6323db43aa92fe972300b400d8145261a4bf45c8924125aa4c725c8cafd1a9e355c6a38b910c0e048c11e8ff2a5ab3db409181f125aa230c7ef865f27494e7e25d939f26154ebe95e845708aa1c94275872f272a1c0a972cd3324b234ba57bcd4b25ca2bda9d6cb010d462be23aac72d07fa048c92c87551a894ea657e8d4f1aae34cc6a381232023181c2339010a73f4cbc9cf93a927572b7c3518ad6a7530fe492c8cbd198e181c0f8840721e94bae97692eaa73f4e7c63d53a58f3e20fc12b83c31c0d4e7e63f8c8304ae1e1e325878710894e3e1ae938189d61c2a9bcd15702d54ce699c91b6a68f49649a386bca6e7048c538501f88ce49aa6f6cb1f1be2377c6f681230dae147c80f536f8a1e1c1a226cae906f211329b6d2590b9a38ba9b4d2590b9a36fa9b3c72d26c7048c86d535b876a356a9abc3b51ac14d4e1de8af8a6a32d048948deaa69b2d2c8948df2a6972b741fc8c88a68f1b5466a534390d622a43a5530da61a34ca23ec72d08f94d065a681231b9911f623e8cfaa67f0ddc99cc87110d14cbe393872b19554cae36b874aa643016c181489fa4b2221444f8e14a6334c641fe83f515ed4c7671083c31a9d2b566638ad519963204394864b07f21e4298cd3191c2e0f0c6a553198e5a496298ac6971c214c4e1e18dc0a61b0f0c6e5530b99a61a8c670530387de0ff457452398e8a2214401886b24714c0692c8bab078a370297fcb01078a2a7a57fc3fd07ea2bfc34f8af8a5fb0ff41fa8afca5f7119c80952f999060fe456b52eda5da0ff41fa8af0a5db2b3c1fc8c7aa5d7328c65392e78e524962972c3fd24b14b6e96d83f915ae1a7c56e52db99121a7c64152d995b60fe464352d58246230c942855c918707c40d248b9918625641fc88b891870ff41fa88c2a5a70ee46e052cba596) (ReplayFast.packedGroup 6 0x364a414c72d24b209e41fe886910da21744138d7707722c1a270c38f12e20d742f785f109c236f46c58b3d02460ee471692830bd60d0470989790fd620cc53888291fbe379a4bcc377167a0ff41cc8233076e0c0c5ed812715a920a6231855c89c325c439682b10bde4d342f884bb09c22c3c1fe87910d7a467c32386d31b76220c96944e1871e25c4396835d056217bc2f884bb12f24a0c41484e107fa2cec1bb92450a6e4a1c58d4829905236224bcc38f12e20ac42f785f112f213841fe83b91681138639684bb09c125e61dc8d8e90530ac436d91b710d622a44144971871e0d7415884bb12e225e4653827910d622a4414897d8da61c124bcc5ef15a225f44bc48218a8e34220d1c821105a068a568c35d056212ec13c886910da21744138ad11aef11a489f8af389ca08cc043830295a312ec158827910d622a41ae86a319362b449418c9495a31b6c4144971871e25c44bcc35d0e16144421a80f912c920a63a5866f880210d22f0d3950e0916ee287870a89c31af444386d3104e10fc2878978871f0ac42f7934d0be212ec2f0872d071e151c33792ed25ca13849738d6b110e209c1e18dcb0b7636d4232908c8cdf178415885ef0be212ec33792d907ea0ff457c8aef04f211a4434886d10ba209c89f84e5046608f4043830306b22a7a337c38f0a8e178416182b10bde4d342f884bb0cde2b4497c92e715e611a44148123213920a6396882895e7364c1e18d268cdf0e3c2a385e105860ac42f7934d0be212ec3378ad18b3e164c2ca871d1136178c1f2466fa5f24bac3968791110e1c444198559024647f21c7c5e10e5a0ac42f7934d0be212ec1c792ed25ca13849738b131b3e19bc2f592cb1b6919be39685eb277236d2270c72d1b7a467c6dd87910d7a191c369888326250e3e2f0872d056217bc2f884bb09c24b641fa83fd15f22bcc577864b04f214dc434887110ba0e3c89f44e18bc21cb415885ef0be212ec56885eb0cde167c3b6906d25ce35dc23484e1166a168458f44e18e5a048c27085ad1bbd35de6bb85a11b0941b646e919f1bce168470948dd9c2216846f2466f8e5a0ac433792e726c6048c8368d3d11ba353a9b1cb1f277a2c12836d2e70e5a048c9dd906ca4830d64385506d9aee41b46c2466f8cde355c6f38e13167a41b60f88609276e41b2337c72d0cde34e457c8d4b02462372337c72d056219bc598875b1636182457ec8a523ad19be39681230cdd2b462f0872d056217bc2f884bb15a24b9c57e85b11696364c6f9812308d2138629b84e095fb4b9c39692411a7a4d8c57e5241a5ce1cb492081230786364c9ddc46910512b462f085f1097617ac56853638a6e4d8a9a3c53721b52b4656892eaa61b385c2d08deaa5d7355c1e18e2c95a31cb415891fd02462b4469c88dd1a952b4615883c3080e4c322f0c2b10bde4d342f884bb25d64d1c2f585e115a24be639885bf0b25423628c84de9fdb14648464ad1a7764b6497c827910d220bc7f68ad107f231e49df8c7c95a32b3456893bf88d23cd29ddc72b2776332c56d8c87196a07c42d09350a7771cac92c8c83198e32c42d093baa68f17ac9a353bd8a6e11a486a5347897617bc2f882b1268e4bac9de872b18f2320c6408acb190e11a413c85af24b221a4436882f104e068e2ae81a309c94ef61de9346a777496456b8cc719624ee60f893518c124a7a9a6c44f09994c36585934d1b824b9c986534da6a24d3471053518e5a49649a88e16a76f1cb43ad534799ae2b749738ce0a4fb0eec5b8417782ee17bc9a384ef05fe0c041a6835924fa10640f192bd044a31d293ec3e3070649f412e53af86ee14fc9125307993e31ec6508cab0c0e101c98353a98a6e37429b6c6d313314da63039304a68f0d7427782fea67f0f8c0f18190a6730bfc180835904b926663258998a63b0d7438553038d5e1a5c5ec53018c1e174a97ec85d20254b6e3079304a5b34bf496c52d58c12374293ec01b257948be393872919ad482e393872d131146ce0a68594a03b00b495e4b49819e2d22808c32503c6105a3b7c8410edd33366668e209a2b0fd41f78cee98eb006c12e4c6f80564aaa636c3bd1ab12b963518e0495c714dc4384ac99c0e1a7c707480b87ea224a3c3c54900611d562ae8557072a154a0bbc5fd02ed17361de8c84889b0ef4641442b877a32020fcc1f901a10f2e66b8787199d067e42388ab0e9105de2f782b1097605dc215844d033e2b8c1fe83ef15ca0f2c3258ae6879714e43a18754833f17342268743056212ec636922f0a72192c35f886d10d6211c12b819f15920f2c405419f89761734158844d245e192c35f886d108e095c434882f0a72067c23e45cd98de0fcc569444da6064072215c5ef02ee0ac425d8c75236610ac2e6844c9a131ccc2c945cd8e5a49642e68dbf167e482c68b444d8e5a0ac425d92590b9a3812215c17718ea0ac4684842b15d21cb4205844c88570ac425d842a8b7716ec67dc7310b2510ae215872d19f6404468a447d88ce156a215c17508562004423825708f934262f7817718ea0ac46848b2b1b56048c70183790e5a22644499275261e0e649fd823d080210145e4833b1a8d49163269338a4734a0412b520b82ea095c940842aa367382c382831b1691438e41988609c170c9c5a44c7582ee17bc63a4cdf99be1c3438786bf132a)) (q (ReplayFast.packedGroup 6 0x20bc292823f08ce46ba292d2610976149495e8457110631548108c4a91bb1cac93084bb26724af422b8899112620bc432897926c21b4c35c87110ab2167c408876d11b94d864418e01204238429afcc5123e2316299cc72b1c2e37b4703531387720e3a937c089099d49763988724871f022425d84cf02ee4974325931309d649bc1c753138e5612ec4cc86d3251b13ac381526f87fe21b442385f524dd497604484cf02ee49741ff8bf8a4bb0224267872b09764972937cbf523e22fda92ec893107e32f48f885f5198d49663698708a48b15d479651af8246218480942eb88d221a4436885d104e44fc17584e4a2f718243a4513586ee1d5a88accd70d1a337286ad2830de53f7e2d98db09ad70d8c21a4c2f8b6630ba619d35f0e152d0e9b0870a907b215441e88330a6e182489a4b3d875615e259dc72b21a92c4e3958b0f910a217c97d4b0588024c121c7c38f0d712c0e233855c811317bc0444acd847e4bea292c4670aba16b4381852518b12a66938843a933b0d941a880d0928b0cbc38244e389ca2514330438f8da61c0a044c5f1071e02242718acf15722c3c25d8b130e5a0fec442886b12f22c449a689990da626749b18b16933b1a94550879724b9138e1c7808909c630d46b5808b194e12ec6de872d07f6218e8bd888689c702241c784e29043014c05544e389764d3441088630e5a0ff43a288850fb221ac4bc899d09c62a6411f89990da61c143cb832f099a0bcc017808b24421a046b44a999b824a0c6dd44e38e5a0ff425d888510d625e44ce875b114a221c41387450fb22a6411f89990da62b3404584e326720bca566d34d1ad24d8c6b74a99a69a37046dd8fdf1a5d26769a684bb186230e461989990e5e1b4c4ce867c90c72fc46468ca307fe022c3948999110e1b4c413928d09c520861dc8862811346bc2f8934d071e02245668a99160a2b0c59e83fb047e11a44108b4b0e56221c44c883310ba198438886490aae2d0c2cf876c90431cac443889910662174345866116861c44410855695330e3c8d785f101122b341dc8acd0e564d3425d8a9907f622144358b0305de2d044bc928316752c0e39583fb11322174581926f0c9608fc2a990a09fbf133439784570cfa1b4c8124a998e5612ec55b8abf158e445492283f5156a178c54c83e907ce229439084010e961b4c36d888315812a66325885b10ce44fc35c8a9919f71b4c3cb4acd956212ec56d8acd15be178c1f48c278e3a1cf2566cacd15ae11a432582ef07ee2b2c3528a9b06c61e5c38586d30a1e1ae43b984de85df11a4395888711324964413885d09ca0b8c89f4089871e022417783b90347048c1fe872b269a12ec67d81a3184d362e39584691fbd274622a89d099f71cac6148c5d18d211a444388330aba156c2cf85350a6e33ec6204c27a626362a177c72b0976325c5fe83ff0347022c177408981120e3c09183fd0e5612ec44388270772309c937808b034549be395888510d61d143f684bb12f249bc11f92d8a4df363c9418d88984f0ff4395888510d612ec613926f18c225e49b7d28318b549be395926e984f2214435934d09763094615899912f21b4c6139363933a220a965c5a50b5e376a95dc3990e2a4b2a937c469248925e632686db0d7102268d7934d071e12ec04485e307ce0fa4200871d0e421cac95d864b12f211a492283ff227a49bc36986db11062fea95dccd717f20ffc83d875b19a222944988882a48b221c4cc88270da64a3426f4bed81161392177c887104e068e23184e4811346bc9a6838f079212ec2f585e307ce0fa4200871d0e420bbc5f6897908d202241ff8bf7248a16bc26f81a30a1e2294498870281131cac044925897db1cac5fc83ff0eb641ec4528cd11e121d2a177c3e90e421c741e482ef089a2fb44bc526fa5761d2a922c81f242e1d2c35286d30f2e2d3a4bcc72b17de0ffc4bc89991e131b4c33e4bed81121af61ff83f917d90226234872b110e22644cc882710ba0c4c272913f0116022410c8f090d4a49ba177c72b248a0fe492c86bd0e8a221c6498bf90da61f64413808b05de138c99cc32f26dd4cc642e913ea62730a497cc23f25d70ddc15e52e58fda0e6296cc37707314b4e11f913ea59716c42ac51fd97fa0ffc8fe51af871e46bc266802f05a20c6c19387070bd614b2922cbed190e320c1ff9258a3fb1cac5fe8cd3192e11a48dbc08b1fbf221c41384e49bcf014c052438f8bde17c41c785e307ce0fa41c191b71fbe379c20c51b78186133400d80a52671467e8cf8caaa13b41b484e919f876a34d284ec3c3211b1a8c697506d9956218e3518ca290c3218443187ed1066377e6ef83989fbf03141a684cd05fe006c0524de786ba201e17e82ff00a64cc4052442f8f52201c0f883f907d20f8c0b78401057e10bc043832f05fd377e38a855a9b0b03bc0524d778d46320a58fc6d325192bce272823315a3021c1804979992632544b8c6db133120a61df8b5e8bc30d64270c2af024e0c0a1c7c38f06ba178441484e112e225e41dc8dca92f31cb415885f1097649641fe86a3162d20a61c7835d1052178694185e0905313841c7897106ba0ac42f785f1097620a44bc83b9169520862cf85a510422c7a4bcc4e10bde17c41c7835d12e212ec158882912f211a439683fd02461f9c1bb88870732209c57949798772) (q (ReplayFast.packedGroup 6 0x4e4a06cc6071a4203646088c1b097a2cd49088c1910821db4428859f127103663038729032e349c9e6875b0e8a224c64389df1a7a277442888a50fb220fc11f932d0e92484463d83190a0e0ac417682f101b213640bd92429a4f1ca41fd8bfd27aa192c25e853f2422210c422884710e221ac45583750d7e3a6c9964d218c0e1ca46938c0d1a4231e4325853f07f64c149e192251a8f10040b78dc298274a1c94c87290bfa17c46098d47274e51045fa4d479a8e1ca41fb875b110a229442f91d70c124f3c6ea823f227e17ec6cb4d47876a323a609c72918fe348c6a38c1307f608fc442885f227e50baa24c4671675511e02b939898f74d6463d932ca88b181c395923ea8871ca43ad88a50c0e39baa20c3f5172150fe30386091bad4e9e30393a6a87b192c35d543b87ea0fec60b543982a21662a1bc5ad08ce424a861c8850c96430aa0fc187283d50d612b9433932a1ae2a18c06b01a150be2329013047e17ec607542d897a137a998d331113150ae23493e6a7af0fd49eb542980164ed28f4c61b0b2d3e9e23191eb23d213647d347cf8f9e21125c5c3b51715509e1958a14a84b061ca1054198562110a58fc851114a2c7a453c6070a720df42d794191086229c4bf874d02de10048ad5419905e5062a11c42526095066a0c8558a8430df4a0fd26924a950769139400a83720fc2ea526b8b5a1dc63b8926aa83304741cf541788c614642d69293a526424a58fc609163d50561db8ba697370edc5cd541388c62cea446c3e9111a0f92a08c3f71915503e2008e4ca81b1b5491f540b8eb622943a7540988c649aaa03c3b51a814f0611193c0a80b0814327476f8c0e1dbc4995403830606c493945578b5a118c28c855709be209441854018a7217529ffc539243525fe29c897ea7fb49bc64583f7180120a61de8828a7ef0e0c1f153f58b6634b29f9d3f3199e16b465553f38b6616c465053eb876a0edc5ca53e78a6e2cea9eec081003a4f229edd3dd0b5a16cc9ed53e5a78a0f8a9eed3e50b624f729f2cd990b5636e29f1d24b0d014f86033806502d14f762d18de2a7b7169c6d153d980ca01a415653d797de0fdc63c53d597e60fdc63e53d38d0619f413486eea7a30df40a0c141073d4f3e3048607195949f693e8c8a97fb2ff41fb8c86a79b12f46254b4f96be0fdc5a753cb9db605929e4c3e507ce020c9e251db8102020c1f350f1a1e2476c31490f4a1e3189431190f0a78f43cc8ec862723b94f161c1838500614f0e449883f26b2176469084bd1a794f0618d82d0a77b224c41f921aa777112426653b9897a252a9dbc6030ede48429c7c609247d4e0639792a2a6db0ee48fe4c4b912620fc442886b0c0e1d94499816f0e221afc98282b118954d8e203845ca60314fc9804e198d124a0c70c52f98e5a31a497c8e2ca6c3057c21b53439c6a1a7c71653398d521a8c7155313835a064296ac60725a94c1e203932c8a4b08fc11e8b568113149404484cea5db0fec56352bb880e3522946c60723ad49be1fa83fb183d47f61da8d52a1ab014407680a2a19f183c3038de2a0430ed46a44d7787d20f9419282d09a670ff41fd8abe98f705bc625c40107cd02262fc8088975f12c4255849f23c525c63078dda91471c841f145258bda0222269c51911450afe08e81a88347022c44387a7057d05e6399872482ef0ee41de8d76811349bc0d18089194e05dc29283b7175d05de1da8d328113312c937808909a649840428c7b02ee49bc2fe81a325da12ec94686d30e5a26641da8d2e82ef068c93781790bfa2b3c044817717e20ffc651872924c212ec95e845712e24db44414971834649bc2fe8acf02ee2fc41ff8ca3194a1ca425d897092f31b6c9a1897882f305e49378089271e134c930808518f74a3495e802f005a115c81084eb18f54086067840d064e0f9c2fe819098f71bcc385836306ce488463d8f6d8e3a1a0a63dc0d105a2103c1f14179811205e40d18c7b01123db41dc8d349edb1cb41fa83c31b5e36e46f6c60717232e444494d8186b20c0a63dcc7b0bea49ba63dc1a3011231ec937817717e20fdc9834b3592f24ae462a4b2b8a7214dc6ec4ab188c63f5235ec6bd15620fdc5654adb87ea0ff41fd8ab48e2f06dc180438f87f6221a0d1c08902f202241c781a30976312c38b85fd099d1c5e3958b3516562b6c38b8ac299b31a3466c4b1f8e922c7c3154ccd88d22cea619c5ad219d0e3e1c78089099e13ac3818c3321a90e3e0448179071d315e2248f6c98ab1b6c3a4487f8a722cea1c7c1a30e56022425d8c4b071e0ee462a864b18ae14e443f935f07f6428243fc64b108e0ddc43f4c5798a22cbc1fd82ef0bfa360262acc6107f64ce21c7c72b0976315466b8cc5199e0f2c325853923e2181c1588843108e22ac3a68401071e21c262ac4cf0d4617f456b48dd877e2daa38bc3fb1bd90e3e1ba83e28347312c1c780890e56315409183fd0e2e1cdc0d185f511ba4be425d8c5691bb384c70184bb20411c5e62a83fd024612ec0bc872b11ba33343958717047e226493a882f2575237646e8e2c98ab1cac25d8cc117fa47f41ff8c5498af31348108c568e2f313438b8c5698ab224c41f91f10bea332a625c08902ee133a46ece030e2e384a292c36327010e3e989926f02ee0e3c04485f507fa048c39584bb11ba266444c86d30db6) (ReplayFast.packedGroup 6 0x14e429f8da28283265490d40d9961e050406c8e1718a20df41764c51961e050406c8e17128e0bb61dc8cc68283036458781411c5a0bb49e880d9161e05047168dbd18a2036458781411c5a50941764c519c06229c176c3b919a505060a08c5506fa0bb45878c5098ab05041768b0f128e314610283b9077e2dac3278c4b8d523352611c3b9197905061768b0f18460bb4587844d0282312a627c3bd1a5d312e58782ed089a2c3c176941f077a312a626c5a91b35312e69788a71a89308e1be844d87721132176cb0f01b231846118cd707f61cb417685f11c0e4f34624c5f91b1d308e1be8c228e1f181c8eb8407114a4c14420870f0ba9311e982866f86c619ba620c69f1c4530f639987251877194c8874187830e0f9261ac05b08e230b6017825a98534ccc2bc4c2382820bb2610c7150ba9306e71f862c961f1a8c5874bfd876a307a5aac69f19c52c3e2fd82ec959b404c25e8859107e175a45bc24b04a600c242dc3bd17111ace20c832d06521a02176c0d905da385c6308dc11c5a1cac359837506fa335c1fd85f11c0e14e4625937728891ace06c82ed1b821cac7168c611c2e17c47038539128e335c1fd889918965114359873a85db03641768c592532333c11f83fb1c422c4c5aa42eda53203645aa872905da3004634864b0be2314429c873b10864d7c25e85fd18550f2e877874c85db0bb45aa929907960dd406c8729159a0fec3ad88a50be222dc42d8e0c959b03643948ce10c9617c466285390c0e21c44218acd0ba50f2e5aa929901b21ca42f883cb19c238341fd86070eb6224c452883f12fe05bc8cc83e487970f2c45bc23f0e520fec58743cb81b2331445b816f17de10041f182b107962b3625e85fd193522de30383e508021d34452882d286d0bb694c80d90e5217c41768c01183e3144303926f17210bb606c9299116e03645aa92990be22ff43948893110a217c41f82ed02de25fc5668cc485db03645aa92990be20bb2433c8671a510bb6325872917fa0bac29c860705d92ffe0af943897fb49bca084bf38a92194c0bc4bef8c0e25fc99a874c96ab03646dc8c3916aa4a6465583fb1b961ca42f88daf0c0e510c3ad8dcd114a1d2436983b70f2e2eca5cdc6d51cde4ae435d4b5581b236e48cf8c391a6a0fdc39494251bda36ba59ad1fd199d2b8e1de83b918fd23be1da8ce0916f4d5c6704867876a326a175d021198906b6394933082ff438c89f40d981b205fc0d685fb1b6106b62f8872b02fe03647098c531bee14e40d68cc707f60ddc51492831c2106b60bf80d91bee0bac1be92872842376c1cf816f035a4cec3a142eb82fe03646a59299076a331a0bfc0d902fe4a6466582eb1c32387c1db82050c9e2f4a177c6470cc10bae06c817f1a9e4a641da8cca85c323bc2ad417fa50e17c406c85fd2532219c0bf82e1187a35cc25e82ef0bf63662170c64b0e5214fc307922b214232420bfc17f187a0fec657417f8c961ca429f860f02fe17ec170417f8a7e0fec61184bd0e7605fa170cbf71922328425e84690ba60bac421827910ba0b8480948678c961ca465d8dcf10ce0ddc2fd92250a6e3692433ccbb07f6311a3a7c3fb11311d0e29f860f266e1d32343c4bd26010e4630792ff0bb5036694380d885db1d6c452874d244a10046e140d981b20e4417692990be21a1c96a872d0e851a1e96a82050bf610dc65184010e564c12176c39101b21d3c2f885fb05da1ca43ad8839114a1a1c42dc607281e1d32343cdd51b56182499685a10a6e2cf2176c7290c961d6c45286870bfa216c30393cd1896315417692831ae9216e394888510be216c61d8d9725a635c242dc609166a2e6ca0a84690b424f9a343c7290eb6229444c864b10b6510c62582ed0d0e368242dc64b0e52216c6eb92830d12374a42dc6091cde36b41bb8ae28e9f0e4406c92990be24f3c3948743a81e4c12210c60126090e46943874301b20e4494c85f125aa1084102843708021d3445288410e9e0fec62e8c3f0a7e0ddc440864d26dd1d3e6588cd3242212f42fe8c92884332f41fd8c4887231d0c06c874f253217f43038391040a10dc200874d114a20b442d83fb1852310429f837711021924631872f25461cfc61a859f0841216e65a8c970bf6329c2d0842188d2424a1c8c4210722216a210c205086e1004303874d114a2104433885b0842193c5aa8bf3116e2fba5aac23b05c22d8425e8278966b193c1b181ef086a1d04200859f143328643a644218d3e2ffc17092830841216e10284370802181c3a688a51156216c42a90130e82167c253862a8e9f17c406c929917fa1a7c59a85fd0bf61d3c10284370c9e10043a688a510b620b460d83fb184230b45aa823d227d306e6568c9f191e304e2d093be97fb33041fd8c4c966b330c1fd8c4e8e9f4e9c1fd93ce8843108436a86db24fe0fec6324421a87a4ae43a740d9a50e17c42fe80d90c2e108459a8c1325324b545fe8b910e5a334c25e93b91cb2022466a4bfd97fa324a609d2d5253232f45fec72d17212cd66ab8d251a8a12f496a93cd099e3962210c0d928764a6464183f717f103662fe929918264a1c39480d91836181c5c8860707ea0fdc5fe93d5097a2cd49088bfb108e21043b688ab10a2167c99684210c59306e06c872927ae37b24eec8a525190bb6449883f0eb6229499693591a8e)))) (q (q (ReplayFast.packedGroup 6 0x19c03288e314760f0e1e188811385279e065861d13ce390c46985a71cf701a40338e53a2ee0eb48414e4391c628ec543c3b912cd279e46985610c12259c95183b91475262639f8a648ac32a1c2b088e3131115862b08a8713ce15cc4c48731076a259a4c4c56113ce0ed44c449e791a6279c47187310c12270a543c561077a0ee44ac4a7389761b22535c17526b115ce30488d28ac315cc1dc85608cd714dc2bb457391a619ac4b380cb0c3a182460e88d30cd6259c30480cb0c3a15842d4806900ca15cc2518eca8ae7019c0328a6b0ae6128c7484a6b94a61d341d68c288ac319ac46985611312259c52cc60911c527361d5914e8ac3234c52c85610cd62994065861d143e28ec503806900ce29ac8bb9083139a0ec43a64a6b94b2158433585c6939b019c03288a5115620b472945618cd6238c4e68a2500d601942b08e4320923d748254a2591a618243038a24939b032c0338065003e004c4e6937894b319ac52c4a658c1228ea52cc0cb0c3a234c52c8a3b0c121cb452985fb260a0ff44784a5991a6238c30486070bda2892529c06900ce25de1d583a9208919ae469806700ca1cc4905866b12ee26242dc85fb02d63fe447881ef0c020ff494f862f260a0ea4798466b8cd64f840338065003e004c0a28881840a05aa335c7330e62234c06680c100d2167c2bf897713122a1c50f83b7125219ac4408a5302be193c54986f10a661b5c28f917494a7234c034806700ca059410288f102463ff473d8607093a294c7218ffa9103287c4c4806b00d2007c0098c1d0c0e294c2f888f1028a048c7fb466b9312287c0358067003e004c1d683a90cd641cc3038a530be223c40a281231f9919ae50f898906ee482c0338065003e004c335866d0e962294455882d1102215429c8a5314b205942f8814494b307bc102863311e21244515c1230ab925de39983b90d2e25da4e6c169040a0512488c06b00ce1c84342815f073d234ea2a891100d2019452c82ad11a629ac1de89cd06c61a745324a1188620ab2469c8e30c02234c5088a2b0b7e3fe2469c8d300d601a4033806514bf3a0c251903e9423234c471806b00d215d42b791650b86284403580690046004c52c847314e5234e1d6945928aa24440348065055a033406580c100d6019ca2b853306c61c0420c868111a6199452f545780d6019401180131f8e515c8175459a8aa24440348065055a0334065806b00ce0ea482b841925060d8c52f869314c9515e2e18472a8ab0efc53594550e5e1a6c52f5455877e1cf4535545386ba1c12782c4810592228a503c569140e287c2d08a6a84db19e413648c387f2230a56ecb0b15b92b6e1868f048d7b2b6c35e4e0b8d8a382a902c3f5240948be396922ea8a31cb4852448985ea1222a27c7c30ece01bc00282648fc701e43f1544d809a4a6aa25c7290eb551261ad834b01a15116127839ca88701642375441829e0e041cf543b849e4952a1cc1f10c592d0e5a187029b6b16ac30985b10b6636d2a17c6070e99509606786eea8434d7c1b6526f9fba49bc779541f86a21ba4384541b86a250563738708a7bb031c064841927b903a607480a6a74f4e9c69a4da59b4a46a421690f288574db4215541180e2496a9e5d3cb0381503e33b8724a7f714e42ad53f582c20ab26ffc1d9255537668678dd91bfd4fae0ee81c0a7c7030429653d7806206149e453d58a9211629e8c30106060d3416b53cd8c124a3a9e1d15b277f077444653a78b463502695c5b11a554c6637286ca9fc31ccc7f051198ef24e4a722c08101060fa2637cc6f059d0b9e722917d1f0a0b9c88c5181810a4c6288ec1eb07c93e2e7c591811f2a0b8c8914f8ba23a0b6c1738f8aa23b3dd416f911ca7271a046ba8342a6df35d49f1535f86360c84365535d86360b3a9abc0c30a594cde067935c86d30c7c1b4533184460b52997c1e325554c662248030a6030fbc9fd52d388aa132a95cc723073d4a36061861ea4ff1cb4997527d8aea1f8a937c4951df9496e296870aa4372ecc2d68bd6a3fb2f5c28c8ba2a1c7101c871519f888e443a8ccd1a9225a0b6c8c551938d9e1b9c1674131826200c2887c37f070200c2877cc590b5a30e2874c40708162dca136c32b04d9438e2058cee9bb318246ec4d99a6323662850c40507da1d349aa83d6a04314b438350079a3a1b6c68d50038b5a169c64e4ebf82c2070272cc1370745386620283ed24b60f5a704d3f3076a380e7018d350b5a354a701c5b127e93696211842521d136666cc860f1b4937b630486071769375e39a872499cb102c672480d8b9e203267bcd490c0e354a67accf50c1e33da6eac29d05320a1c75f420383be18720fcc20303f1370e5d985a3178136b628c8dac9b3f181ca0b48299052367a6d6c4630b5a47aa6d5c40717dd367e9f5927c90530ee44144d9b881a400a6cbc09706b60bfa2d5c5b10b56367a695c5ab1a5535d6399867e9ae7031406184189a9f319c11f8cdc9a8f08fc11e8b5c9a7b1c7439f4d27888e4ed2690c529200d338632586b899971a347194cc18802464a65ac31f083122de45b839c994f17dc06c4c978e3a233a648cc6b047e338a647c69f18d5321e34f8dcc98f734ac1da8c9c98cb506c4494c638d1a4a0c7044c5d8c1e14fc99b874898ab14dca244c51880e22849954b0f87ee2656450902485db) (q (ReplayFast.packedGroup 6 0x31c04180810206203c33e4103820603240428083228d040e26a84750206051c0088e6d0192031c00a80270a621c8c2ce86b30836427c3df928328ca097c51e85751d7514c604180110192031c040910a89ab00442f584d50bda39b405f85ef0be2157c39f85311eb9203e390910a8e7f032406386b30836427c3df928312aa519453f8a23140a2a4447a83ff035916d6a2c8a7e89ab17b4014801508e5040e7368029002a040c26a84750bda12547e2447589aa39b40638029002a186c30f8e690e6616d423a863708e63d7223ac5f508e916d62a185b50b31135606384d50e66160439f861b1cd2203c52b4475944629fc7368029002a11d45028469093e3bca407c5f50be6157c74c8a908e7f02fc042807f005200542f685eb0bde11d439f8a2314de281429685ad1f4d13560638025029d040e0818011018e00940a7855f0192031c0128083004e020439986b322161c8c390859321ce1a0c0ac86ef0c9e09aa25fc569029d040e3318e6d010a01fc0148015010239fc72f8e911d16173c28481d10882135425f88191036203c9708485020615b424a8e751d1e442474344d5810a3a2c03f8e5f0052005426a84db08e23a1a008d283002139a6063861b116a187a082d1db293d004673680630192021403f80750106009c04094bf131a456c4dc803d08163a147348ee51d2e3b3c08283ad08823b0413582751db23ac401f821905c600443dd82429db3020c767807f1cd20a7c1278ed905be2552a5fc38914fe005401383b513d6476ca5e89b9125a0974205823d1d6152f68ed833b000552ce1da89eaa8b31a9c49647bf810602043df4e99944629fc0428029002a281423a8469097a3bba736d4b325065164a5e80811d3201fc73680c70d6617dc47a819b041e3a9aa5ec0811d32020c769801d0052005477193c9079e26e2a5ac69f152d52cea5994b529771a3453f545994fe031c014801514de516430d85ef0bda281423a8a2308d23bb2a2cc0811d32021477f94590c12295ca5cca3d296f151c2f454b58e7a032401389f30de609cc78086671d8552ce54580c9004e09cc76180c9018e020c040873d0e3a442c1d48ee2a963093c72c54af85ee0c7c1f481e301a152b616490bf29570c04a54c0ed0149529e12782fca94b495494a80572905528e3518d38a43b487417954a18c4e072c0fb5495a92a32aaa4fd09f0005527610785c6a9371a5c66854998d4e335aa4bccb90d4632c2a4ac46919352fde2d98ba88a4b2da4663823b17ed08e62928c5304722f3aa49c3b707722ecaa48c76100dd13ce279817ca6b74d6c66b43c5878a2232a47cb39024636e2a46cdc10b5a385a7efc5b11fbd522e102816ca53b4a741f2548997561a8c5d94adb81ce2b6a1ecc379056e0f62a43c40b07e61052a42c6510d95520e16482cd04b53fee7fd916b0e0952061ab8302a8ff09ac115839ca8fb15f41a1547b865228528f3c6b1097a13448f35479858e0fa29f6c01927d951de1bf839ca23b079488e54758a8e4b4aa39c1cd038a3a02614c537265a18242d08c2881d317ac2fb819080930124074527b9e6a14dc93d547188160dec1e94e418a7e3902a37c6d50d754c663289318a8db1b940b94ceb881633aaa35c32904d547de19382d6a2df181c72351618e561d6a845d08b22c219948b7508b8cd2199c8fb4f4f9e9e06740cc8f629e9f3d3c0d0908a9fb33f6479247938dde1e4c3784fd99fd2066c7ec5469805a053a348c69128cd1aae5ef8b71047e2d7234cc2390476335a348c6990d562f743488bd88d571a2c34e8be28d4b102c4ae46998d321a943558e26a8cf519c5ef869f17d5519e35686a71c5d519653f8955047e2632a31c0d1004e09aa146c0390519518619686eea8bf1ec43f0545d805211c2a2dc231059d516677f85cf1df1515e2e48190a8ab08c490953c7839240a2146c28d00dd4e7607d852ea56f030c297520b8b8205b28aac01722a93d2603d80791e912b6e18692b715b545de10c82db067945560168470a29f03cc21d50f1967e1a8c5a650c3860e0d1281bc3a9206d27361d689cc99030eec1db8c80a10707a430d5073a1e24f1a822c229064609aa81fc44f27693ff6004800f04c13fee195827098f30ef41dc8c789ff3180c3164fcd80b64e7412f4f31984e0e7273dc26901a1390e8878031025a0e7a6afc653090e1a0a612c6a318493076391871d0b2d2cce09e83a2950f07f42194a658ca219fa52ccb310d1a1a8c59992831671294e1a082a89477016c8c04a118e52430a503cd5f076a33724f3c2cb058603624e1c1d9031d26260d9819093030884135496781060c8c068495989da4554052801b00a642fc266488181ea18dc29645638d8a40f22b0c35904bd0f0e44085610196187446983c3077201a403380650c12294c4ac83bf1402158c47c43c38ac20f0c1dc8959077e23e40af864f0d5226024acc3bd12b1220654385608ae719442404563942205922b0c5610ac61cf451d45638786032c30e88d3110215cc471811d0b3e019460e8967143e158c5298a8d093a124477a496794a62762440c3c30b3e032c30e88d300ce01940b281ef11022994316884f242e294c996488194b2234a1e1c06700ca05a4065861d11a6279c1e1860911c6281c73d43c3803e004c4f3814511a615844b388811312019c03283c29103) (ReplayFast.packedGroup 6 0x8e3a085c500d6008c00988e30e7a1cbc39882e527c611c4824904b0e3e15d4817471f94661a3451842e591c61cc42f78a2482f3150c0bc401180221a8c172456186c60aba172c2e512ea0ee400842e585ca00441de89d488231584208890e8d6f14dca0945b580fe020c4634565a13e391406c87210e7d158603f80830601104600a80270ac20972172c7bf003b0044001811f213e2702008c41105ca17ec47a85b5140a17b452b801d14de004405f808500fe00a4040924d249614b428c855f0b722a4425e90c524063ecc255819d23ce159480a46a587fa48aa2dac5f905c915de25e94330ba50b9600882e500521cfc237c65124990f360428083010217a438f86ce85cb104400e8a6f010a020417283cd0c021824a5c43cd8822004400e82e50bde288c0428081079a14d429b85e908de28f21e6ca6f144611e406383cd0c3a11be2be8a05144629bc05f8029002a11bc2968dac879b1cac04280810bd217c4391854711ea391451e89b90b420fcc41b857685cb2a445378a230e560324063808500fe00a400a80830102295c30d86070a7216d437786a5140a48ac25e919d21923edc1e682e51372255484f93dc8d4b288c29c86070e5617f447a86a50d6e26e40ba83f328391ade47a8a230e5602140128015010602043df83e707d226340a2840106ea048c1e586b720311a9647a807f004a0054041808121563e340ba819d137240043df81448b6b288c52b853914de181c063861b0e5616d44dc86a502ea23d41e685fd14090f360428083245612f41e6919c8d4b021404180812156434435a90c88b6b288c5378a570a72181c395808301020f9c1f4840106ea0f2c3258a7e882300440149283249900760088029003a22d4925401d920a17d4502841112aa020c00e93191522021403f85f711ea022c2f58a57097a3e2415b89b90f7e17cc4c688f5010a01fc0128015144605140918f26882324142fa8a050106007498c8a91213e16d42f589eb0052005452b84bd08224f744dc45b5920a1c141ac85b488230fb43698a7f07c31ca44cc42b3a502176200ec01100524932008c2b307c21efc00889ab0d1a269a008c01d07c2047c159801100da1a944f5841113b5047e3df811f00051a9615983e1003a0044036841d122a52ec208c0c9018e1efc208802704e6021404180810556102c127890b0e7a1cc44f984d50c3e1bcc84586a5239e173c40d893e922b032406383e10f7e107420882b3004e09cc00e801100da2a2c20182ab122a093c4a482b7150610264f9873c85674a0c1f087bf003a00444dc82b3056a51140018955081227ac201897b15220adc48a497b810a020c52049158106128c8c242b58e3a1c8433e42b3802200741f087bf00fe020c159824f05f629fc1ac94b4856700f44dc805d019202fc042807f010602040018955081227ac2018915152e0dbc19a90af22fa46947c891a720a20ad415985030882035401a90a8922b0fc4369808326322a4415b947126aa4092450c8c111490f86008801d07c2263445094b2921f01fc04182fe9143004400e83e1131a1cb40368015004e52f423a88f507fa228421882af121e427c12f490f803a00441f08905952e1a7c53f48a18c9e2a5ca5e84010192031c041808122161c7439088a126561d2c7848a8a88eb032404280830bee0814327843b06aa000c85880d887c311d41f09283019201b400a802704e60ab415585611209242e85b8669212d24164828693076a2612482c3b512f50f8648089910192031c20b8027007a1cf4205872f0e621354139861f138e0f844e549018192031c041808108320f9a457c4a3209511d606480c70106020439e8475297900760088915018e032445780830102106439e871d0e6213541f5829d018e187c012814f0192106400e80bf28c62414480890f1216100c1f048af915e031c06480830102476c613910a922b004414e892c91cf14fc2ea481b93420adc52646a58d4a199c33291408d4b465c334914485cf39e47ec401185ce0042204c0c9018e239a173c40914fe1a3454586a50d3e2a5c40d82e691cf000c208481b8192031c03f80150106009c04084192216106c1b1909f11fa1c8c38e87bf0c9e255412f8a6f02ae058c7c585990b4e28f2173c08300fe04144f5840710360a8c15082fb05ce255240dc7290d02206c36989b9204a0fb445046a595160324063801d017e020c0409463125a1a8454b88e122160fac35248e18e3a457240dc08301020fac8f98f6c8d4b0324063841b020a0eec4f544098192031c03f8083004e020439e874102c61c74397815b02c2070488583eb04e6102434688e70d4a26aa204c07f010207044708409134d20663a081610ed71dac39e480f9e32197c79144d58bd62452081c5eb0c3900460088e6d02061354334873d15151356064802704e6031c04180811d7a3a5426a86f10de61cfc390910b1d8204141f583cf080e264226ac0c9004e09cc0428ec5010614c476686650d9a2a0a081c7190e3a03240138273018e020c040910b07d6040c26a873f810a020c36744d5950626bc334840b1d81040e01e80c9004e09cc04186b10de6040c26a85310cd2102c4d545319d7a1ad476644d59d9e1ad477541038192009c13980851dca3a2c1d88ec48023032406380830102004408184758e3a442a081c0110192))) (q (ReplayFast.packedGroup 6 0x3c5c78f8f19085a038c0fb862104ce0d0478e8347860e0b6c9004267946208ac1518f1f1ffe3c5c21680e3051a3cbc067866304ce19e433b8f25113a222c1a390c31e420b6478e81e703c607ac1688a5d1e263c5479686b11e4e15d4406489d81861bd437e8fd8851b0c3444e426d845628c41468f1f053e3c6401c826d21fe3c5c25181db1e4a3c4c33c87e31e5d0a3611580cf01be12bc1468f23096e128c78c8f2b1e4a430433c878d1e5e16143f18f1285733974136c4af09463c8c9198f24845708ac5348e5c845709b411581db1e2e037402e81e91e5a078478a81e71e4228c40e180c3019e01bc3b0876926224c5c3ac826b208a08541108f1d1e32454476c82b91e3e143427f82d906da3cbc3808f2884db033c01c89811e3108ae534822b100a3c4a115cf1703ba3c840ef8f2d045609b4807422b9e2e077479081d91e2a28c406780cb018e38e411582291e3a0fac1e781f903fa2a745b983f9035529a606180cf14d128c613a80cf04d60064061807314613f4614c8f1e947b3c4c0f381e9147928c614e8e5c84db09b45188f249d6307a40ef8f131d2f201478b4a31a116030c4d08e8e9417142c28685071e4a2246796947d1e4d1f8e13a904903ba3c5c0f181eb1e2a3cb403c8a0b1cba0c4c3f188911461282e28682a31e3e0c3437c80e3085a282c3ac83448fc707ac796850d03c63c5403c81c3019e397406e831324fa1f8c7924a3184423c6244ec6f9068920160f78319828e0592189c0c301960c4c18c8f1d1e4225940f381648fc701e43f1889d0ad200ec3c68f22800b215c00294908f0301ac00880d11f9e0c14194831f1e3a3c6c78f821b0f0209943e38805096a432c79486b514623c9a448c1dd03d63c5c4488f2c851f01cc72e40fd84523c741108f19004e008407e8679051e3a5c79240fd8ad200bc0138021276a3c942ba85711e5a3cac97781eb1fa218e475880fca12f079c0a7508b89463972230c0f708c141de07094a0a0cb1274792505189363ca2825c8091e313ffe0ab8ffea02b0eac789463b8c7618727ffcfff1e25403e3a38f2e901f403c9164587901e161a7ffd0151ffe41261d58f20a05f127c79250199e123c4a80acf1b02ae2e3a807c01b00e53ffe03280f103ba3ed6008832901a136d63e88f2694a312bc526d24d088e3c8a3c0c0110cce1e0479740e79e5e1bec28080e70cc60c145268f1300be074c1d88f1b064619cc78e906510961b8c35a87471e4e3cb42ee8fb4949b121c526427780f6086c13b8a511e3209d414088091cb91b7e18e831f1e360ec479046139e5e142c28685071e4a3cb4793857d1e5652142be934d24c217e4309876d0dbe36d471085ad1b953f662998f28851f01ec33c8f2500c6034c06180c5017e3f6472e80f501e23c1c7948f171e3e13f437e830705b60a3c9848e9909323caa7ecc6791ed93f461d68f1b018a3f447928fc59f8a09ca7e8c0f31cba03ec24e8f289f8b00bc9264f91893a39727c5ce911fe13db62518f249ebb07ac081c1030c3d3c261d68f1a9e0f01949c54eeb893a128479486371e553b960e4830b10ad3b6603d831125e53b3e3c68ecd89523c8a75ec15909423caa75ac309061e3c7c9c28f1c9d6318dc30e4eaf8016492a74cc1c716af056c789456d8ada3cb2314c42d03ed15b62ba856d1e26056c795422d84423c641168f068b0f3c7478c8f1f05f60b6c314422d805e08b41158e99045208cc07880f501e63c7c17d85868c530a3c5ac458784523c7416d8f2b1e523c5c314802f2496161c322828f16ad3a662bd924a9d2f4bbc9224e91893a126472e81631e5529a653480729d1f12547914a3d947a3c82745c07b1fa13a1e03d8fcf1e3939e624f8e759e56056c5c74e6d89d24eea734c0e30396001a6bbc01125dd0b4e2748f22800f1be43338283061233ac03d8079000e3c7478a91f504ca0f7c19282d90f8e0b4c40286b10dc533ae184806104c21df498482150436212c16c8f1d0dc63ad490986b107b635da518c44f00d61be433386d305060c247e78f1d1f921f1c40286e30d624d342748f23095e39745188b8e984f12d472e4b8f875a3c4a545c3b11e252a0e1a2842d1e2d02be0578e5d14cb056c24f8f2a815f079c03684a1092e12747958f231e5205642c08637015e186400b802d0bde11c2526d24b1483163451ec7471e5928c6797924b0b1a3cb45188a338e8e3c82518cf2f03ce03d40338fcf1e3a0c4c925858d1e5a14342c28f2b245a198c00880d106520c7c78d936f1e3e086c328828304ca1f1c40286e30d6a3c9c9a684e909563c8a512c0110dee1be47948f1f063e21f2500d3870b3927ce4f98ef3093a47aa4f9c491092e3c2a4f5c3f106f641da4edc359294d2756203840b19d1162e2038cea8af7160c2bd87248b0f161c2c592a4938f271c13849cb8816339a4e3d0c1055d270669a8b010246322a4d7c14d02d113767ff900e89b7137480a84db1e51137626e84d71e4d26ae2128b8e935301440a249a783b205924d0c04f00e526665ed86a317d12246286889093230d641ae8828930b112423949778dca29924bac293053a3aba4a4c977140124fe1f481e307c524560ff864492171c84361910a920b102c546418f822e063a471c72d1285231e3738704906f26a4849481b875a3b1a38fc4a723f10b962e285bf0c2d) (q (ReplayFast.packedGroup 6 0xac0028f1b000e3c9405780e304dd02be0038f25000a3c6c007802d04d24932003c0051e36001c72e829700ba044478a800f06523c8433b80af00f202dc285877d0eb2108c33b828c800f044478a800f000a3c6c1948f2106463c741e7811307d6031400b90411e423ffc78b84270cee0cbc8bb8f19054210cc5b94005801e031400b800504ea0a0414740058cee02bc00780b7005a001c796850d000a397473c8f2504c619dc7458f1d064a1f82002c0af00c2044478a8079016e1df43e280bb1e4a00145234103896e3caa05dc02d0296492a003c02d000e142c9fc8f24800f02bc3f08677000d02be00780c502223c5400f8025017207440e281cf1e5a3c5c79092ef1ffe40cc1948f2f1cba3c7c78d8281015e3af479240af81fa1e02007c1111e2a00b40078f25015e07449fc8f2c815f009400f80fd01a202bc78b8ff1099a3cbc2308f1f0df6140426080d3068e3c8405d8f1b02223c5403c810319d502be2668f2f088202ba081c00f1e4a00b413140af82223c540e2800f1e4a00b413180bb1e3601840888f1500f202dc012801f01fa0344069877d10961dec970800f1e4a040c79384cd1e5e0d1c79080ff005a106c1e481810b924af43588a250dc5003e2668f2f0982009400f80fd01a2034c1a38f2101763c6c03081111e2a01e405b80ff0cda142c7c58f17038a1dec057821f04c24b84796800f090a183c9b88180820713347978507004a007c07e80d101a60d1c79080bb1e3601840888f1500f2044c05b80ff0c223c94081926508363cb41e481d1259a283a081c4cd1e5e141c012801f01fa034406983471e4202ec78d81111e2a02dc07f860d02063cb2266c0fd068e3c84088811502261334293890b0e49149e31b86f10dea03f40888113068e3c8426685271e4e1304012801f01a2034c78a80b701fe106c20c83c9083a49c478f83450fba4b3c5078f2d0b1e3d7231bc0fd0222044c08a83471e4213342938f27008a184479245278d8a442a266c025003e03f406883471e420454089802d254e1bbc0228f250c223c9c266852720a11846012801f01fa034406983471e4202ec78d81111e2a02dc07f85030c1a02bc796460d80c201e40e8877b25c2106c1e48a0e8983009405d8f1b01fa0a0c1448f1f1e0e397223cc01f004a03f4961434781760d1a220c113022200b4286850b1e5a3c94932924a862f0f9416b40bb822a044c015827301763c94071c6730cf61c9205dc115022600ac139826b02223c5405b80bb21163cbc285806308f209d403c8fff0c6e3c5c78f81c5085a038c3be8759051902de0128305003e03f406880b71e4a126c18acf2901ea422a05bc0b7060a009401580fd04d63f6c797830d1e3e21f41518c271e510c3e7968a0f1e4d046e24d8f24817719c4a0740b7860a007c012802b01fa3c6c18b8309061e3cbc78f8f1d016e0b442b586ee816f3c6c1878f1d062a3c8430683df005a009400f8017278a0c5c797802b0d8602dc7968f5d0a963f942c7811a816f3c6c1878f1d062e3cbc3628f270d620c54790860d07be3c541e483091e3e009400f90331e2e1f0c79480bb016e03fc01686270b9e283c3ce881d109a130430884410ad2492c792460d9e360c2478f80fd004a0c1418a8f21003e03441878f1d0056484c1ad860c8f8703f475a478b8e321b222b6c4b31e55003607e832100223c1a004cf1b042e3c9452387c30f8e1f143c78813001215b478d86191e5239d424c8f248013142c18b866d00c23ffc78b8485001200343c58f2d0c323ca407284990efa3a64795478ba09e2994789463785461a0230cc0f50c323cac31b85330b0e3c947ff8f1700ca03f400880d10fc63cbc332880d1e3e4df43c5835306a23c6c3408f21050e26aa406c7e301ea18647958637128a14ca3f1c06501ea03f400880d10c323cac31b832b1e3618742c08b8e8c3340bc2c3c587088e3c8c30c84a71e5118662c3802d01fa18649718f128c3303f43f1857d0c6e22042f786188b0f019407e924d249615f4795880d1e3600442588f2901ea39ec008806501fa03d4918880912ce4df42c3427d84fa0a0c78c923b1e3d2036925858d171d099e25a8f2881cb03840728266900b088c17a82d08fc73ffc0a38166868f0ea478d40fd81fa3c6c1a387e187523c821a3c0fd068e3c6a3c4c7010a650d1e0f38b8e862712bc791426d84620b5a115c6510d8a19fa07ec22b03860d1c78f82a31cba03f4758805d04da3c84796876726221ec43c48f1701ba10940fb880520ee18847898f2903c23c5403c87ab0e023cbc189850d25e51eae06185328f13076c80a4347868e19de07180df04cf3c5c7ff8e5c81fb099c3c4822b0386079c0f186771e263e8c79287e302923cbc07e8fda868f0d1c21684231e2e0774790434784ce1e240e183470fbe1f8498887b104da39747ff8f1703ee20343d58f24901b19dc790889d101a3cb244ec1e9202920367ff8f170c4a3cac1d58b568f5708ac3d586791e5e1f8c51e47ab819e3f121a3c32f045628c41a387ab1e4a0abc1108fdb051a3cba3d5d08b068f099c3c4822b1462033c7ff82a11e2e3c641468f2f068e3c7411487cb1e4a018c33b8f2127620b6416886c51e4e01f42818ee48cef070c0f381e303d63c4c7d1904d1e59099e1158a3103861d843d587db04da39747ff82a30542) (ReplayFast.packedGroup 6 0x3cbc2838db4803f03f40068f2500d6040c79785071e4e024c78d801f15163c847e786130685040e0818f2d01263c6c00f8a8b1e420034792806b1aed040e0498f1b003e2a2c790800d1e4a01ac07e850d0a0a3cbc793832d25d1007e0068f25000e397400280fd029e1614081400d800e397400280fd09423cac006801f1e26053c2c0815902223cb200fc0931e11003600280fd022a12fc00f85030a123c9c0068f2c803f00240498f1b0612001c72e82810cee19a400f400d801a3ca40038e5d092e3bac169852c822b024c80c40b38bbe0642049c09301663ca2049c11506463c741958f2f001219dc0038e5d05361be408d8f1901261ac435a8f271cda0c4a08dc221000e397408a80c900d200142578f2300b6046601884471ed902be05793191cd9045603480fd0022034205cc007211502ce0038c268013002478f40af89d214ba031c31b14f1017e3dd8768801b001c7c84009800e3974008800901723c6a004c009002203f433386691e5e3c941909430801300240038e5d00d63db2004c0071cba0a740048f2f0022001c07e800d00be3c6c340938301a23c74059831f00f63f2479087c1000e397425784b71e463cac9f88a0b20a63cb202fc0071cba3db40038e5d063a004407e80ae801b001c15c40098022001c72e80fd00be099a003c0091e4a001c00681151e51003608d80098012046407a8f2900c64932004c0091e5e003478f811901ea3ca40088065000a198c33c8f1b06120a0c0a487df0f82099410a82171e3201340188063888e018a0a4c0091e5e003478f86791e360a0c184811901ea3ca437e81d082330024797800d1e3e001c0088fff1e2e019407e80d1060a0cac193832d1e363c7479082830436046433182650f821f7c8a8904a82333ffc78b80091e5e0cb479081c9064e3c7403d800d1e3e0cac78d828300c20c1433b800701ca3ca437e888b0fb6215c27d84ff07623c9c7968f13089e441a072c0f5101d00260728f2900123c940038115a4623a3a072c0090235018e2538f22801300247e88009002203f4079937d04fa3c6a004c01101fa002478d80631e3e03cc9be4063800e002478d822d1ffe3c5c0318f2d01ca3c840e484270c323ca428086f9065e1b4c0038f290e1224944918ada81cb001ca354063800e1d1ca358f208013161c7968a330a1a00447ff8f1701fa39a478f831f1e0d001e008806501fa001c78f806301ca3ca402f8f2f001221f418f8f210e8e0452004c275000e3c7c1528f19054603f4008806500c60394794805f00123cba031c01101fa001c78f8f07000e3c7c1518f1b04ea3ffc78b830506420c7c18d8f2f1e423c7433381c91d16140428681151e51001e13a80111ffe3c5c03280fd0cee052c79480f500c6034418280071e5e05241508f1b00c2199c21681190b0e0a3479687df0eb214343e081f50ef905260038f2f0df20044032814b1e5203d407e80d1060a19dc19782751ffe3c5c78c81491e36259c194826908663c7417d842d023201ec16d8093126a4c2436e8c1882931be418286771ffe3c5c333821704ca47d43e082db0fbe3c7444583251e41001e008806502963ca407a80fd000d018e0a58f2901ea004403280fd00c63cbc003c00701a1018e031814b1e5209d47ff8f170df20c3430c8f2d03960744a2f814880c7052c7948f2503021884031418181ea004403280fd0cd2199478d93a31e5d018e79281811e26052c79480f504ea004403280fd043e018c03d83a71e3a03444b383270d01087e284811480c73ffc78b821f1e420c2c03180f50cee3b943ed939103a1087e03180f50cee00447ff8f1700ca03f474386d91e5e1be4186850b03a21f743ed881710ae072c0e28f2d1e2a420c2f285c91f9e3c9c4448f1c830341240a58f291e1203f403280f51f69052e13a8fff1e2e052c78d842d043e3c4c0e3811b0dfa19dc7ff8f17030207dc3d9875921860a3478e87cb1e5d06067ff8f170c4e06020a5c14b1e26087e0ad84b11e55074633b8fff1505052e08d8fff1e2e071c18480610dfa19dc13a814b09623cac9b584fb09fe22420c0c5871e59052e03c8f1500f63c741d882471e41052633b862882333ffc78b81cb022b1864796411183963c5a07fced50ad902e607e937d01f6099a05bc52f0bea14ca059ce5d01ba3c5c0598f130cee1b7c78f40b382b2040a057c87d04cd017e07d9246803f087c7fe8484801f142493e4005800a3c4c784805f015e0ca40078f25003e009407e831501a1017e08d800f815e0014789805f001e122c0598f1b02223c540e680b700f204543be884b0eee4b3c33c8f2f017209a433d86730cc603fc0168017003e009401580fd144a106c1e493c51fca038c2a786e30d62498430f830e822b02e424580b31e3609a423c4111822e046407140b9800a3c4c784802b04d60ca4057c0af1e4102ce0028b8e801f0014789904901663974245802d003e009407e80b901a23f3c196800e817303d42c38f2909fe3cb2059c0b3004a00ac07e80b9018a0a6c1448f1f26fa3c6a05cc27504d60a2478d40b3816602e42458663000a3c4c05b80ff005a492c2b481490f1e513c78d86791e5e282c08140bb9e5a15f42b640af800a4052007c6132495001600780051e5e001e1958f1b065a1f82002c00f000a3c7c18e8f1b063e1f82002c1150226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e6b484671b111f8621a843b041a02723efc60f195d1f7632b86590c3d1f6e1d687f684d701cc062826a825704ac0e047c7a52a104a37cd2090df246e23e2c1e703b610dc99b47c18f8207023e1c1c10be24cba3e0c5f103291eee07d85328f6701ec03b8f868f3b1814461467f8e3a1c8433f41418a7e05d40a0478f909e18aa3c4d2810ec91e1e1dd8a9a8f0303c440440db802a5172048c0db01211df625d86cc8ef726f447a47778562521239dc6a317191a1692686848dc71bac0b946df82ea14e436ed323264d13ee93192d30b310ece02d934884a3102c9c442498492094401840d581aa0eca048c4d909f60242201c403264d1b663518b5483434584428872b08c614642d688750c66068449d44ff89fe475a35dcc7910cd1ae671192bf169919ee3f7839884db1c74391826c8cef0ee466a46718d462cfa089c113212d1996390871d0e4608c496291f70cfd045e08b81928c77485c205932c8c6f102c3a646318b72492a314c51f1285187e097813b006118668ed9276834b0ff40d246138b4620f2308c20f2415183607789588bbf03ec3c4414b8e66052a006c0fb001915962fb856482e30c7c0b845d58e66357a2e9c0771e9106560f0819489e703bc279458f80ca5132269c72b09a5163639589208b0f1a7c63145818e5a1cea2b6c3fd235d144e1fe85128a4f1a8c981450b8d9246ac367417d81d605f2175cae305d51426075909487b3015c94d421580ae097a0dac21507b24dbc92640b383ca042c0da80b2822304444f984a10932124c77841118222142425684a51df514268f184b31dd9044608891e48a0f1c6439094288a0b0ca413845038a72221c43f88470502174a280c609151913fe4fe943889fb116c4a144c18982334a26bc17512fd1306260930a899b119c93d44c1a506336225fc47f0c1249ea245c609090b102c982443f887e120c287863088f31cac86d446f82ea3192088c11123f1110618a834107c5069609181a488574acc1f5c3b50772358a1ecc46f05a90f4e1ff808b24390f3e07c809c868f1b3c36483270de10c8e3218ac486370de41f7839886330a9c18ac32904e50c4e0f18418861f34f41ce4141897a050435c430d8c8e24c4365430b88ce21d2183c40526590bee23384651ad90b6e5f586a317b90b4e0e3926c857322943fd884118420f5214dc29b156a0fb4559429b87ee0fc4570429580d6467a146c28d052a2e7a020c035007e0104759429588c62e5a147c059040d0a362338b96851303ac05442838bde4af427c428189ae4a3a13ec0bf018e084a087c10f0f0d09de35d90c707a5099e085819084cb01446c2426380a20292130d10f0e49091e2158b34845b181c83a85d484530a1c4ba421fa272085c35186971c4d085e89c8e2f2272332a10ac02f059e0b5419390fa83eb00ac00b825a83e70b241804149827e05220ebc2511b010756372857283a31b9c06841818a92121c2cc414b8ca6121c33e414984aa1e6208dcc6b18b2147461541199ba618246fc4115a87e37f2088c9f309523bf2084c37907fa08fc1ec82b7230e06741cc410387fe46da07fc2b706f6102c1f883d281fb0d5421d40e787ee512a069c2c90d9d02ee26386ce81730764637929502164c4a057c72b2839027619681088127042c4c4401f83c64faa006c3210e020dba004c4f90bde4982003c00513660d040b98009000a0d0417b8779000e0ad41f24007800a01fc22782f70ef208a4034800727ae02742f89262800f00141a080ed1366194417b8007015100260029045054603b403f89a726f9001e4d984ef0d9100160068f13000e0c640048ff1000e397407b8f1f20ca00141838f1d061a3cbc18487cb1e3500160068f1300120014049801f1fe1024e0068f13000e3a5a00fcf09003e3c940038e5d09fe14047968f2f0cf203fa00fc00d1e26002400384fd1fe23a5a002c01f015e3c6c0028275000e397495682951e31001605c801f015e3c6c002800901a6001c72e805d256a00cc01d803901263c8a002c00501fa01ec03e80791e3a3c9c78a83df0bc64aaa05cc009001a3c4c0e38f171fe2075479680071cba12a47918e9109663c949f88f2a815f00345c740939e32088400480c1017e001c72e80050231007e7909015001b007c00480071cba02e479285851e5612cc006401f800a03f40a7400d9fe205b2004c009015e3ca40068f25000e3b3c72e4009801202bc794800d1e4a001c72e801f1e26075405d401f815e3ca40068f25000e39742c2856c801302bc79480071cba3b340068f25088e007c78e8083015e3ca40068f2500d6002407e924d1f9e03449258f21064e039a00fc0af1e52007c0068f250012024c78d8309000e397414086771d16198c2548a4c815f007c0068f2500d600240498f1b0612001c72e82810cee03f4057801101a20c9c78e81031d16198c5284103815e0034792806b01fa0044068832d020502be0578f271e5e0034792801f0012024c78d8309000e3974140867700ba03f43c08f21020607cc20387db0519040e79080fd03a6075c0e48f131e5a3c5c2c6863a815f3cbc0578f21001a3c941a180931e360ec45208f12815f0034792844f003e01ac0038e5d0012024c78d867701fa3f3c78e924b0fa2198c05782771e4612b4795858528fa3c4c0ea8f2c803f00347928103003e) (ReplayFast.packedGroup 6 0x23c41ff872900ce01942738165023a04f41858a1e89cf0a94065895912520d544a888f107fe0d8c54981ef041e139a035c0cb12b2230c4948065054a0d8c03589350f763f1a461c2a51186256448848c38d521a8c065836314ed0f0e0918b02854b4f6406582a50a1e256449489b511a64f8c2d985f90bde10ec483890d03de14e43198851105a30cc48b42a59186252c47c83c31186256415289118d46245a152c2a5019523e61e188c312b2032c15289288787230c4d388c3027a0f0a461c06b00ca273406589ab00ca019c4de81690b8e26cc4ac93d900ca019c0b283b911f2244434b88c2939b3f0408849bd8196019c032820f02c926d695480ca936701940348959055a24a24d5c15f0875256635789590d5a2a4a4acc27512b1269e2dc906093134dec21b496f881628624b3c3f30dbd18c6065806700ca08143184959819601a403280130042375453a82289297170449ac0cb00ce0194107816a923b172426548c3a0762472201c3ed080518c609b8164830f0df40c346118e564d1a066c3ad20b9032e06680cb083201ac03480670c2218c4251863b939a415a318c06900ce019476083ad1d091846035806900ce01941d583a914bd139e7f788d289170b341f443d39a662fe41ff8ad6854b0a0403293e10c2216e41e14281854a170c2e0859f05020e8c11987ef118617e42fd86310c76122c35487270ce20fcc3518c5f1c2a36341e9917f1fd9122e46182a50b8617042fc86310c761fbc2fd85b90502139c3948c410d3e122c6fa463b854a4a2c1b1864f1ad607f40b182ad04d2106a245c5c3126a122a273c2810fde0a942e183a304a64a242fc85fb0b8202ac2dc859f07024a2c70b8d8f1bd631845a085190116252c273863b103d252e5a084950bda064c703853f14d605d430188431c7625bc41d907c926b0fc41f98ac6917b11944a148238b361b2a3c9c3610f2518c610f88bd06c6193c0b182ac803b0074152813d25121c7495188c30746096c00d86310912142e293850b0d3619f63538e288a172f7c3468be4815b016c056401d803a0a942dc92890702230c09e83a32516095401885f90cfa113c2fd88230e420e8c0898171087608340fe8de70a16242c17f4171a47605c40b24823827a4a243f7871d25464b1c43f467da51204f43f7871d254619f4a29887e8cfb19f41ad8793841a10ea33ec67d027a0e8c3f79289054a16e494588090f26044c49a81648f2712248b3871d258e1e4a33ec34b065a10d2244c7210e3a1c8c341942705690076945801c854b04f41d1928b27c20a9405f811f007a20240b442a5827a0e8c94487230ace016c14a85f9251617ec1c085f30e3a4a8c4618a3b104614ac15287ef09110a96295805b0e421c7439180ad124a0a94390871d28c219f410f42a5886a0a947e34945a5ba10d249ac1fd0835249636486cf064e516a244c05b0e42096c49286c909121f82492c925086a48ec7e349259216249491d843102d9249621d817d05fd242e192826c9047016c411825b0a222b1498e482386c6193c106925a850317cc944871d25460e04391813d07464a2c48588230ace17ec2fc85b90bda064c49287ef04a602ac1408d1919e62bb46828d0b1816119428c860301163e947d4800525e23d3a140c13d124a1fbc9448723104617b42b385b90b3e17e42fd890b251624d44a287270d4614645738d03180e4edc4a1860307fe0a024a2c6a319e124d63518d06924b4a2438e92a32516248e491893490474a2c09e92890e3a4a8c41187ef124a24d668c86a717012496945813d10461fbc491c3bf12431a8c5bc48239216208c22d92890e3a4a8c94585f919e217ec6038d190a322b9c3938942904704f41d1845b12164a2c944871d254608cc1c088c30d46302c4da8a3b0bf217ec6798aed0a32022c273868d113a208c68d885d28da404c68e490ba5164a2438e92a31a221a8c68648c386fe4a2233dc3fd0cf522f613980c506560c7481045258b7a245211cc2390a4922e639e85c68db31b6466a46fd8dee1bf48dd489d8d3e347a448c6a311171aa433b4889a6724d0a440cca308c6324a3efd3cf0fbe32ea43fd4670d46447c3578bdc90cf381c3038e16854337e48498db284d7013411082a104d51c7e24a871e909b48ec3c0843a8cf728ac091867a909747fc24d9206907b34ac9d3481d80ee01f47a9481782ea1d0a20bc0c70f7e105a409c3bd17d5203e394872b1b81003e03c800e901b385c7178e2d1296381a3fdc7fb1a820efc5c347fb877a0eec5e0461f8c3e159a2a7c54f0a9a00c23c3c78717be0eec6ad4787877e0ef45c646e78dce0eec1df8b008dcf2abc1de8a9e8d7b1944392460d8b4a16bc5db41d3852243fa060c6bd1596481416488bd1172183406980c1018624fc1c281d307762a6c1ac87f7217e09242628de683a74d2c34f8ad681832b2c90286bd0c1a12040e980d3059222f445c841901a20f8c1f38385032203043c341d38dd61b9c0e9934a8c1b1af4565920505921c8432883e3127e074c20c934b065a0d3436687f70c1a1c1a0e9cad90d122b5a060c3570fee025485f80c1017e132412493c5031a1e0a0e7cced1c4637d42d08dcc838f51cc74981c71cfd07360e781cd038e074c84441cf8ff607140e790308ff74f1c81147f785920bfa3f7c24f0745063e0f183dd031d)) (q (ReplayFast.packedGroup 6 0x62406849c7938e0ab2565c435086e07ec45b4abf87720efc5b64a93952633e2555d2cb15952a4e6de8c31205a34ba08cc1190c0e3772450cabf11422be22e6c3b90b9929d653a8ac107ee2bea53ac3f907fe3062529c363055e0ab486083290869063e0c781e312a3123c1cf413f87e2339a011c13f04a6092c011413f873a0e8c09f891692431c2443d86808047245c011839e86270df492a8921062649a2490c37d24aa0f441f148eb881e110a457c7110cc1149e3828435166a1c2a0c9c7370326149c10f488b93b6093c1ac8a528f8f00b44a545278d46064c0088527077a2e5c39dc64f1ad60d8c3cb81fd065a254438546af98420bf233bc6970d4636ea2e8c3bd172d16ce34b86a3077233420c9c6a303261aa463681930d521a8c2e8801d0ced064e490819287a722bc8234133922e04cc1cf4193832617ec2e841938ba217cc35783d30d4617443938193095612c42d985f91662314c4a18d8283271744351813d00224d4c44585b90bda1e542fc915511d61cec53587c713aa064c7b048a187fe305a445c5d10d461c9c94589d511411abe351844d07a7174400e83d30d461abc1dc940516d50f4e35786a3187a0d8c1e98d6b08021c143698cd28e73110c93481e30d6519c65e98b7d15560ae45e445d18e6e174443f86a30d5219c463681210ced19c62e886a30d5231b42e886a30d5236fc4458de90d521a8c33b873710fe1aa43518c5f11121c9c00886711c2a23643c989290802324a338c6a30d521c9c4fb86131a2e221c94c83ff0ce1174639c85d093d70bf417f85f71bcd17462e889218d46301439b8cc70899174635185d11526222c490929919764a5408e83bd0e4e528c60b8af90a6e0ffc86d49218d4617444ea8727077a305c6ab89eb19d122861de88a08ba32a4c35786a31116174494c9295023a332c5ac8bab177229d455445d18d461abc581892106f62f6c2e88b58960731e46b54a938d46113435786a300222a4c5818c3c95271a8c6268d6b08021c9c1dc84c115262fe2669c7270829332e0088b03921a35aa445cb0311161a8c39b80110d52332c43f824f28760e8c1ce8139122e0ef40a585d51ab25094134841b0675332e581888b0d461cdc6028cc78f0e093ca1d89db0cca0e72639c4631b192de62d88d2e91172c0c351844d180a222a581c73700222c0c5bc8a6b0d521a8c3938c73080231e44448c5f192727ac68b4c798826193c0fe841b0dd21e5a639cc730d46494465d86a318f2324a65dc3bd211931e63518c7899270ef46ab4c79877a27dc6744c738e6e1aa43518d6b1112317c6df8c6393ee345a5bccb7916061a8c22686a308021c9c1dc84c117f2318c549c9eb1525318e008879312512de658186a90d4619dc6b5844c96072c0c200873710fe1c9c00886af0d462f6c5ac89eb16f21e1c486c40f125208344864b038e6e21fc581873b877a1cea626c6af0d4630f61dc8b6a956b10d421b81fd116d082e1aa820a8c1b183455a45298a524bd261dc1e32765309e9ab92a09843379c17f4c0782d21e040b34c058a22300e0089453263a0f3c9634abf87ee0fe455f4b9f88d221d25cbc6971aa92e3e351931496e70ff49b34013802617a254cc4250c590a6e14d8a9907e60ffc6014b57805e006c12d4b559bca38445388dba92e325c46fb4b35879e10ea581c43506ce0d4c008931f01a125de98c86e512ee514c3bc4ae381861872570c1f115452b6e0ba93bc959731346d84ab5974a16a45d44ab3858e0bf254ec3f71809050e8ff849523dd04ce0a1813295330fe414d47c3802e026c3e1473b8d5e1cea549c6a318e52a2e3518cbc95071a8c66348a19a9634e457c8c1711424cb253dc10b032504ce099803088df14fc307846e94f30fe41fe8c8294ef0fe48b04a758a6e0ffc23c4a6ba52a0df41ce824b04a629a6087812d1399228e2a489cc842308441b0843a82930df40a48783030a228a15cc3f3081650bc303817505712996372879694bf3f0c2194a5d880207bc2414a5187fe512a526c35905f9291e822939294830d549544a3d877a380a51dc3bd1a5528ce37580d0946308c416a4a2586c20a061a780d0803b04f4140801c943f150c4e64a1986920d5c0684a0f818a48f23fed2fd0ff9282e0f3859c8a9f064413381f50f3102a607680a88027004c2a7461f8026187a3f0c0130fc11f7600987dc803b004c00e43d980260f62124c01304910f3e00983ce933b004c4ce410f8026043a4f9c013187527360098c3c84c3004c13049bd802649ca0e8c01303a126d600992e89367004c51d409d802602724d3c013295d259600993e492b3004ca24495180264b024a5c0131c8507e600981f8926b004c8c049298026366a48bc013221d24460098d20921b004c54c490780264f1247cc013279123c6009940291a7004c4b248c3802640ca2b5c0130ad522de0099270911f004c44740d180260342018c0130061228e04784808fb74d342f446318c8e39da273c40106750a9620088d88243093c1aa83a302420aba098c59f212504ae16488a301a5032e9af80ed06dd023e009808e80d704b4034c013116d019e0c2812a8047004c09f81308027008c009406580720b4a010c7db206e40e2009c8c3054a032c4ac892906aa01a403282ab0026008453d825f00d6167c15280cb12b224a41aa89510c62) (q (ReplayFast.packedGroup 6 0x4160518281020a35ac1b182ad0652193c0fe8793023e0342140c39f0e3a1cf409281fd041e171c2984125998e10da082c0a3024a07f41408435020a22da140c0a3024a057c3a0820f00ae04746018431273237540c98bd717660aec5e041258146144406e8281187a0e6c338848d0c7a015c1e985f50e6a0492338c0a30a22511c1cd8057199619c466ad24b0cea002a338c0a30a220a0402b863d0ce1332e340825b005e492a140c1550502171a660c4eb0a590a06051843b06a60d9c21b828103c62bd604080d08503028c21d9283211e1cdc1a99345086e1444933839b00ae49a4885848d050219c637b83d2850310dc9539297083a0e249ab85ef09d613c41408af5198219c4353869b1c492bd625784a30feb0eb4831428195ea1fd46608ecb05023b123fac29d078e1fd43b380d509463dea402c3a3009605743278804985b0e741bf831895eb426c84c84971d292a7654e827f050a3b7254ecec9052e4522540ca81075a0ea482e4a819502454a485c84d12151fce6e584631b2516ae2d58df30b46372a0c7c18f086514c6a208168814714c43a080a311111ebe5a58dcb1a3a1b7c70646f7985a11ca298c0a31112028c2e292830e7a1c741cf811d26c2100457a8a9c8503173c6fd41c790f64ab421a418f8f564abc2994129a55210cc2e38b9681bb2e5c37b84328147064c0c7839d074604e4051815d229e01cc298843b069e0a8c10f86ef0cfd028e0c78531014607f4106887f055e0aac08f937c814710740c7853124aa0e8c09c839d06fe0e2443f8275055e0aac1e3834f06c20d5488287f30fea09cc05187af0ece332c08f82750e421c7420e862111b24deca3093d303860d0c14a80dd19e63ab475086b51d5103760fb80dd01ae04a473986b51ccd063e66a8253049e0a04954923b053e2f24298821f083a083c46c8cc702aa4aa41a78211014618841c48275078e1fd43b387f30f5e33c40148ceb088e24a4068818f0386071c06e8cf381aa12bc7b14cf1a49633aea30868085033354298824f19d60834140815d247609ac94a839f0006087c33f809d08690a0610681fd0022087c14082ad04d20342675d10119d533b6757868299d714c42e38ceb172e10ca675c53119aa0d3c1b085c7002210dc66cd2f502d53356298887e99a70bd49e04ccb8b8e26d65cb843692170e8c025815d100b453c03946f782d61f149bc4531883a242c66a873d0e3a0e741cf80572506459c3768741187a057c9b0843b268a0c7c67589b518b6349c4c288050a62334c24d8f010dee4dfa298c2870a61316e24683d2936b0e244da8d2719960a7401a8c5a936b0a744da8cd899d714ac3d5937b226217bc1334cd5909a3352321d39d0c8610ea663c39f0226059201bc037006a0012298c5311d890c5615683150869242e61e890a81bb03740fb4cc1998e12546604cc79da23bdc35a8eee99833be478086b51da5316e1e387f50ece43fc06a8cc6838f071c6608c5b01ae07da18cc319086926d63b387f5078d016602c805b0745242e485928304ea10741c48b7d0f260f1c3fa87670e821cf4090811f0e361c7438c80a300d20e7c0af816126c210ec18f8ceb0f5612344da845899d733646748343208d33a6246845899b3035425a84af1f49335618781610745316e72f83ad1cc9242e9418d2708da09d420e838916fa1e4c48583c7014611cc3fa80290ece316a669cf0f1e061ad476b4c5b92161e4c94182750e821cf438e839f02c24d842788cd30bde316a669c0d5199712d42518fac98b7185c4948c5b022a3bfc24d8f0c98b71a4c34f8dbb18b627dc6894cc79ed212747b24cc19d020eb474f4cbb9bd6183c7034115a87e0452657c72108b1324e5d184bd179930c667c82b7186131e615b8c3898872d0468c89671c0d30f695485c5061e48ec5e44c378a323652617c11d252930863dd838b087504566f0860f02292bd634f86931c492aee0ae9100953b387c6f889d91b9125466f283071a2509b613680a527a102c605889508b5f31fc1fe8af4827f04fc1f68a9c82fb05f40b645a587f20fdc57885a5157516a62d78c9d0b52328260bc0bf01920dba60ac3e9127e099a559c02f06b20924559413f827e3052608cd2f1a7250246924c0f922e0e72198c33118850cce1998c10981b359c28e8db084db03141af826d05f9302618e827295e30fe41fb8ab880d70df40354189804a06220a4c7bf0291149630a852483a700e40e9481d80f22072407c727101d06d63bc81b480bb017495a49a780fe269a269c46309a523c62b288f0940f1cb489a45cd8b9a281a574cae921dd25968ed896495d316c46174ac395860ffc1f88ae8958730241f98ac295df303c1ff8af0956f2adc57783ff18192ade1fb83f9156d242ea2287ef2876093c1aa82fd258a242c153815d0865026604c948097f3116438d8682882f032420b4b4f8f7e29aa034c91700d1019e10280668dfb2d3c1fd83f516a11be637e86f897a717f45e94ae797f22b9c1fc8ce897f30fb41f98af897b7330437f4bd3840a4f2c3c980a680d3252c015806886e7372461b80ff19f90be617c837280d701ac94a4bc9841e23645cbd37903ce05aa5bec253208516be2d785a5195d2d66107816c966b4b544b84afb80ae07020ebc09b03ad004e0c5801291f30bd42214189805a005c4b288f90586) (ReplayFast.packedGroup 6 0x2149a484f8833721fc3e8834f06aa43541398253269213e43d5887c8013071c00e890d013a1ccc24387bb04d230f49a2805707360a04126819b040e0022140c39b00ae4d143dd81f50dee27cc4e684f90af6151c2c492610ac205aa134c1c7013a1ccc00e8269073a0a3c1258253198e12a2134c09d038e121c5be8916838f0074140890d04d2071c28585ef013a193c6b581dd0c362852239c5b117ed0a0600e8269038e087a134c015005202fc3df949f016e11cc1e941c7813a1ccc134828109120e7c1ce8057038e0c5411386828503193c1b18d6b169e077496b82ac84d302743998269173a0a041cf8057062a089c110868285031224134c09d121a2d3c140824b04a60c541cf88e110f609a44a24315873629a2140c09d169e1ccc1d1839d0e461c841c0837f17fe04e458185ef246e0c541a7835526ba0f4c15a82810ddd0c56153843304d207ac20d4273873a0dfc18a834f04e52e76244839c921b2434943809c921b2434295809d17922e7408f834f06c2316c601801d04e6092c1298c93096e331e2bd84531295324e04e839b096e03442c281fd02c92c0e581859c84e70e74155837f04e5316e5ce811f013a300c2438c5b0496094c4a54c5b823e0e8c61ec39d0272245a601c90d0a56007454340f7864202742c2816501ee07f4068855f0ddd2f26486801d173a2f246018ab5956a0e8a601c52b08da271c15683290866057c2544bc9973a047c00e890d0a5602745e483a3073e094c2368917090e0f4a5e4c11f013a0abc02b839b049629a25cec90d10fd2c0e0aa8592956b092c18a4a4796ae493250aca15073e1c8c38e933c942b05440af859482e30e8c55a929502e12436486835d02222ad450a890d06a60d9c1ae811101a2007404e892903d6078c52394b70bfd291ea3a844f148e495ca2a4a15803a2854543c46d07a5016602c8294948f4d3498c87d0942b24341b3852c921b243421d843503ba106c1968ac50e11243621a87bf121926d618e8a14930b03ec29649778c8a185407442f387fe022c17948eb99262fa2451c2270af512de7e393ef0953037425b84ab09623bc2173d26f1fba3f8a13dc2e704f6125c25491ca85cf4704770849d2379066e32884dc800b0b9c73184971e9e0014475819b1fad13767f088a30061136e26d84dd201923ae7f384971fd105e6328817884c3146c5ce41258e6617544f98260813b23ac092809d074648ec96f48eb826e0272371d2550835190e09b948a8923119c93540dd81ba129c2578f0a879f17ec2fe846c824b0274102813702490c66372946d148e4c6213dcee309223b9a04ec01d013904ce02c8085089204ca088c7bf0005028e95c8566813b09ec088809d074605743278819043e044413d809d07460e740ae80a3068610ec151c2a311c1028e18c809d073a1c84051871d24aa1c8c492431984f602741d1811102ba03f204ec11104f602740514105810a1314034409d9032041410f923b255220649ed85c7020a01c4127824b04d60134328811f00d20c64295846d013a0d0c9c98a33150e079c1e7409d8ca210d449492130da2027421d43198ca2131487d86e30d9e28cc167840f150d04a694a841a822309ec094839d24aa0dfc088836316060c62088c27b02520abc13d8b7d0252047c1ce891706fe0e04390925501460d841aa834f26ba0a041558f3104e6190c5e488eb02220d0c33c86d08c87171c2fa88d918064adc1e983430cf205ca140c9350d9d04a613d80a3049604a4327836311fa1e4c321828124b61c2c4da815f091a13c44c2412984f6092c4bb82ad136a04a408f820d03fa10d4601c32901a126d6941831492ef09ec4bb81fd023e28924bbc977136926169ed926e92ef09ec4bb829f06c22df405185c7293a17d446c812508da04b41cd811f043e023c676871b0a5e0f4c1a180450da224a48154977814630f413d8b7d023e01a4475873d0e324a0c62d8985068d23ae29585df21f509ee485827a879f0f3c475897709220eb48384977875a41a2475c3ad20fd21369068d951b9a36b471143cfa2ca457c248917084f709ec05183cf073a4954798871d12ee142a1e7c27b050204b409c80a3109a08340fe8c03079e0744013825a909b09ec140812d0272028c288843b086e0f3c38086e5091a331c42688ea998f020c486902a91d71b3c32c825a909b26141e948238e0633043644805899217fa321c6e528da330438343cfa22214c213dc87f079e3cc202fc05f04f510362b184c529550f3e20683cf252a057c3a0887e881b0f3c3df80a3252a015c096808f081a0d0c1be94a50da23354246440d881a0f3c3df80a3252a015c096808f06fa529422188eb07d22e5c13385c7017611b432183d2881b0f3c3df80a3252a015c096808f250610dc20694a50cff1bc4365467188da14ac1e9456181ee5082193c327059d0f3e1e7887e8a631b2c3668085011d0f3e05187410e7a4a0c38e8719073e057c21d902b10450aee0ae83a281bb47ac25a8ef28147028c06e8141900a041691d884d157610ec21a929503fa047c08293750e1104161e7879681bb028c082839d24aa1c741bf873d01ba1584106839d24aa527c38e873d0e46142c55a947b013a19fa06ec5110c9e10ec06e92210b8e08a42fa85eb0a1619fc369819317be2f045578be917022e8c5e6864b0281)))) (q (q (ReplayFast.packedGroup 6 0xe741bf87210e3a1c8c1d18139023a028c2ee800921c6104c4078673013a0b5437b86df8bde1b7a37bc52b0156483489591d91f3a4624377c2e315d119ce004880f21c6104c14a83cd08da14ac0da884d2256197c8e045dd80120a6c0c983cd147a04ca2bec9f71c590f364928085099201a21c5c59f073a0dfc390871d06ea1c8c1d18139023a0024051829b0b8e0f34407867321c60e2c2f7829502e20f5418585299a32424463043d58a5230e21c5c0a300120e8c1ce87230e3a1c841bf85c7079a19cc871880f02c20dd409c811d0536104c236874510060e2c37783d502de15f413d85dd0a5a02fc4a5457d8afa1f6a1eac3d51a222bb43ce8cee8bbb2c0c2ee84588ddf028c2ff46e38022252a1c5c139086211bc39f87d100d22c0c1c584c9246919ce0b08139025a00242098193086211bc14a873f0fa224d40348b03099248d42cc838a879b028c1d1811d02720e74391871d0e4205841e6800921c6104c40786730bde0a5404e86df8d3e06d2339c5c7074605841ce837f02720024236852b04f6085c24382af182e252a1e6c193052a14ac00481930b8e167c14d841308da04cc2cc827b0afa0f340348487089e0d1a2ccc6a313a90a56082892482671c9c44c882f0d461aa40a040a380120a6c209813d16660e7c12987230e3a04cc95190e304a217e42f68821022e028c6ec86171cae42f48058fa1033a2c8c96d8b2e814716e405182950b32164c2c5c14d0c35094613e877a83db06745a64133827a0e7c1c087211666094c12580090826064c2f681170dbe16e430b867308de10c439f810502660d0c410825103da2754345858a83db07b44ce941102ca309c13d41ed818607b40b1838a84a305640ad814f26ae0942339c29b0ce51b7e1cf87210e3a1c8c0518133124919ce393875b0d4609cc45289d50e9919c65788aee8c871ca438886490eb611e445281208c2b0ffc1fb8b008bbf023c3728dd68b13126c24a91c08ac3474c8c586b523bd14a66e5909119fd12268ec8ee9093a473217dc7290d3e221417d885f0cc111ce2c5868d13a911be98c865128da1b9488c4431a3261b221c5c52d04f50dbe06780c306dd0d760c8888c84a3104c002825104f50d4e774834b892e473217acc431b810a0671086091be5073e0e78dcd1c5e36541408b9e850731a41ff8b4a850331ac1ff8b4c81730df41f183e505963b6c05c816a8223044408a4273822a1a7459a42699b9a2d3470786df1a3d096e43a8da3162e36bc2378cfe844f1c7439181eb141506ee26286ce8337195c36841419b7e38f4702412988d23732090cdb3285e36a2081c4690205044608881190d124b52088c1190d1225c2056c8a71c0102766358e351a3e27dc6e64009813a0504004409d80120274090890a813b0024094826b009a044404e928703360e7c05689168337002455d8129813a4a1c00483a302ba10ec088839d00120e8c0258917013a4e34056c5d5043d002600485f7001202b40cd835d0a224b1c0dd81bd05fe07ec19281288337002404e8205003a04dc32181650bfa161433840ad815a4b7c004411f8e3a1c8c2ce80f78be2186a056c009128e047c056836316ae0444004839b122e014c45b801f159502b60048947023e04440cd87bb073602b443d872107a6291c07b809c8423343470988cb18a503ee07d8c5e840331cc6df41f59b62118c6c1419b8736002404e834f06c208140b2814d01a1047e72c800881f736fc6318e2a801300249548009041e047c04e800901f60d74088843706a60d8c2de816d02d60e6c02b814d0a5207d208fc09d001203ec1ae843706a60d8c1ce86e30f8a18542de8c1c81f70024954809d0012047c07d82550bea0bd41a585f30bd6084421b819b252a08042de84b683370e6c0cd42118c8218fc25b419b801210dc04e85bd02d6053459b910a81f700249548009013a03ec2de8b5881f7047c004809d0736015c108819b063e10c41b680c301f607d688881f50b7a25dc88542118222066c218834f0012084404e85bd19b1080695b937a823f002408f809d116a21fa0cdc8d90011047e004809d0402047c1ce871d0e460e8c21d8c2d02a2066c5004201801202741a78201086216f40b5814d0dc5081e6478c6084030d3c0048211023e10dc10080d0801302749438008816f262421d405980fe021405f80b709f100260048059044e149a0e3d07b1c5106d65a08e071e6634620c7c473243505c65618e9d0f5d016600483630a1600241ae811106c622dc3e2817100120d8c1ae8111038e027445b87c5121a435402c80570736096c0fe88a302d5016604e84870e660d74088835306c649541ce87230e4201644da945b26320a0c2ef936e8013071c00e8009031e30840da8ab510fd06d61038057269206d2103c227073a016461081b5935612a20c7c90d0012089c0e3809d090e081c1d19295073e1c841bf8059122e0954029818f090e13e4254858502ca07f41069059146606d43654227810601fc3df82ff0005081e04e81c7001200741038057269230841cd80570336121c447825b044e15ec2544207813a121c61e418f8716063a0cdc2af00ae0e6c12584dd0ce60ab2004c1c7003a243404e87bb040e00241d1839f10f64d14390805909f21f4407bcd7501ee12a2004c90d003a071c3dd82070012066a103c01500fe) (q (ReplayFast.packedGroup 6 0x31a46c9808b1695027644c92fd013902c60c9807721c6104c1c4839d224e0dd432e803f05c608641ea894f04861ed4912853d0ea1016602c85f5000901660028a6100b200142f985eb101e002414d80b10d5231b2058cd1916822784703405980b21d0410f805916fa02ac00285f300120a6c058876d0e52064c44c885d21c6104c23686f71f2e02fc11980fba026222205fc39d224e1c8c38e8a3123060b8c1034059800a17cc004859f0b7a171407d80b100b22df439086570a0e0e7c0348161017e14bc54340fb8e520a6c0c9809d0e8a200c34f889d040e40b46b140b1800a02c42f9876d08da03ec2f5823300122df405580050536104c051813302820e7c3918117038e1c740b841c78b62119c7cb9005216a1a7c0f6414184660bec3888729113220bc08e847d038d03ee00480b10eda00142f987290ca20a6c5be83a3073a0474391871d079a226441780fb026605c42d884670ab605045954171801204cc3948170838f1a8c64341718e8a200c0049305028220f467a83bd080636bc0ba8b1682834c1420a86010da6227c4bd848700d104ce87185b1077a339207dc46d0536104c09990e30dee470a058c65100b3002400285c50b82167c14d80590466028e35182fb0dee1c4459d8c8680b3002400285c50b8216f42cf872905362df41d1839d023a1c8c38e83cd02661bdc12d400580120a6c20980a3000a016405887410e7a4a1c2cf871d0e5e0e7c1ce85ef023a08cc99880fb13aa050444c8745105e200c54984791c7a4ea207dc29b0e5211cc44c889310ba485c07d41418e56393c6188dbc824305841bf8110816300143a08009000a071c058873d0e3a0e7c0b0872f0e321c6c2df814104a6092c051846d00b204849ab848d002205c44a5412193aa11b42098120838f0014058873d0e3a0e7c0b085bf0b3e050402c80a300120a6c004873d0e5e11cc3948893242e226442e871d073e047438c871b04a6092c119846d082603ec26a894b02424d5c246817188b233044ce8a370e090486246827a81f71a34321925f024102c600285bf0b3e01640a093310466028c004829b082614ac0e380b10dda05c407d821103ea2264449882f242e3044995895082e30a6c0b841f58e56303472a41c793aa05c617d87290e221d14401869f0cb62cec1b941419e620012088c2af18120aaa058d2830009016600280a301620444125825300b2041439e8719086104461d1839d02721c8c38e8721052902c60588741000902c600280b11e62092c1298409129502c600285bf0162028c236800902e20444941848d0a56104c13d815b04d6162431d41118012104c058801b000a028c0b886570b7e167c14d83a3073a0474391871d079a185c088928302821cac6cc8e5682832264449882f242e2d5499581408223185c004841308da4a0c088912f0c2e197c08891c482e3195c0178805086102c60028009250611ca04ecdcb1b2650ac6f940299a3238b41bd8528800b0e2c119800901460a6c0fa90e3013a00142f7880f02e222640da885d25f636e46d78cff05722c5a002c38b0496027416a81f50012438c051880f04660a6c209846d1132217401480b127b6523400286f705dd02c68e18201231500a6004829b01460e2c11981f521c60274407889910ba02c4129824b0b3e171c00287210ca60e7c4a5811d14460c2c53f400580120a6c051838b046607d4871809d101e226442e80b10e6600a42a382530496104c002872512960e6c12840b1901e02c40e38e2c81631bdc34690131c6100a64078171036a1bdc80940058a9200a40fa80090536028c1c5880f11322174410846d013a438c129824b0466104c39985d5090e09ac22c827b13de0c54613935706ea02c41ea80050ef62d048098b4a813b07d404e838b04a6092c10b81050862195c4a585ef14de26e447a82b914ad085e051809d0716094c12582170cae1b8a10bc253049610c439f880500d107d6004809d032611bc0cdc6a30ba10276004838b0146203c125841303ea438c0cd809d05aa1b7c236852b241a47048c482018fe61bdc3bd8c30833700240fa90e30716028c209805908da14ac0cd884d23b2470437b948c8337002414d80a3071608cc125825303ea0164100852b08da066c2e342018c8e195c17d8a7f1295066e00490e3082616141c5800921c6094c20987230e3a0e6c1e68251033601a413585d5042d07d6004838b0146104c0c9859900b209f4295846d147a470c8ec86a30402147c0fa405984a6092c08283270e421c6432b839f051e01644a543278d9e0c9c364427d8146171c00481930b3211b4295827d0ca2087a13ec009082609f42c2c39f0af6058413d427d8716208405180090326203c129829b08261c8c38e839b079a045c351875b114a066c0b1895d164e50bc598419b84a6092c004827b0b0a498c0b2827d141e01a4167819b090e1bc21c5c38b073a0dfc390871d06ea1c8c1d18139025a047400480a30536104c2ee880f0ce6438c39382d507aa1bbc2f781710a520c2c3a28ae90b5a200c07f8d108ddf11b4055877b224e3e5c8e186ef23051dee23184671b1d1c9e00490e3101e04e4096841308620a541e69263126a06d437b91bd238612849ed939b1dc11bde23284671add19ce0048413032610c414a83cd24c624d42cc8a3d239a12548e145dd8716) (ReplayFast.packedGroup 6 0x116c3989295005e043c016837d139a167c2bf80b901ab17bc1ae40b9801200143df806b005e028c0229295023a4a2ca1d8b7d019e004c18990fb0da602cc33b80ad971e1a5c35180ac816702ac2ae882b242e1d248128cf6815736e405c86071b5d028e02280050f7e01ac016943b06fa2df4004810509860c4c067835c80d31efc94a802f021e0df4581911d01662232022c069000a50ec3df806b005a00bc945837d001202ac229844f08a2002c06a8741008a028c39a80e328da064c05f837d24aa49a476d880f08da08cc058883d0b5607b4442885f202637ac2d18dc0816341a41d6915e81474a2c94a811d24aa0df439985910bd611041ae80cf03fe0c4c0b5923b0d921b4c0998741101e028c09080bf036a221c05892bb10664fea090c5b1077a2de4074c68d1a61028e3a0813302e10116002928b00d202ac06a874106fa1efc035800b08a2113c229846d24aa08cc016929528762df400480e90e6a01140718125247601c40ae852f0d92064c05f80a3107a12c48d6842d21f9028e09086f9014638ba092c4b7273a0ab2074c5eb06ba4adc29240d580d202ac002837d0f7e01ac0058451089e4a54a1d800902c2035407182ad01d251b41a8831281d300b41b780e8824321cc34f88a081ab16f42e2873481570014945806924aa1efc035802f252a50ec1be80090156298409280d50882048491d8153028106d64be8414828311b40da814083db16941fb81c787f22b1a0dac49f09561fd48ac414182661c143698170826722843468a74824300143df806b005e0df4a1d80ab00d2035422081250012048415683510f5a2674189816b0bd6053401f40d5a4aa002406a8681053e1c12090c0050f7e01ac016837d00120484074c0e9111904960348005252a4a2c0b0863d150d048688e891481570014945846d00d24a5405582e700e214bc06e40ab82c218f41e94069800a1efc035802f252a4a2ca1d837d001201a4055873d0e821c6c38c87310e5e05842368441055a0d4418985ff099233a2055c009000a4a2c034943b16fa02ac94a811d24aa1efc035802f06fa048422081250fa2002c39a85830b22050491d81330e121b4c40781b5038e073e5748b0f1c05071e2368fa7156e21d43bd86970fc506d6407867102e226547014171901e10542008a8082830ab40b5836511864a72092c005251611b494a812502c20374099c0710a59049600287bf00d600bc1be80690242110494582ad06ca11b429683d2824349543df806b251650ec0048a6b0b8e0354090844f28da0c4c062852d283d0486340892104d6309c9ab937881ab1b94374831280d300143df806b252a4a2c1be806901aa04840058731091904862958a8702c214ac23680dd975e1c7c8f5849b23c9035610f8069800a4a2c94a87bf00d60df4034872f0eda11b4295800b02c20f4a05ccdb9162e13fc69a40b1880e34d2034c0050f7e01ac3298a6b001250ec94a811d24aa4a2c1be846d0a56171c9ed80690a9a037491d826b01620d0c02286f90d92064c0e740b18ca60df45fc86810992158c39c4069800a4a2c2ff403f817207745cb4005800a093c01f830f000a093c3f79445007e4a0c09040598b8a0c3a023c6d51b9900fe02c85f5000a093c2f08005049e2ccc004841308da00a40238193017e087ca22837f049e2df41c4866309c2449c16c8275069252a416b8f97230600fc10c82430f6a1edc96887631f9203548a6938d1dc1011e0048005049e2ccc3f78059288a2df42da80690bd6087c2708a7b016200a423687210e46104c1ab804702e6113c151852f04f5011ea548357013229ec014846d0c420b64209840d1466116429781c303fe14943e582ab02c224540238601107a0bd437b8133085243aa058c4e10e421c8c0588173017b113c15a40b1a9520d5c04c802908da188416c8413081a28cc22c852f038607fc29287cb0556058451d8047a3863e7c896896121e6011c05e4099a9560bf202cc0050fde093c599944506fe1c743918009082601642f7809906b2276c058812503264b1416b8117054e033c0b0815323d104965be810528da222a058c00900510266002944500b200245be85b500d217bc1278b33082600a404c8193022e0dfc12780b10296087a08bc5c727b6185c6ec91dc816347dc17e8301069213bc8a34099801200141278b330fde2df402c94450b6a01a42f780990e421c8c08281bb21f614cc058934909ee0c0c10f845b023a00a438e8723082628cc1518117091205542e3859d0c02049417a81330d3e2baa099c69f04d104963518ae710ea313a08bc59f272e4f6a058c45909f21f2c17b82a880b300141278b33288a0dfc3f7800908262df402c819304da438c236852b016202fe37b877b1b8102c68e0884d241a057c35c90ea80b3001412785e116fa00142da8069049e2ccca228721001217fc26486cf0d9216d43f783810e46104c23684590f960d1c56a812502c2054c9ed8a80805316648714005800a298400285f5000a00a400480590be617ac407819b0369016600480050be611b40148b7d0156104c23986a30d1a1bdc7cb8d9118ce022c5a34029801200142f9880f00b211bc014846d016100a60c990e3005102c6004819321c62df405580050be60a6c20982750dee3e5c0088069005e10f416a9183016208cc44c885d2026))) (q (ReplayFast.packedGroup 6 0x8c61188098879f14fc11643cd824e05920ccc19926b10b1e16393f6872b0e542ae438b85ce142a1bfc0d720f10dce0c283e886cb13140184361a03a4aaa1aec35525bd0d4e0178c7486a3365c4944249859201fc124832686931ca411f921e849306ec1c2824880ff0b2485f81f3037601fc04f8907056a25921a3c649140d0cfe164804484e709cc1fe827307f62af2193c2c90ae61bac022432183fe4c6218cc37d05921e0c151893f005a064218ad29503fe0df460a4313897624ca0bbca7907ea2b5a038c0710d461cdc0bb830f800a1e1a0bbc07102ed0bee234855a85f3172493142ef85624782128c3b9077a31f2038c07104a200241774251801201c4128869d04d10946038825103260b9e328831884a301c412882e6817b033c19280bc85cf1a2c55f4071800a2244173836300e2496a17ac23f01163dba173c00905ce2242177c3b911b901c60388361055d0b9e0c982e70ca223f418c42e78b66094639b8250804f009c55941bb8cae06ea16bc3f90f390b4606189ea843f087c19f42b581da269a155c2b123210aa6158877c854f0b24a568017003617b41518721267e1e0a151c4cb01a50a861648481127e28cc33f429f87b6244214dce3f0f990a5645b892908690a3e946913a84fb1b4c539427b8a8616e430f4269877e09a2139cbf507fe2b4a136c3fd0eb509a61dc8b6e84b7096c1fe83fb1571096e5f883ff159d094e18f837084a30024002824f8d461e1a125c40b02ea1b72121cdeb1c0e38b47208d8e843f00149f442198b721e5210bcaaf1746022c5ae421181c61e62103c5370aad08066c78e07097a38b20ffc005294907d60968139006107b61be800507d224fc2a741cf9a52358425e8d48838f014c17c41b5a88646d41d0419b954e0fcc5bb4171818a0d3419286af05fe13d4383415da61a37020a1ce17168207c46ad4141877a2d42099c60d17ae2f042d08bb2825336e42348d86821f043c58083f319dd04961648c14824307e49e5411f8e52494a08cc1291b29045e25e8cde821f0fe41f68aec820b1b2c36686570995038ea56805103e502f60e886ca817309ac0b440b3880e272a051c615183e18540e3406b819e0b4449f406987a201161f1893f0831008e022802306a501168de8ee10942470a011c4ad09263b8a005d031075a435a002c00b0bee0012005c0052532002a009c54924b9002e00280690016004c0358023288a276c332888a80470014005801300d60f3c01782d50012064c20985fb008a438c05980a30046052c80380b90d1a038a011d3db0b8e470c011918a80d7195c03586c9288a02f444540e398ce27dc71840b99b961b6c6e340a3a38e463c011c467004501ae00d802d005e43ec29882cf26ba031481040239b9631e467f400b8146008c005848d250e087a011c00b08a6111c00285fb0172004c0048413090e14ac364819325064f6c2e390e3109a4762005c005079e002c0028023128d00fe38d871908b1008e3918cae8017004c22b800b110611242958009082611cc2c491bd094e472a005c44908aa00142fd852b150e03742e38161128e52c438e800a802700142fe8005002602e40048413007e008c0138083007a3f6c2f885b501c6064c03592831522295c502895510f226e2071c0830192451ca36924c807f001400980b9005e114c7ed85fb01c6043c08287410e7a1c74397839f007e1bca082c02f23ee276c004819321c600bc8fb84470036104c05f91bf230604142438a370de614b4053832123823e5c8d184d905be30aa087d4b10861038e00980e325064a1c24640e3800a004c2fd80090826038c0c986ed21c6121c082c5f1022d038e00294b1002602e42298451128e1c7449240b9810a113c01140b39a3231842be8dc0815b221443a8b3b10be154a009c013014717f4002406b804603243794013800a004c4a387210e460f3c22c80698022008a009c0050026011609b876a8027001409b80850046112400980dd0a5a2b14038816c802700142fd85c7001200144a3871d026e52c404280230892115400d84130052002c13d87f926ae2b143e0811e801701240b1815b038217942ce4005808a17d400287bf00d60114a1d8009001643ec18980cf01c5002e00980050f7e01ac1be800b223a405c30e400b808a17bc0048005287601143df806b00262df41be9295005a002c33a802f1fb61b4c0348451023a4a2c1ae80cf06261bc43a0880f0bbe16440e780a281573f7ca4640a39ca6066c05580b308ce219a034c37d0016114c2bd80e3019e0c4c87d86750919004e02285f5002500fe19093f48027028c02280050f7e01ac0179255251650ec1be8b7d001201a407180cf0186447400980b9062643ec01f826b0e821b4c32b9295023a00b41be87bf27b602b438d84590bbe116c29980b304e6212a056d3db06fa112c34181431b3202b46ec40e3805a0df406a40b9800a4a540b0859f00d2028c022811d24aa08cc3df806b005e4a2ca1d837d16fa0024067911d00260c4c87d86570da602e438d845908b6171c3978441068e271c38080e30aba20c4415885f242e1d2459a88770231038e6cc8749114a22ac41688551e7647ec8b9862b0cd20a8205cc005251622e2034c009000a1efc0358045005a0df403480d5223a46ca034c0a3000a1efc035800916fa0114034871927aa) (q (ReplayFast.packedGroup 6 0x35cc209824f24aa018c0478809153902c614c82872291023e1278413252a04b41be89471ae649540318057082e02c40a9889b03ce05448ab832d078a151c4e6821b1022023c0c98be9172a2f9436d8220811f023c05e421b8826093c1be8417252a04b46b980b102a605440f3915724aa015c4a383c50a8e273444d832d064a018c10d828b2375086e058889b065a0c94209824f252a05440a983c9080205041488e5b22f24684788910d0436037c216833d05ba1052148c413049e0df420b9295025a02c40a9815103ce455c92a8057128e0f142a389cd11360cb4192828b8516023c36540b18826093c1be8947052201149458d7324aa0504404816b141e17d4146846d01610a46127841324aa35cc469880902d50a2e2d5937e80c7018c06e427181360bfa127c741105108868dd842d221905063a0824f208a20a42da844321d209c44c0822122ce09ac064832b1dd2050412a94851296064c5f4802d0ac226cc227834b238505061279045105216d422190e904e221ec8d4918b02820b7c7cf8053273109c6414824f208a16d422190e90516466417e814182822d72127c2711052093c43d828ba8ee4882127c2710532411441485b5088646a412790e284e30a2c1388297052216f4891428b8eda45aa138c28b0eda09bc1388019018a01ca145cedd05163ae42dec76d22cd16d620992ad24a9169687486a713a90ade2de8ca10b820adc6db85a50d1236c215bc2b71a5a16d40028ca10b8215ee941857a8b830ee46dc42778c9a1b6c13b45b5975216d42dec2b7001234b22dac3b719410ade1da83bb194200145d44277856e0dec13b45b3999e0edc5eb45b199c60fbc68f45ab8dae1b545f045a98d8a488a1eac5a907a90e6e1cd91428b4b4a0c6d94599876a2d8a1e2c14d07890b0e9a08ce2857b0af42e6867d000a2f920c4c2c305fd03460c480d103220b0c1f342bd8b3238cc60282bc8b331a7c71444b78a7e1602254c3ef08a3102c9b442bd857a11442fc8d9088a312a471485991c3a1464396846518ce11444a18b46857b12a47148451096e0ddc1c48dc70e562d1c63383ff1a9e0af22cccc6708a22d1c1ff800919ba1cb41bb8e291a9e17cc25b82bc88a317dc2288e288a9b181c8f8827d247d11462fd8dc718ce002466e83fb0e5a17f470e8d4f2236114226dc837285d12a60048cdc8943119c9fd42bb867e11ec1968148801b003498c407180e200142f985f50c8a136c3c082ba86671224250833285130df402240dd86fa1532038c5f50be611b42fa80dd00e20a2425444db88da12a2144d23b0e15037606e87411052083c32240dd8e8217dc2fa86450e160d6414485f308da17ac06e926309b624544ce44db802a009447a8a05131a288c0a2812309b516463048a8522f509461289407197113be39484ee88eb393423a81eb1449128625984a1239510f621e8c00841326f410480d08b1b1aac2c686991a8e30022c6cbdf0d323182255c4ab227a2b7a2c4c32f255116161fd923e8b071cac20f457f8a7e183c10e457d86a6132a13bc40b04ed15ee3a0864f02c6294a129cd7304a5154e07889a089330edc64d43d1850e0a7476042cf876a2d92165cb95080a2e02090c0eb1bcd01366ec86a3166900362fb85fd009a00342f885fb280a001435d909d05d6367c123404d809a126406c400d809a17dc006404d84460b3c81588c72661003609083d104b2097c026801b01b20b2c2fe85f1099651b4860800c855b154c24a84af1d4d0036a0282ad0e7a00343c5412187a2096412f805300ae013411180832392506c3a085bf02410f4612f857b07a2015c00280090446018c94a82cf282a4cc22bdc3d10bee17f429643d1818a0f440ff901a84bf088c12f8005222115de3c1872101a50bbe38982ef0619158e39683fd1109155e325811e86930fec1a4449983fe09621eec3dd1ee10cd606780c306e10cce77184991dcd0cc61988b53170e0cd45df433186620ccc69f4329800a411402283290885154e87c84a31d49153e25a849b1dc51536022831f088515269df83e48a5f274426545298e521cac5d54339818a14b2198c33906610806100880c8a4b370c5d18bb30d6e2f02290c0050d211036231840c87832f641e08cd08463493c11843c18782355228dc7cd252238f20bbca7902ee2be2288c511258e07bc20085158c123922238c4711a2a31da283c6090a3e13e2054d31b0152208415744098c9a15da0bdc5ad0c12184c2048895115620e441d85210a2a45ec996882d10a61b84538862d024605ea27fc60909f318ac4fe8b0c88e711cc148828b1dbd13de28d8e1489df1cac3968ca2813b1ca405f811f013a192c2d544e189b22fa45898bb289b32e541fc8aae89ab048c3a288990fda20bc2338dde898b074438144c39696048c6e544b79b8e048c5a344aba27a4bb224fc123176510f661c8123158d107e2d0843d083e2922249c60926a238fc98240ad8e5202b223ec72908ce02b2239d125052e3aea238c3ed07de322a237c175198911662338c8c88af119c22444558bf211c42b3445388a630041f88c7688a70fec1f78c0a88a316b4056444b8a6e1632224c5ad097d11063048a99265910f6304942326a110c669a83f5195510a66b183f519c5103628c926a881316b4201c53715110f56667921919550f4e9068c371c45) (ReplayFast.packedGroup 6 0x56609d8191000e00744c5872d14aa01e403e8765107e17ec47983fd1125001e00481c512d61d042e18a0d250e289c03b807b0c2e1034304861313ea22ac8bd932d0da610042fe8435086e4d8446b81591292048c0039000838b1d042e192870b3e01e403e8077041221243d4823104ca28247ea8513038a17f44684265a50e1d042e18209108221442cf807905361d0a118c209108620bc4b489630a7e30cc4b9420980f201f412b92111411064609d8a6d147e06449438a2c83231d0403c807d0bb6210c41785c3056e407c52d413b80f201dc09d87410012064414b92870b8628b415b85f10bde236c4fc8513250a50220c8c009032217c42f781fb11924a1c20688d083f717c42f688cc83231d042cf85ed0bde064439683fd03f64a1c2498a0883f71d042cf807900ee048c28987a3105e157453881c5a50e118c4f8419192c6257c943840d12d105f603b86670cd23ec436287b2827704ec2f888f282af01f403b807b066e1dcc3bf413b82760536004898a827704ec2f68a20827701e403b8fd2825f32940028bac824b0df419440db86fa0aea069c1fb041102f632480bc81930ba445d40838106021406490b0818f17e401ec5fb01b604f4204922f0d7617cc12380f1110e209c28c846509be12ec2f680db027a17cc12382eb0c0e03c42fd812f027616e4063868d01a600f42e640d381a61c8409240c7848e1aec28c922f0812064c0e288870856209c23284de807b1ccc2fd854304620e1c50f80c7007a47a2093cb071a5207c46c340db8be6150c2dc85ed0432036c0b68167009e053422a84470c36164c684871d073e173434680f1889a4d6a06dc2190b7217cc2fd854301b6013c078815708aa084c22381df0b29036e2f985fb141e309c10c93ed01b617b42dc9169024e150c4d781690832064430d84610846115422385931a121c741cf85490b9a1a344ea8332824f17ec09385b902fa17ec093826304ca04f435d838b08ee111c2dc8fc6871716e42f985ed048e48d417586070a320e2c903417d82fa0862215ce17028618ba211c01b264209ea20bc46f18ed102656e86a302ed0f761ac8828878b00c44839478876735cc3574365810a0d921d4c0170bda17ec0c8439b972a2abc0f88bd6858f0b1c06c41fb83f610e21c7cf410ae23eba1c5c38b095a1294786438ba3da12cc77a434d8b4618421a5c5a316e50d16282916b08690c2600287fa836b17cc2fa81b4843f40ac0ff8cd2829f016c10f4025829e00ac01280170f8d0bbe2d3859084fb147c134c5a7279906660cc8ff8841f181ca05411585de17ec1508269155a0bbc2db82a116de0ddc1fe820f17aa0bbc3968bbf0b864a8c3b685ed0e3204545f18bcb0a7e28a49c7922904fa2f9a177c2a104d24a1c5df8bb1041e2f541508b6f06122ab40918a71105a21441778b930b5a182460d912886132ec49438bbf041e2f5420685fd17410bbe1508b6f083a4e92150c2a1023a04f45d8820f17aa16b40048b9305de2ab41fc830b17b90a861508beb041e2f540048b9305de2ab41fc83a3073e08cc38e92a3176216b423e8bdc85df17ec1078bd500122e4c5d885ad253239645bf823307da17f45d08463015a2f72150c3bd00122e4a147c3f70a810436086839a804f00ac01341e383c60f720b8c32d02e1083e1078b9314c2204a107c5f7124e2ab410782ef250e233c2e2876d177e1c7438c8be30be62ec429b85f50bd610ec46c8ba117960a3c200831f0c1e259c1b68b7f05422f9c9bf840885df0024134c26917d509de1f8827685c3101417742df871621fa159c1b70fed05d60ba82b30f350b761238af72506332214bcaff15064a0c66742918daa1302145cc8117162da20c4c34d03110a16396838e849f358c215800507762faa110c24f18e208841428b76849f093c110c00518e208841dc8d1084430a2c11087408517001463883b519cd0a1600483bb19cd08869438d010b860adc0048c712506343c142882b04410a1668082b70a6e281c3248d0c849f0edc5bb4221a03e343210dccc51972326c72084c083ef411495682fc83a70edc66241c58326073c17586bb097a23ba066c499174502f629b82e0816328cc2b9408f82de0692030c54f2396128c773405f8e5248a2025c137011e02f402590e900be02c4774405f811e050405e804b21d2454c030805f23520c2406f80cd1b4a43cc4818a9f150204f408390bb12c207140e987610ece1da442b87b10eb207dc1a2860b0a2e2a320e9c06d21fe074c01d912d238613cc1d9848880bf023c0a0824f00da023c0a080bd009643a48a9838921e6017c10d87370dce05ac08389608437012c05e90e9011e0e240a0915321e6017c54090e9011e3e7c08389610442023440882d9266e448202fd34521aa44b416c805f03a503360a880cc8163023c0a0821a809702f4047814100961694142404b80964e840584285a2a60a147744221811e1b9c8718960817b023c2219255252a015c05e948319a502f60478141017a46a41d491488163050405840bd811e4a540a0822104fe02f46d2824f82a22a0205ed29524aa015c047915b0886050454081e1224202f44088b9484434a5492a8057011e456c221814122a6108c12780bd0441093e127808f02822a02127c1e110224482110cb95153a086e0a98a80817b520c0c9408f8282))))) (q (q (q (ReplayFast.packedGroup 6 0x4c9440088470eca00be2f889c88003004c03c80010c0200bc49b898f07e24c949aa8636805f0004300807900f600bc00290a1015d00be000860100f201ec1da90a112ad000603d802f000202844c78413080e4632050c07b000200bc209840b2319000600080a081971afc386874480034a1c00040b5880e4d92000c00101ee01e403d8609133638644e240018cc640fc0178001016a06bc209874700f6438472780ef2312189c09f40b580ee01ec3d9866d1eee1d1c9a78f84805f000401785f104c900be00081b7002616a401780b50e06077c000901100ee3e847dd851f084502d601780130b521de403b80ef25060e9c3e88266805f00040178013016a17f419c85f118dd02d62fe9356805f004c2d48703019600bc36380130002077c0be935d06de08bc2f387250e621cbc05a86d7074d05f600981df202201dc0be81950c4e079437d81b11ebd07960ef85bf0169065603b817d0c463e547cf86fb084505f603b87471f39032e0db8000805f00040db8001005e01dc00980f70b52032c0d88f6a819716a403b86250b7e3ef2017c077002603dc01781b725060e9c81f817c816b182451c402f8b521de47c181af01de437c31391748003004c0ca85a90026065400082d5005e4162000c195002601e403b807b0d8e00047ac90d101de433438180cb21661bec4f190a1136100060ca80130ef201e403b81e500024d7400c9283074e02d47a386671eb502d627687f88003065c03c807703d203bc7a38f4b1e8a07040008e3b1eae189409f4001800202d403c807702c23984216827f24d907a603c8077250606f41d387d11e8e3d6c3368f50827f004c09f41e58026079452d8729027d07960f4870303c907a62f885fd066507962f8835083bf01e403b807b03c9065603c807b215606540ef41e5939e08844a08a670f36148c147413f80f201ec4e7813f04421d7c3cd41df80f601e485687470826428a0cac07900f642ac36985d300f201ec0de908701ee189c85380ef89da03bc29640f780f201ec4e78e190441028694183a6802702840ef881d00ee01f403d8f89084e004c8088f9a802701f40ef80770142004c0f28fb8802717f42f884270142077c40e819501ee01f403b8fb718763e6c15d87310b6e004c2ce854b255637fc9ab8f671f66189c1c5401380fa01dc40e81951e7a01ec7c481e9272a1b0c92680130b7e307215dc0a100ee01f40ef8427103a30ec7cd85f1032a3cf407b8fb7057615d47d5848d03d301dc03e867907623df20f2c0f70855077e07b84270be202840ef81e50ba601dc03d8c3b1f0a17f403d80770ba6065479b8f8d24c60c643d98575057507962138413014203dc23741df884e17c470585fd01ee109c2f880a100ee498c51784cb005a077c0ca932f0632079415d81e91f5e3ea41c7846106c2273a230c329109e434a0f4c2bb00ee1d1c7d885751e85079603b8fa11f323ce42ba8a2d0c0e289a0efc0f7084e028403c80771eb23d6c3a384131e9903de2f880a100f201dc92480f7018607940ef81e9103a17f40e092631ea2185c27d81611982398424e8f54884f17f421385f108c20b2426744618be202842e9818308ee11842674477899e32d43fb446f80ee01ec7c78f8d0e8e3e12230c07503e61fdc1648f05088a174c4d18183054628641a94427814201dc03e881d00f63e241ef8f9b03060b242f880750c3611847db856b03623e4c7b384271392181c4e7446180ee01f403d8f89207a186c7dc842b8e8e3eda211c9e3080a26c21b0c40504410aee4e28405133502860db80a100f201f42fd85f108460aec4fc89bb06c227d215dc2bb00f201f403b842b147e0adc21cc25708d21f3a215c72900fa01dc21589c9141a11a4272881f104a2194442838d07ea292c3c2896a885701e403e80770eca181c4228847104a22ac272846923ae26fa15dca5b0576274a211c5f10bf602841c58329084627244cf8a0d07da1cac449442380f201f43b28607108e22ac2118637131d108e03c807d0eca2124401807b0f36264c6cf8996871701e403e807b139e28fc11082b724721e6a199c07900fa01dc03d8329103e0cdc19989ba870f0ed414b43618eca181c97f433393260ccc4fa435180f201f403d89e31362293c199c7890f350ca603c807b261e0ca44e4879b133d0ca641f807900fa1d9218cc19524c61cc4804852e857701e45098dab14890a6e3bf886b11524d8a133cf811f7e19b47d7426596920d820c8c68d074d02be4c783bb11fd001e0038a6114fa02bc5478007071a21b40c8814d8be62882057c14d12a6001c05788f307fe01e403e85eb0be6295451082570e56489a0a6c0af000e17cc5108191100205344db85f50bd6071650188f300f201f403b8a5504ae21243d4851313160c641088647046629f423484e28323001c03c807d108e095c0acc5eb14a904ee1648350815f17dc003c13b0322001c13289b7038a01f403c8a5502b2288412b8847115650bc20080af1316001494c837d0886456c94a9045166e099c88e8948815f01f403c813b0322001c52a81591442095c42388ab038a09944db87490da650bc20088490f5201dc28988f3040a02bc7828483151e39f454a40af92a601e41fd80ae84cb01f403c813b0322001c52a81591442095c4248803029b46c40a641c582760644003860714a9) (q (ReplayFast.packedGroup 6 0x4cb40604001800200bc1da892f000a0eec47b400180fa004c03c807700f6016400280cb00020a3c3e987d7242e1e9c17482970a260adc9c09027074d00060658059000a004c00083b5052e260c06487410f424a1c2cf8b1f12d1016603e83f9002601dc03d83bb01de07bc0f88913027e1e943ea891923220bc447d823300b104fe00985c500fa0fe40178001000e01e403b85f31212144c0d488fb023a4a540b68167082643a498d81071e9903be03e83f900f201dc0d3807d07f201dc03d87a50faa03bc07bc23305e103be1dd807b0f3e4c3c90a88ff076a495447d407d800e000446281950002001c1da88c480eb0004003807900ee23144ad8513137d015664b839e805f03bc017801300f201f407b813f147e055c15b80550f3e20fc2ed807480ab03bc09f802f01ee055c15b8a3f000e273c009807900aa0884202874300eb16dc516405581de04fc01780f702ae0adc0098007139e01e403b83f9147e170c0d4811d000201d403e81590bb6175c2a28a2d0c0217e42b387310b2645a42cb9263088e2cdc02a881c82b303bc09f80f7000e273c03c807707f206a408e9295052e1cb49134157947e001c4e783f900f201f403b855104ae0e2c42487a90a2606a46178296827f03dc017813f148a001c01789c907f217d42f989f5035e283209fc0f700f201f403b807b02ae056409f83f902fa17cc50982570a7221240ba87a9134a144c0d48c2f12e505f61fc807d00ee1ca4431413f800e01e403e807713a610e409f4159800e01e403e80770bb6211441285f302b2274c3dc89be82b301e403e839082af001c0ab85f51375055e03c807700f60fe40ac88490f52200c0d4879b023a01e403b85f502ae264c289929512bd056603c807d04ae055e2fa85f313d904fe0098007137e16dc4e240f7800204fc422886b01ee056447440f7827e211c07b413f802600bc00088d700f201f412b85db119a16dc46840f7800203bc46d8007118a00bc40088ab027e409416486d30bea0412077c02f0002001c07788c502fa235a077c02f000e01e403e80f707e60fe41fe898f1392256c3b2884510d6055c4ef8445080203ba0abc007071a274a02ac055078903de017815700f201f40d882e90f3e20fc3b280f6836300bc003807900fa256c4e4872d244e1d920abc02f000e01e403e807702ae27243b288490f5206a408e92950572263a0abc007005e000403c807d00f60ba43cf883f06521d94522831525ce292a060d287138900be2f780c1000e00bc4f18157000223144dd83a5104a158c4ad800512061a844e9402f800e000406088c50bda17bc4df89bb005e263c1f989d3035f01f403b8d8a805f0304003802f0bde26ec2f689bf0002231403c807d00ee07544e983a708d219247e984e312b608cc10840c182ae00bc03c807b01820fe4174879f0f52485c987879b02ee26942f6819106fa13bc3a2419185921e0c23d85e3080224c436641778e521d12060c00702ae00bc000807d00ee05dc2f788c911be1ca40c888ed066e207c4129217110a0fd4060837d088a10040098001265a4cac46883a70e62151c35e4191800200bc46f81d50321065645d8005077622ca0bbc00102ae22fc09f8803115a0c1c46892870025055e00381c5000e0ed42f582dd000a0eec48940cb94c2004a017c00700f201ec0178195019626b44ef879b10021e9c1748176819700bc0ca8007035e06c4065807d00f6055c4c741b180f201ec0d8879b038b17ac4e741b18bd608820d7c02f032a1ffc400886b0f4e0e3400389d305d217ac52d4195800223a409f87ff10d605661c688de82af0fcc97389d2827f0004003807900f622fc3cd88c4805f00042f7802f027e055c0ac81778bd6298a0acc07d00f60a6a0abc15902ae032c464415991d209144ff413f805e17bc000813f11d20fe42f585ed14c6286c174872b0c0905362d08b1e827f04fc000807d00f617ac46d83f925ce296a09fc001027e032c46888ed119207ec2d08b1f105a304c46f40cb80fa01ec1fc82e90f4a1ea443580ca827f151c00987310002001c03e807b027e0e3435f86470e4a0df42f689fb142605dc269413f800201f403b886f10da1ea441382e908be2322017c5ef00260004003807900fa01dc03d88c513be26ec2f685eb137e273c7e9895b06fa10344e287310a8e1c9432385190ee9004e00389e9000223cc03c807d002629b4174879f107e00bc3b28a54805f29f400088f3000e27a40098a6d05d217bc50187a5104a01f403b916c8027056453e800713d20004479807900ee1724017884510921f5443587a910060e340098a8f136e17cc5108513131600142fa892b038a246c4a9402f80f201f412b814c8027001c4f4807900f61e6a000c007000227a4009898b000a0eec4954013800e00041da89e88003001c2fb80010be200bc07b8013102200bc09f817d880e03ba09fc07900fa0e4451640138bf6004a07bc3b512d503be03c807d015f1d9499a942e8027167c00085f1002601f42df85fd015e03bc5068a27040e27d2077c2090462211c3969195110d02be03c807d147e0adc55889f880034a64000402f805e004c49b8001253201e403e807700f6256c2fd89bf04ae2114050c7d52322274a000c001002601e403e80770826028420390b9036e3e6a050c07900fa24dc4c789cf07e2) (ReplayFast.packedGroup 6 0x17e42fd8b41005e48bc1368cd6841b103c53f83b717be1e4c14a40f1883a1e1c00280f08367102c68e419381a24a0c69c813f8d1a0652068c30904a103266ec8e2d281a38ba03ac20d03fa24a403a40c18bde01e2001ce450005028635180a10e6e0c3c22640a187721a8c0048c4b027e0024351819314ca526a03cc0c10192028403c85f71a8614642fe8d2280f303040648d4500f203040648a61250e38dc6a18d37092203a2060c079018203449418e050d263802068c0c1004201e42bd8bc48183030401081b301a201e4133857b1786146412442678b0e01e2124c07900422e9c9438491176906ce2fb80a081a302842fb80c100f202842fe8d7b1aca35f423380d11ae211249418d7e819303240d980c9076a32f2082c2c907c60114196810483ab092424082150de1032639480a10192034401085fb176a075420f8ba683ab02842fb8bc281a34a1c03c40c980f20ed40028a611c6e4a1c14b8c9f0b0632b2060ce3700f301e406480c1000a1a8c61140c180420ee40048b6680f32b2413380a105d6501403c40bd8da61b5c06840a1814202f40608a6105d5028605080bd0193030417540bd8192075405e869f1c0d075635180c11845032605e80c915ca383a0a4c469115e0bea064c0c9077202f452b873b0291032606080bd1516331205ec7410b8a02860608e37250e02f40508cad193e4a0c65e8457197d028605e80a103aa4a1c6e88a432506032470041d59c6e369a050ce3701424a0c3468da88143028405e8467250e09cc46a8b1901920752139c7410b3e048c43a40bd9c6e4a1c0608297164a0adc6e7872d06ee048c9418df91bee119c05e4267800a0522060c267000a052400281b3250603020d9c0050365098e002826284cf0024002802110b5098e01082a0836700845e2414980422f32050c149004202840028b8907f22a920a4c009014302841fe8cbd01420ff40a4869f1985052605083fd07f231fc4b6873b0d4e2d9a050c27315a602840a48b2f164e06cc0ead283165106ce6028689165905261dc8ad28177196401582cd0706075405d933e815f0024002809306fa0fa40b78443080203740228d7305fe0cb40d98de70bee05243e48bd7179a23ac05741b381ba00145ca844308020df42fa85ef123e2f5c5e68aaf285e10bc456409386fa0fa449f879905fa0c041af81b3012617bc131426588d22b3212bc3f707f62dc40048b9484a71a8c648424580420452023c0471b9508c66128c2a82bb2aac0ae422f9a3e1b5468e421f989a163210ac2c526be0bfa108cb9722b508261f68207880a4da20f2c72b0c0e07920fdc86903d314e42c041e58a720f2a0efc66f26d107561c1848a83a7114c06c84aa838b00845ef41b181d216846a041af88ea4b7a0d4c5a70a0106560ca81a91a7600141da8cb2835337940d48b1d040a10ec353869f17760d8c6f741a9836236740d78cb302460ff40d487410b3e0c2a0d8ce37035306a465981af800a06520d4c3b9057906560108bba81d303a4697414f8eb62c7a074c0e9029e00140108b84829f4a0c84e405da49e053c10a85668003000402e416780021d4a010c167004105f64c0947e81a3521415e402182fa09d40108345076e034435692830db105fe84b816482fb03441dd83b7035105ee0b68c0f049a252a0b6c25520850086143802081970f7c3e04021853a03441df83b702da00840bf802100120efc06883bb0d5a358a010c0d107760edc0bd81a902f60a4c0659255082600840a983a2819705ec06883bb04ea4a1c53088090d5a2b8c69f8d510c12032a0b6c9751baa05b41e883ab1d0605f40bd801101a20eec1db827506d60cd40ca81a98d5a32220cac24d04aa4a1ca34894a82fb05b41e882751baa25d406883bf07760edc0be836b191623e4871417d801203441df83b702fd05b606883bf076e05f40b6817f9ca21b620b6cdd504ea0edc1dd83bf12ea05f4004816d191505f66ea80d104ea094c0bdc0d1076e4a0c004869b0d5a336a068c0d102cf00240b341759682385c15c8d1882af055c21a4167877e0eec0b386a71ab5059e353816682db104c6b9806282cf0eec941869b1aa905660ff8442829b119422c40d1876e0efc0689283293103461db83bf077605640689115180a17b49438a610be20a5c34d8cb319a22b645fd8ca514a205320acc6a71905055e92a821f088504fe0048c4c81df239495140d1877e03443a080ee81ef38fc31740d184ea313406880ef876e5262068d2870b8a4a0c17280d104ea032c282916722d610cc0b1847281a30edc3ef40cb850e0a4c14e8299222e3b2c91d914a819300040bd40c18d4e1a345e340b582fe304a050c3f50b5d01f628f863280f7127c5b8407983a62f3203bc6d9076e045203ad1db01a101665a686d5169501563958744805f002401e400799362b7c0458c00800300041de800680270fd43c84007800e002400086a3077225ca003c001000e256c1df80051205001e1dc800180aa000400380751c6e004a003c007000201544ad802f126e01dc03d80a10f490156000800700fa00bc49b83ff00f201dc03d80550f4a1e7c3ea930f2652263c07b925480ab01f4003802f000224dc1ff807900ee01644e782bf00aa004a02cc0070002004c03e802f126e0ffc03c807700f606a408e9295131e02d4a388803115a))) (q (ReplayFast.packedGroup 6 0x9fc01083b51332001426040a18142523a1d2c0a117f900be050802e84af028412b40af814202ba05ec0a1017908be050822e836302840d840078142001a066c0a1019901ee050807a873702841cd41278142049a1c8c0a10b610e3e05084168437028410d424f8142093a1c6c0a10b650e2e050843c8587028416142bd81420af2165c0a105950de605091fc842f028410b436f814214921b5c0a108e10d86050845286bb0284270409d814202721a8c0a108510d2e0508430868b0284255433781421362199c0a126810ca60509494839f02840e74129814204a2087c0a1021d028e05080a2863302841e941198142046205fc0a1017d0c560508c408237028408d431381422702176c0a105d90c3e0508cf6861702849fe43098142433a183c0a116150c060508a0485f702844c642f18142261a175c0a114dd0ba60508a9685bb02844f242d581420f1a166c0a11b450b160508df4857f028468242bb8142378a15cc0a119dd0a960508d52854702846b1429d814235ba14dc0a119350a660508d78852b0284694429381423652148c0a11b0d0a3e0508aae850f0284583428381422ce2140c0a118ed09fe0508d6084fb02845eb427b814224b2139c0a11871097e0508c6a8493028462c42438142307a10cc0a11c4508360508d1e8417028467f420181422e020f6c0a11745074e0508c44838b02845e041b3814230020d0c0a116b9061e0508b70830302845ca417981422c8a0aec0a1162d05660508dcc808f02840238159180a38d20acc6f5111103ee231893a808f028407d80471a3a31a41f884c1005e08fc0ac815d16961cb479981758bd601e20aec0a116960de43968e210e8a1fb41cc84c3057203c20acc5f70142011c0d980fb09821cb46348d1d07e24c142f88e9c80b3180403840478012008405080591c422fa463484c107f605642f980472551056639682a50829016605080590142056431080d90506130c05092f882b302841bb872d02b2188406c8283169631a41db8be90e8a1fb40ae8e3502ea04741cc823f005d05d605082190bf2116c3148d9282bb02843968d6b08024c142f68e9c82b302840ac805980b213020acc0a10c420a046f980d905061cb41db8be9260a10046b5827d1c6903ee0508059800a00845f44047814200141b1814306aa0564017823f01f6011c1fd872d0bee135402c4159814231ac36a8c6881f70284002835503a60d8c0a1872d11322174023802f02b203ec050869f192211f207dc55515d208fc07d4159814200bc3968899105e49d41aa815901420c2c017415995d2119c11f8dde82870a4436c4139830e01e2073c0e717e103266518005175502ae2f8807880eb17f435d402f80ea17dc0558079168203240178d190e5a3cca078c5ed00f101d6017807502ea01e42f78075005e05d403c85ed1b822d0468c8e1701920fbc0d08d8e819305e466b402f805e02ae0bc8248805f05e401740758bfa01d2017c02f0bee00bc0788d5b040a335c917820b06ba0574630402f819201e45a08139005e370429c8dc119ae02ac5b9413981e2356c0e28cd70be617d46e08123245e31843a7882f017e4fea064cdeb01e2356c06485370a7e370403c85ef003a0832064c0c90302050c6308b4107fe04e46f581ed00f217ac70b8609113248fc98286d30802056466b820d0c6216020f6c181168237ac30780c918c20ffc09c8893245248fc982883f09761b4c20088e702de0f9439086c8830303c46ad80c918c217c494c8205245e335c2fb815d87f601e40788d5b1c2e4cec9b44139819204e46538b408273057409c4157a4524ddc91f41398272335c0ab80791b8237ac29f834a82bb0324630813919ae0fec0a18deb02ae01e429f8cbb1c5a48ac624413982ae03241be9299252a0e740f6813904bd050e07881431ab5055e0788d5b028637ac2f58e170c12032463085f116820ffc0788d5b260a10042f78157041903260bc824904e638b40bc8cd7245e37ac0788d5b00f232ec29f81811c2e08042fe8b4107fa03242fc8dc102ba048c8948a5d0a3508067168079197637ac29f81811c2e03c46ad8d8f0402090c915884710820ff4455885116824cb48bd85fb08021b4c0ae843e830303c46ad85f50302363c3528b4084e705e466b922f1bd603c46ad83770492071403c82c91c2e099c36986cd09761204323857e84cf14fc8bd8c5d114a05bc42083130aed09262f7820c838b29040e2420d8be22d0466b83fd1b1e17ac70b85ed0342370203ace1700ea363c2f880790bf6505c6e0420b97be0edc66b41818042082c5ef4179800a07120a1c80f003a48ba09ec72d101501d631085f110cd00be2fd802f0bf216e403a922f000a0df409e83a1186a1e5203ace171b1e14642fd8b4118c20ffc43382670c5e0af40a1873300ea08042dc85431c2e0834328817907060df42fc922f1b1e146412484870302162c684420d8bf62d044338e17057a08341be85f9245e335c1fe82679c2e363c28c85fb0c5e1a4c0a180751c5d092653f85f91b1e17ec5a082a304f613f4630420d8bf62d042dc854314fe1c943ee86570d0a17e43ca8455166e363c22d805b0f0614643cc8c61245e250a03ac00919ae08341db8d6b17bd00be433807914fe00bc452817523ae1d343a48d5b08021b4c7828e2d1cde38bc03a8482805f) (q (ReplayFast.packedGroup 6 0x4c3c0f2860905c2525c01e8329023e08cc2f881ea83ef02bc0e186d9180a4b24140840503c61b4c04b922f0bee4eac449883f261e17cc2f5906d00f20e3c29c83d705521762057c281008e07dc03c922f03861b6404b8893261e2214412802f0c9602bc0e186d9012e48bc44c837b10e102be0e186d9180a4b240f1802f0e2a478415886b50bde17b42f8829b06522bcc05741f783861b64602922f259207dc104829683ef070c36c8097245e17cc83685390bee17d49d58adb0535025e0758097011d078e0e186d903ee011c0f18097812e03aa0f1c1c30db23014964802f2896078a0fbc1c30db23014964922f0d62023c140836b080a10520f2c6070181078e4529024811f011c60292c9005e48bc32581e308124eac3ad888510a221ac0f282b1011e01e441a829b0bea17e414b81f127e61f32047cc0503c610240178047259217bc2f5808f01a241b40d6823303d7178441441e5980a48bc0178409110e1e9c44c93ab0c964b2401383e707c605bc1ba840710e2079403c85ed0bde17ac057829704662b4416041e5a6d214e414b85f320d9078e60292c9004e17dc14b80d120da17c403c81e307ce05bc6d541e3804e17c403c8c05259217dc068906d058e0a5c023802f0c96279c20381e517de0dd40b78316812f0bec16481c30db23014013840902563c141f385fd1346060c2b581a9012e0bfa0c4c7490c0e02aa066d46f1d361172047c2870bda0a740c481e305360ed414a8301019a1cec02383fd0e560a4c36a8745082a1ea4200833b086a10dc1a781ef011e18620f1c1e304620a1c2f6829d03120a6c39582c907fa0ed414a8c05052602f4010841509ce07b20f1c2870bda0a740c4829b02460ff439587e703bb0a6c1bb83fd039d075e44c9275039f0e6411f802e83871a7c0174189800a07720c2c027088903d6004800501e9056e010818081eb00841cd4015831203d42878015250e008439e87410e3a05842e185c5101214a41d086fd05160614134815a83531cfc0e8415b880e064a072c3690e0900ce2d093cc802b03d4039801500661c043f04033804206a43a0873d0e3203d40398019250609bc07285c3001213bc019801523a220242df815b02c6058420e81890e0a22dc9ae81c30d96073c5bd8be1143a2d6a0e7c021039e11fc7f583ad1ef63fdc8a090d922260b8c84241cf96a62dd413b8bbc83531d0407a8073002a058c0c8c929086d062660292870e824a0c0728ffb01ea20240c491d106061c04287863d02c24a5450b85c300f20b94010828b1bda06444eb81948323180c4eb8021078212445d6418981ea143c0399287002a006c3a085c502f606220c2c021030a0a2a0c4c021051643a40c2c1a9059e064a0b8c3a5036504161da82b881d70dac602836081370ed49d640639c9608f416d404d853608fc1184027804e17e40268027008e00bc325872900c6301404d80eb01a217ec20485ed074e4b22075c02702e230142fd81ea8137009c049cc050079013601385f9180a35cc02685fb00e3379c153404d804e30140b885f903121fdc0f98289008a0d6439086cf0bda15f2013c171180a024c01383dd05f9009e04980eb02e2018c200802726320af40178649046649fc6028071009a0a540748469023e198420488590be2485c187874c80e319241948297023e198420488590be2485ca178078809b4c6415e864904660fd409e811f082a485c09486d3285e120403c87210321009e6028233012603ac2008047015e009c15e80470be201e436d89790e9612f40e79217027a0a6a013cc0501d6024c1198047015e17c40b88c0501d6024c1198047015e041402681e3004e075c414404d980a03ac0498233008e02bc0b8807107d2013404d8afa820b0e141b940af805e1aec20481ad213901360238093005e192c2088063180a49fc2008375120e013424382270d65013603c804d05da0f2a013c079008e00bc0758063046605c420083e902de009c3a181f8804f024c20889f309ba30140138828812703ac0318171080230143df837d015e024c1f4823304aa09340b7802f03ee17c40c280790062041402387430d1e0af45f981f980f2013414c8265059907de0b880eb180a07ae06e83b281d705c40758021015d03ae2fe806301d505c6164817119a649544c8817182e2018c602832508324d5c38541dd804207b20b8c063180a0c9403885fd0bde01e4075800503ee106444d81eb01f2181c0b8839b206a0eb486e41718d4e00ba07cc02104f903ae2f78079180a17e4204922f113220bc123802f286e427205fc3b50301018e03180bf0bee05c42fa8807053e1c2a05fc0630bd601e401785f30bea301416882b10592011c385850f017e1c14369943d10da21ac41388a9285a409414a4063980a0d64414835906be3014031925480e330140ee8cb5180a104c07c807103ba30140fc821301d60bfc3fb82b107be0f6c9e18047005e192c9178c05081249644a641f981f207e4196870883f3243c0fc40f980e2077460280f904261064192891f067101c632086350c7e01c21dcc60712dd049e010948881a31074123922f0bf617e420e8409007a0ec406885a7024d0ec62f6804c8437011c01785fb0bf248bc01e864b0bda10244438847009a086c1d3c0d1275e01e2093c88710aa4a7c49c812684ff101c2804047808e) (ReplayFast.packedGroup 6 0x4c143958126830717dc05586070306001407c41838bee060c055420f801a0dac10e800d041d08761f6800d02b60daa107c005124507ee347818682b700140ad40d3910e211c06941838c0e091a006c01303064a6418585f701b20824328802f0e5202ac44388470bf600342a685f70306091a0f4c3890719067e3df82fa8307060c2fb801305be03620c8c407259106262348294827717dc0098249027617f428c82308277004c09d85fd046104ee00980ab0bf609cc124813b0c0e118c949413b8bf6004c574412980420682069c6470a99003600682bd0bee034a006c00d02b217dc0c8400d802609cc093800520da0fec93f80ab0bee003415b8607260a10040c4909c81a70034069813b29120564350802e81a7004c139872d01560fec15b9369004252240c1840701d100360098273015604a465385f726320adc017880f0562279c303800d07120fec1a48893065e485c3a6840101a64272006c013194e003492a906c8313004c15b80ab0c0e09cc15e819102b2062440786d3247e23c41fd915b20d9064615b80ab0c0e004c13986d70d2a5224002813b24fe16120c4c02f057a1e5c34794888307004c09482050f26064209dc0ab0bfa00148368539052e181c09d86d90536147400980d9030613e48cd876f057a213c25d8651242e1b243698188830700149f9413d8b5a41b209dc013005e001483680ab0a7217f414d9405000a0a5c836830b0b5a3332094c9010bee159404180d881b7382428140bd8a7e02f425e90a50a7e0a941bb8603043902f6a288294810b192c394889925ce12f425b8298810321c429f82c526c6064a009c5f7015600bc3948081017a004c16485770f060f9c042872106fa1004013848102760d4410c86d3041d004e2fe8081005e011c06d8c05004e456c04785fb002612f41444013a2b6023c1f382b10c961ca4009827903f603a206dc0470bfa02f40408219052612f4303802f0c961ca40cf871506ea24cc1f28847080222aca1740bd8bfa020401780bd008e1b5406d8291097a33841f088690bf621744178129056e44fc9fd8233023a0e5c3cc808e81b7011c017864b0e52181c9dc85fb053a14e406d82b11735036e30383e707d210041ba83ca817b00bc37a80810e520b242bb878301060f9c05e872106fa1004240813b011e247419691d526da113c44d8267041e40241fa8192810300bc040816f027a036c10c8183004209f41aa85fd052207a402382c90fee09c409d8509086507a632586d5097a50d414f4183827a036c10c802f0306023c00286a104f9060e9b680db827a05bc017872901b6023c0c180470c9617f4023860706ee067c9dc8e6f114a21042fd94010539067e14984bd043a14e42fd81588307181c0b7819f030607a465a82b283d3020409d40db827a05bc040837d03d2036c09d847a83d317f4303804703d222944209401054209da0f4c60723ae39bc00482a2827b05bc60285fd027a0a4414a840717de09da09ecc05004e00bc394813d054a0a9c023864b0542210c422884710d6221c41a82b10886023c2fd81e906950a9e3038027033f04ac78284bb0da6067c3b2413d980a009c1538047030a3c1404786d326da45bc09e42a7805e009c32582a1108a20fc435813d106a506404742a1897a1d949ff829f8bf60ada009c3e722b60ac4009808e85130ed414a42778bf60a720d5c5370ab5001e1a293ab000e06aa11ec467005d01ee530807b000a17cc2fb88fd03860b0a10dc2b1017a521a09ccf39033a40a207fc7fd01fd01ee2f985f700122984010805b80f60a3a027c64b023e1a7c129404d8be601342fc852a809b04e4026804f00b611ac2f98985055d01362f985f9047a04e42fd850f005e001422d915527da24d4a3680f1008e1ca40268c05043509b65c88192809b192c1a2811f110a0134412942c827300bc11e86a704da17e42f9802f04fa4d5c19c882903021ca422d82e70832011c09c823324aa08041f6845101e104e63258181080e404c08f8859066e0fb490b8201285e04e2136c02f0d4e08f422d8c05001206840c3821f07f609b4274946d04df155c023426d801200bc353850f08b630142fd826583da06840c388e3051d093615e802f0d1e06046028690847b38dc1044227832a1a346f442179ae614ca104c2bd0d1a00ba07dc1ed042e0de407d41a788ca00ba0d1c29b08c641b2098c1a7011e0d1444c882f034600bc1048007053607bc2f9846520da24ec2878645026205d20d3c1a3005e023c0d9820905364eac1a28177110a20943d4944b114a001c0d391d708ca2fb42e7817482871b6436981430dae0af40fc8172841317d40d1c08f068a0a5c10481a3112620fc060897f0bf241b20d1d3ab052e023c0d9834503460a6a104c20901820a5c04781b3275623044ee4209811e06cc9d5829703e223041a28885104a21440b7829b000e082428c924284130a5c078820903ca01e425d845e84130a5c0478345292e0f549a842078b92134203cc5e900f107e626380788317062c03c41f7899201e20f5c5e300f106360c6807883cb151c03c41e38e5a09b2025c005009502c62af80b081d703ac1c840af80420b5204bc0050541023e0e186d903c61b4c04b808f004e3c1204bc0af245e070c36c8c052592025c14081f7052e081c03c8405005e1d6c4499305114a)))) (q (q (ReplayFast.packedGroup 6 0x1abc48e835906a5014e78291db03a215ac04087f680370b2417e807f03e60d7c00d81ea809f00c4013847b070a3c143698013030a1024047812b23b6013c03f80e2809f047438e83750e4608cc08683d9073200f42f981f70fca0c247234031812602446b98013009e0b24041802f00e242fc3578053017606ec48380310f060c9c08582bd252a023c34483ea80e3024c0488013009e01c416480dd056a4d1444b8cb5070a01fc0f389a90799024e0488013009e01c416481f30fee225c65a831f127e079c89b810d02c90246009804f059204ac78283e307ce1b041c280930fee166c04880c328ae07aa048c1f30fee21ec10a80830121024e16483e307060e1409583e701060204049818b0036027c1b2401b814a006c48e409385920f8c1c28f0502560f9c05894570b3607e4357408185920f8c1c283e7012a04aa038c2c90106020439083850d9e024c1f380a900e20256061809528ae07dc48340a985921c84365838306fa020c0f987f7042a21ec2cd80a901230dc40ea80908153030c1ab83a904b9024639082c90d9e02c4048818a81270b2404087210d961b3c0418d7327be02c4078807103e61fdc43d833503aa024617c88e080e317e4038408185920cfc23d893f018a32d42fc86ae80fb064c1fc8178809f011c127807d007a00bc325872900260244002808f0812026c2b18893113221ac90b804f010203c2048c02f0c961ca40488885112621ac90b8093011e1a8405f40918026024203ec24f00fa00bc0098409000a0246350833680fb093c01780470c961ca400982d90792221444988990e8a21ac3ae921724ea1ea436a946f07c20ac4049808f01361a8403e804f02460e641208237014210041f3816f062206947e981c9084a035c16e833d01221bfa050c7290829024e1be80cc8117022c1fc818901d1022e0ae8469050d01f61da80e8809b0034026405ba0da0014093404d809a17d402d405d86ee0e241a2872d076a2264121831324ea1ef202dc02f000e00f402d828906ee0ed41c4834504860c4c074823f0115016e02e804d005e001c3968389007a01ec0ba805b04620a7414381dd06ee14e43f28757068e192c15e807d008d016e02d802111fa068202dc377005e08fc03d8389068a00f4045839902ba1fa43ea858905e5013602e804d00b600461b18010811711a41cc88610fd620cc0a440118022149a02dc03d000e524c02d8389068a1cb401080fa80b7001c01e805d009a0e241a280c100b6022c0f494930a7216b423c408b81820e241a2836301160bac293408b8e5a077a02dc389068a1cb40508607076e4c14337805a809b001c1c4803d009a021e1da8312809b001c02683a480d714e40699224809b001c1bb804c80bb070c003803d06660e241a2872d113249d413340598e5a0e241a2889924ea00f41bb83b50626073a027c71306ea0332026c72d07120d140eb4007800e01342908059000e0df45f98733033e013c392865503ea4a52027c54b03ca013c92a4059800e0df439986511fc21c940f281ff06fa060a026c007009a0c8400380050a1501360039255000e00bc01e804d04660014353835c809f0df4934822500d6515a026c009000f001c026803d068a0164027807d19f6017203eca6505cd013e3698797009e0af202cc345007a49fc449921700b210043a54059809a001c1a280591ad600f402ed06d005e087c233826e80b3001c01e927f068a013420a840100b21ccc98c8a6528da41141154059857a001c0268d6b009f07ec0174007800e013401e906d27560d140d9927f110e2154027829700b216b413c862a80b349fc442875d1126485c0f786d90c4e181c02e814300b2250c14d405d97b61d2a02cc1430345013e01e8345009a05d403d927f113220bc83693fb0bea068a003c04d007a49fc027807b0bea001a027c345052e00f493f888710aa1b6403e803d0279013601e927f259204c4300906d068a458457e403d8b7216dc017869f00220164002803d08ca17e4149873b0d7500f62db804f008e17e402c80050a8600f42db82090e660174017869f0bf602a404386d90526094c12f90f105ea022c0268f7309623dd2043c5b704121b94a36814b123a03c2027c059000a00f42db802f0d3e0044027825f03660ed439d8242809f16dc017803d00b20014107804f0bf60164008873b0b6e00bc325803d00b200141078729023e08fc0c84059807a16dc01786a703420b7c02385f903da119402c821f01fe17cc100800d04c901662db802f0d4e17e40f6846510fe00f40d082570e5200242fd8181051e1d6c2038943114a1d34287805906f100f62db803d10fe17e4049403d818e17e42db8005011e17ec017869f0e5200f404983550be60c6414990f106ee11941fe817712761fb4043839904660c0a063c5b7000a023c0178729072617cc0638c0506aa03c421a83150c0e2c1213cc2970a3e1b6213bc1b312864eaa138cb4306722614379870484cb0de4132422580560e0c1128223127e515a0c8d2c9032210840984267841e00bc12992d90db1083e1b0800d0689060e49f945707d1036e5b583b5171901d610e85fb0bee02ac0c1820f00ea49fc84e80db048d01d603a821d815617dc2fd820f0306099c1388005080a0872138c0e9054a1cac22842678306083c00685fb04161cac0149304843b) (q (ReplayFast.packedGroup 6 0x1c47e802c809b00b40098007280a013402188fd0b5a00bc2338031000e004c60293f315d2296411f856d009d01360098007180a0134a028031041e00bc93f906d04e6057410588990e8a49d43ec88030212013e0238a650411010e0098007005e119c60294050062083c20e8875071602b459d8043047e08d429d853d05e2059c3f880ae805b00b40038013180a00c40c381a107f65224017821f047a02b2016c031000e004c602818f00f6061c0d083fb00a5004e009826300371b6407583fd07f604ec878401380360034016821902b21cac443883300260b14538811d252a0b0a009c01b009a056439587450fda003417480130466098c36c82c325b1006e00d820d02b2013c878802d04321cac449883f09ae0302027c5fd003500c60048006805b17d400dc245000e00140ac86d9003600b4520821906aa0b64395874510060ba41bb806b0062083409d80130466013a018d47105620bf417f843b01560482016c1590e560a4c44388330e8a1fb400382630db2118c016820d005e094c056831b00f60202016c00d009a43c404482c480370a4c0ac8047005e06b400d825f04a608ec04b401b800e0024149804702b200bc0d6872b110a217c08c88871066001c36c8063148202043aa4007805a093c02a8075000e0c1c07483890626006c121834d00b2064a00dc00700aa01d49d683070e5a00c43a2880300360ae410d947080ab0ed4003c05b00ea001c9d580050dcd001e003815b2591001e03a802d00aa022c02e8007004200141fc834d0389017639583f900aa1d14401800500ba00c2045c055000a0fe4395803101161d14401805d80420804a438c51242a1b4c02e408b823a4a5402ac72b00ea04c43008a7715f900c6023807500aa022c36a80910812024c0148075005a10241898031009a0d340c940918116001435681808117015404580470e561b5403a809081270284017408b81160152048c10f1329022e023802d00ea1b5439580310146265202ec777057900b6016927f00ba022c047830b0eb6229403a927f026218048eb408b876a0176017802d2592017415c836b011649fc3ad8893114a4c3c014882926020ac4048811f061a09ba048c02f046608fc526824280bb00b4964801b005e003402e4053843e014a045c23d00ab4274016c00500420604a4484070e5600b40d083f7011607b402a8803082a1b4c10e86e701220804026836e81230fdc395902d28e2011c15886cd0976040c017408b8bfa00140108181005a06841fb94890e561b9c3ad8851114a022c100804d0bea1fec099844104f900b6002802129121cac0c084070036080401783ed005a17f4373808b9e660302016c00504f605ec016816d0e5607b402a846910061054a3886d3056214c413782331cb20262044c1230355021e2d684da810b2cf49964083a5223cd2003c031000d020610c85ad02b101fe1488319117901f60d3862880ef041414040538e5a4baa027d0f102b20b0c1fe837725ca0152009c01b0026103c21b81fd0035004e00d801312b24aa400d40138036301492a81c3043200bc04780130036301487883fd0e5a2264417804f058a00f40ac82c308ce16b42ae404f8026023c00d8c0521e2078c45283fd0e5a1824996840100ee0d542d38a5e804f0a0c0bc851f05dd006e018801b00a605d4038807d000a03e4013915b02de0df40ba802f008e004c040804f00fe04741d082330182020c1fc809c810703a40c980b5052901fe017864b0e5201fc16b81930362182429b8a7113b220ac93c8757075e15e2027c081004e456c0c6816f08860ac41be802f008e476c394801303ca013c08e82d7010a00141be89cd0499013e1d08255139a0af436d804f14210206013915b031a011c017808103ca004c002828f004e0df40178083010b09541ce4083a3b6273434782bc8103004c0ae93ad02f202043cc811d1fe5020611980b501820a1a03ec02f0036011c32587290026023c204889900fa14d42c0407d803600c4029817500e2091c009808f0136004c01787290812221c42a87450f52023c03e8083287207c430080812139020e3948409113220bc1e180e8810302240d2816f00f101f62d6909c80e303c4029c05302de006c023803100e2020403e802708860ac4002802f022e1a9c0f6407d810200c4013807108860ac41be800500a605bc017801b008e192c0098337010a0fe4203868f01060a1c3a182bd0be612f403e8bf3011606d410391be810b0a5441a886d108e1a1c9ff807d007a03a2040c07100a605bc00985f50102020c152808501d214e470180f504590216152803d00fa483c07a83ce81070fe420382830e862fbc03e803d02b9020601885f5005e1ca4029816f0036011c013807108860ac432587910102001404186a704f9020e3038c64810314fc29c85cb04da00f4074870f056d01fe0ae80e905ae0ada038c02f0036011c009808f081201c432587291132160429c909c80e3023c017801b008e192c394803d0be617e405e80d10325014e00d80470062009c017801322b60f9c04784090562014c01e85f90109014e0188013005e009c8ad808f08121ca444c882f010e128484e404f881200143478336803700c401391db00260614164812b08f60f9c391871d070a013c00d8053018607640f0818b00e206ec2c7816480e3) (ReplayFast.packedGroup 6 0x1464003800114c20a5c012928300121d042cf860909fe18ac0418ca480530084003800116d64a0c3468b6c804b008c0008009029a2202011c5fd000e4a0c01180010012328c0038023003a00046588ad719a211fc01480070a6e1d042cf86090cd620e441d882d1082214c2ac81990181008e00380230af6001c0008a61052e009423380c1003a00040108b65000e180c3a0859f212620ac93c8539167a021a012c00700460004012802994c20a5a012c0070012000400e8c9d0e521d042cf851104b6053a011c00700021a3434f928319b5006e24a8efa802712d4253849b1dd9003e00784b5094e3bd2007cf0d095e47b2004ce37000d001628f82608003001c9438043000e002c07780011db6051c0108029004e006c007800903b61234011815500264d5c2fe84f50009004e00d80290016123403040058052009c002895d005e2a8c6148aa0801f002c693801b0052018400380ef09e211b2005d283000d00260128001800e0024002800b006e0504000815f07464a0c8b34001800a0084005801b208a110c0098029004e05947518137008a40c40678305005a0c74195848f21ea439487b81cd2112037c286800f000243b401d878d21d500de0038005001641142218013001200a4013859f006e011406280cf005a0c7401e821320e643d4872903102d600542b7826b05fa0cc201ec1370172396201bc007000a00840778027176e168c15b4013800e07bc0028021004e03bc00480290036059408e8137006e2edc15b819b0699002e0058013001607bc01e400b800e00fc0028029004203bc0058047252a40c40258ba516ea013482e83b901822e64191851920b501360148fcb000a167c2aa81690aa64152025c0290a2a00fa023c03f001600a481880210012009c0af804b0406417c00380ef000a18242d68ba4807f001c00580292062001401080ef0012009c5db82b7007e057c2d1804a807f009c0149295073e3f2c1d183810406001482f803f0156030455389c3024204e2005c00b03de004c01ec59f003605aa009c00703de009c002802101de002401480130036059408e8137006e2edc15b819b0c2100de002803713b22b840c9403781d207c4550400b800e011c01b802101de00a40138a81075a002c0b18ec102be004c1d1839f0c721c8c1c08949007a00fc03c8c570686453424b863a808f00a40058007000a009c01080ef040625242b78ba50b5a2eda01bc005026e396401b859f180d00de0148021026e011c080819707122a041d6800b02c63b040de803722063de2023c3ad1fe90116002817c808700240098412807f00143078607176d00f608389c302c900be004801308260014059895d00422a9a014c013001200142d2401b9032001a009c009000a0df494c8013073a4a5400d8809025a030c06a401b8036001c94a874102aa00a200dc0070026006c017873d09d600fc530837d073a4a5402b801325321efc00480051296223c11180bb00d2110c062832d01ca085a017c4f10025007694380068027001c9438007003a4a54009802902c21d02009d29502aa004a014c009024a00a4017849b00633b1c1d68e8c805f006c00481251d860eb474440298036002409284a3096a458c1d6906e804f2984003401d800e2984003837d001214ac19c9283008a07fc138401b800e4a1c003837d1d5e1cbc2464013a52a054c0a88edb042100363a080078026001c013800d003603c2006c00d081200bc39481908037001c01e800d004e0944307853f003600740388171081200bc04d8377047e1ca4442889900be48fc6328157244a1f5493a84bb0da6011c32383990da20674155401b800e00f4006802704a210241e4802900aa006c40b809a804f001c0068021000a4a2c10082cb01e2001c01e81c5102e0a3a00ec00d00ed006e29f82812756183c125400d800e17cc00e8007007a0154006801b292e0aec39684a880370034003803d00aa0c24018801d00361cb41f7848480370a5c13c85a712090036003803d00aa00340188209041a088415f851f0b4e0bbc9db86d3045e12ec0b940138bf6001a006c04d003a004c047800d000e00f40188209008615cc369804f00360ff4013404f8086004c10485730da60074047872d000e00f4027404380a60074018804280a7011c00e8013011e1cb40188007007a224c41f8053058a0154343829280ab03c400340538e5a001c01e86d5009f0ec491f4013809a0074917802f00620034009831900aa00c400e922f001a0d14003803d00a6013c16240538eb62294996860901ed004e00e800d068a1d6c4528007007a046c0e98249002618bc71f932c809f00749178031068a0164029804e80b30074917802f0492015603f828280a700749178345000e00f402a805304d205e202ac007007a09a40e94053803a48bc03e404d8bf2001a018c0070bf20074602820f006208245328363280a0074602820f245e00bc02685bb009e1194137823f04ed013e003803d053209a4148404d803a30141078129000e301401e801d03661cb40098c468087070c00d40318042001c01e8187038a09f41bc872d04d1007600e80068027004c124402d819e1872009c60903a5001e017869f0042001c009802d11fa001c00980310086301402682cd041e49fc9ed8493056d010e026802d009e4f6c021404f8026))) (q (ReplayFast.packedGroup 6 0x140098507002100561da803a8007000c01380010bfa005402085190071000e006801d001a167c0008021002e000c015800718aa006201cc021007200841da8b60802f005c01d40038042000a009c0130075008e011851f007d010e14b851f19b500d601e83b51961006600c803c805700d401583f9153500d61fa83fd006900de01d846708c600da001c00301b50106001828a800f16fc003403f8006353201ec003032500ee00180e88073000c5c140378006349201ac003153d00ce0018af88063000c6ac402f8006352a016c003190900ae0018b5e8053000c641402580063552011c0031ab9007e0018c18803b170c003401b993a400c280401980420b3a00ac007002a0ed40009283003a1d04530859f052e101c280813f1961005e0108598802b000c0039283003a064c3a080070006167c2e185c501d214dc00a8d4b003218243c740158a6e119c79a882b0d1a000c00c8d4c80270ed40974011876a32a2007c3b50191001663d8003800e002401380110e5a1d042cf800503de000c15b801f07fa3fbc004801b0006002c0164003800e006c943800b001e089c003800f000a07bc00d800300221d042cf8537002618243168851105a3cd49b98467167d004e0038027001600443a0859f002a385470d8559068e20aa007c0130d3e003a009c007250e002c011400f800e00140f7800f004e002c3a0859f0026384401484e71469004e00387410b3e141c0094005800e006c9438013000a0094233802b000e000c00887410b3e2cfc6f4801726e500ae0038005004a119c009800f01fa4a1c00580230053000c0088d330a3e1cb40194025800e004c00780fd250e00a40058025004500a600380090036001400992871b42129c0154005803600240058005005200b66e2868d1b7d00ae00386090e82167c99d8a8c8053001c943800b0046004c002800f01fa0096003851f00120004001825b00221cb43a0859f2799007e003801b250e002400580030e82167c58a8b110a0e2c22002c0070026003c07e801b250e002c00187410b3e001400f8b45097e2c8200fc00b003e008e3498194803f001c005800300221d042cf8f350d2620cc1428ac0800b001c00280110e82167c1bb867a800b001c009800f01fa006c943800b000600443a0859f0002001497b8395105649e42018b210d122c6a002c01f000e1d042cf8011145620c440a882b242e051c0118233000a01b425c801300364a1c005802500510016007800b0006059400281108053065411383ab26550096003882d10a21d042cf85750c55008e003801300364a1c005851f044e22c421b401f800e00443a0859f145620ac93c88330026003c07e801b250e002c00f8195044e1a241428c3e803f001c3a0859f0a6e4e7a009c0070022000c0138a5907fa002415b8015250e1d042cf80128037001c2bd800e802f14dc00c882a80270d3443a84671bb5003e0038021250e004c005800e80270084004800b00262eb43468baa8027005c01080030026001c4158537002e1d042cf8019a4f2485c3048084802f001c010800914c2002c00887410b3e2f4400a82b70a6e15644158347179d004e00380110e82167c009401580f6000c0088009056e048c52c40139e6a4dcc2338aa8801f04fc5dc40058002002400c802b0289000e10280030bfa009c2958007001e10ec2fe81c7004e48ec0018021250e004c08a80052796001c3a0800102aa096443d8021032e0b64018808d1efe0eb479f4013800e10ec007923b0bfa071c00b9287000200840cb80090e8210749418355035e2f4c0aa848d1f9a0ab4009801500363bc200ac4a31f5a00d4016400f800e003c00a843b086e4a1c00f82f7036e06fc0b281e702260fa405b401f800e1d0421b8015001e007c0aa80030bfa17dc21d8355032e0084004846d0a561074011401f838205940658716801f001c21d801506b60d5421b874102c201cc00787c307be1c5a00ac0070bfa10dc21d831f0e82005402480f302c2070400f8af4802b001c0018437087617f400a8a61250e00949ce831f06da00242368197083a4ac403390970042008e08a828d000a008a012c017000617f4013852b086e10ec00a800908da001c0d79287004e4a0c13a81970e8210745e98155004a129c2578028805b49b416981cb210100a67868e711d6e3a3475581cb008206e41718ed70682206a012c011083a008c0128e6b1d663bd475280410396189c0dc837f047e13da012c025007200d47b7402581c2127403787670f62009424690f8804b0b4c83b906a80473bc487e906700ca44ca00bc007002e10dc943813502fd005607680a7002e0144003928702fd000e2fe8003000e1d042cf8009250e29847269405080202ac0108ba5051a136c5db400fa3a23afa001c007180a1cf438e80031c9a081421d831f06ce4bd4003856914c23934102843b063e301439e871906ce008c20d93570af64a0c282800104b200541148009252e0a34236800f127a02ac30182388047036420781a910450056003820508760d9c726857b180a1cf438e80030e8247440b08015003e02dc2628ca68023001c00e800100524a0c0088023032a1a4c65b4023800e0004011802900224a0c0128c990d263252012c0070002298414b8025250600243a0859f005a32a425f8cda805b001c5308001052e) (q (ReplayFast.packedGroup 3 0x167c008803d0026005401f802f0c92119c1bb844a802b00542338037163e20b49b985fd00650056304877127ce49ec28783fb08fe490400f4013801a167c0008297005a00a4304847f099900460018005001600340038027000200442338013052e04fc006859f000218243b893e724f6143c1fb847f24822fea009c3f5001a00140088467000e002c2cf93e7027d0046002800b001a001c013859f00020ed414b8cd1196211fc304800fa60e4ccc3354005801a001c0138009000609d415b803b000a003c01d8001080e005464e801b260e143c452924101cd0016004802700760adc005800d000e000400182750b3e) (ReplayFast.packedGroup 2 0x3400580070006000409f80348007009c0018005001600040048387001200342cf8609002211fc0074011801a167c0088e270a3e09fa008c00d0b3e00042338771076a010a004c00d0b3e00240088023004a119c3b840118c12141c23f84cd0061002601f868d005d000e002800b001a001c01380090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39630 : (runProg 6 (evenMask 217) (s39630,get4 s39630 0) p39630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h94 h100 h103 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7115,(R u1 Z4 1)⟩,⟨Z794,Z4540,Z7831,Z794⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨Z2401,(R Z5823 u114 114),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,Z7284,(R u71 (R u65 Z231 65) 71)⟩,⟨Z976,Z4695,Z976,Z976⟩,⟨Z1777,Z5345,Z1777,Z1777⟩,⟨(R Z2662 u116 116),Z6749,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4136,Z7465,(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4989,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5552,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,Z6868,Z2914,Z2914⟩⟩,⟨⟨Z625,Z4302,Z7639,Z625⟩,⟨(R u121 Z1271 121),Z5113,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z5730,Z2222,Z2222⟩,⟨Z3413,Z6968,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,Z7171,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4583,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1609,Z5260,Z1609,Z1609⟩,⟨Z2454,Z5848,Z2454,Z2454⟩⟩,⟨⟨Z293,Z3880,Z7329,Z293⟩,⟨Z999,Z4911,Z999,Z999⟩,⟨(R u36 Z1827 36),Z5375,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2679 52),Z6781,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z458,Z4176,Z7516,Z458⟩,⟨(R u71 Z1165 71),Z5026,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2048 36),Z5599,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4392,Z7684,Z663⟩,⟨(R (R Z1339 u94 94) u122 122),Z5145,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,Z5758,Z2243,Z2243⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7221,(R u1 Z42 1)⟩,⟨Z884,Z4624,Z884,Z884⟩,⟨(R u1 Z1672 1),Z5281,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2495 110),Z6133,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u71 Z319 71),Z4068,Z7377,(R u71 Z319 71)⟩,⟨Z1049,Z4932,Z1049,Z1049⟩,⟨Z1897,Z5393,Z1897,Z1897⟩,⟨Z2757,Z6809,Z2757,Z2757⟩⟩,⟨⟨Z485,Z4227,Z7571,Z485⟩,⟨Z1205,(R Z5045 u114 114),Z1205,Z1205⟩,⟨(R u57 Z2100 57),Z5623,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6914,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4432,Z7771,(R Z699 u94 94)⟩,⟨(R u28 Z1405 28),Z5163,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2281 76),(R Z5777 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,Z7037,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,Z7264,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u114 114),Z4655,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1720,(R Z5301 u114 114),Z1720,Z1720⟩,⟨(R Z2585 u54 54),Z6715,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4100 u114 114),Z7425,(R u7 Z341 7)⟩,⟨Z1081,Z4966,Z1081,Z1081⟩,⟨(R Z1946 u46 46),Z5413,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 Z2843 63),Z6848,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z587 76),Z4272,Z7612,(R u76 Z587 76)⟩,⟨Z1225,Z5077,Z1225,Z1225⟩,⟨(R u110 Z2173 110),Z5648,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),Z4456,Z7795,(R u71 Z742 71)⟩,⟨Z1490,Z5183,Z1490,Z1490⟩,⟨(R u110 Z2326 110),Z5799,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3548,Z7069,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7141,(R u1 Z14 1)⟩,⟨Z798,Z4555,Z7845,Z798⟩,⟨(R u27 Z1565 27),Z5231,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u63 Z2407 63),Z5829,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z265,Z3841,Z7298,Z265⟩,⟨(R u52 Z980 52),Z4703,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5349,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2667 52),Z6757,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4151,Z7476,(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5562,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6873,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z637,Z4306,Z7655,Z637⟩,⟨Z1288,Z5119,Z1288,Z1288⟩,⟨Z2230,(R Z5738 u114 114),Z2230,Z2230⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7179,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1618 28),Z5264,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2472,(R Z5855 u114 114),Z2472,Z2472⟩⟩,⟨⟨Z297,Z3884,Z7339,Z297⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4915 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u36 Z1831 36),Z5379,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6787,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R Z464 u12 12),Z4182,Z7533,(R Z464 u12 12)⟩,⟨(R u71 Z1172 71),Z5031,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,Z5606,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6896,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z677 u46 46),Z4403,Z7701,(R Z677 u46 46)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5150,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2248,Z5763,Z2248,Z2248⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7229,(R u65 Z62 65)⟩,⟨Z891,Z4631,Z891,Z891⟩,⟨(R u65 Z1692 65),(R Z5286 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z6325,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4079,Z7385,(R u71 Z325 71)⟩,⟨Z1058,Z4938,Z1058,Z1058⟩,⟨Z1914,Z5398,Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z6814,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4236,Z7584,(R Z515 u12 12)⟩,⟨Z1209,Z5051,Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z5630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6920,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4439,Z7776,(R u7 Z713 7)⟩,⟨Z1447,Z5168,Z1447,Z1447⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨Z3517,Z7042,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,Z7268,(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z4664,Z950,Z950⟩,⟨Z1729,Z5308,Z1729,Z1729⟩,⟨(R u52 Z2623 52),Z6722,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4107,Z7440,(R u71 Z361 71)⟩,⟨Z1090,Z4975,Z1090,Z1090⟩,⟨Z1951,(R Z5515 u114 114),Z1951,Z1951⟩,⟨Z2858,Z6852,Z2858,Z2858⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4279,Z7618,(R (R u76 Z596 76) u92 92)⟩,⟨Z1229,Z5081,Z1229,Z1229⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨Z3357,Z6941,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z749 71),Z4463,Z7804,(R u71 Z749 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5188,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5804 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3568,Z7075,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7149,(R u1 Z18 1)⟩,⟨Z804,Z4562,Z804,Z804⟩,⟨(R Z1600 u91 91),Z5238,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2423,(R Z5838 u114 114),Z2423,Z2423⟩⟩,⟨⟨Z270,Z3868,Z7303,Z270⟩,⟨(R u28 Z984 28),Z4716,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1819 36),Z5366,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2671 52),Z6761,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4162,Z7493,(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z5570,Z2032,Z2032⟩,⟨(R u57 Z2945 57),Z6880,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,Z4372,Z7661,Z647⟩,⟨(R u28 Z1299 28),Z5123,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨Z3430,Z6983,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7193,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4598 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,(R Z5271 u114 114),Z1640,Z1640⟩,⟨(R Z2479 u64 64),Z5864,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3955,Z7347,(R u7 Z305 7)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5384 u114 114),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2719,Z6797,Z2719,Z2719⟩⟩,⟨⟨Z472,Z4192,Z7540,Z472⟩,⟨Z1193,(R Z5036 u114 114),Z1193,Z1193⟩,⟨(R Z2080 u103 103),Z5612,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z3047 121),Z6901,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u110 Z682 110),Z4411,Z7718,(R u110 Z682 110)⟩,⟨(R u27 Z1358 27),Z5154,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u36 Z2256 36),(R Z5768 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3472,Z7021,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7239,(R u65 Z66 65)⟩,⟨Z902,Z4640,Z902,Z902⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6469,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4087,Z7396,(R (R u71 Z333 71) u103 103)⟩,⟨Z1072,Z4943,Z1072,Z1072⟩,⟨Z1922,(R Z5403 u114 114),Z1922,Z1922⟩,⟨(R Z2771 u125 125),Z6821,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z573 76),Z4246,Z7599,(R u76 Z573 76)⟩,⟨Z1215,Z5060,Z1215,Z1215⟩,⟨Z2136,Z5635,Z2136,Z2136⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),Z4444,Z7782,(R u7 Z720 7)⟩,⟨Z1464,Z5173,Z1464,Z1464⟩,⟨Z2313,(R Z5790 u114 114),Z2313,Z2313⟩,⟨Z3524,Z7055,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3818,Z7274,(R u76 Z184 76)⟩,⟨(R Z968 u91 91),(R Z4675 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5333,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2652,Z6726,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),Z4114,Z7456,(R u71 Z365 71)⟩,⟨(R Z1101 u54 54),Z4981,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u110 Z1961 110),(R Z5536 u114 114),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6858,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z602,(R Z4290 u114 114),Z7623,Z602⟩,⟨Z1233,Z5086,Z1233,Z1233⟩,⟨Z2198,Z5717,Z2198,Z2198⟩,⟨Z3376,Z6953,Z3376,Z3376⟩⟩,⟨⟨Z774,Z4519,Z7816,Z774⟩,⟨(R u62 Z1509 62),Z5198,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5811,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3582,Z7089,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7160,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5242,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2449 u103 103),Z5843,(R Z2449 u103 103),(R Z2449 u103 103)⟩⟩,⟨⟨Z289,Z3876,Z7324,Z289⟩,⟨(R u52 (R u28 Z988 28) 52),Z4904,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u36 Z1823 36),Z5370,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2675 52),Z6772,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4167 u114 114),Z7503,(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z5021,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z5575 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,Z4384,Z7673,Z653⟩,⟨Z1313,Z5139,Z1313,Z1313⟩,⟨Z2239,Z5754,Z2239,Z2239⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7206,(R u1 Z38 1)⟩,⟨Z875,Z4611,Z875,Z875⟩,⟨(R (R Z1656 u94 94) u128 128),Z5275,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2487,Z6029,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z315 7),Z4058,Z7364,(R u7 Z315 7)⟩,⟨Z1044,Z4927,Z1044,Z1044⟩,⟨(R u36 Z1840 36),Z5388,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6802,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),Z4212,Z7552,(R u76 Z480 76)⟩,⟨Z1200,Z5040,Z1200,Z1200⟩,⟨(R u57 Z2089 57),(R Z5619 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6908,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z689,Z4416,Z7723,Z689⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5159 u114 114),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u76 Z2272 76),Z5772,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3491,Z7026,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z7259,(R u65 Z70 65)⟩,⟨(R Z912 u114 114),(R Z4650 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6661,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4092,Z7416,(R u7 Z337 7)⟩,⟨Z1076,Z4947,Z1076,Z1076⟩,⟨Z1928,Z5408,Z1928,Z1928⟩,⟨Z2831,Z6830,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z579 76),Z4262,Z7605,(R u76 Z579 76)⟩,⟨Z1221,(R Z5067 u114 114),Z1221,Z1221⟩,⟨(R Z2159 u46 46),(R Z5640 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),Z4451,Z7787,(R u71 Z733 71)⟩,⟨(R Z1472 u61 61),(R Z5178 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5794,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z7061,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,Z7279,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R Z4684 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨Z2658,Z6733,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z369 71),Z4126,Z7461,(R u71 Z369 71)⟩,⟨Z1114,(R Z4985 u114 114),Z1114,Z1114⟩,⟨(R Z1973 u118 118),(R Z5545 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 Z2885 52),Z6863,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z620,Z4295,Z7629,Z620⟩,⟨(R u57 Z1242 57),(R Z5109 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u59 59),Z5723,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3385,Z6962,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z785 76),Z4527,Z7823,(R u76 Z785 76)⟩,⟨(R u62 Z1516 62),(R Z5202 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5818,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7122,(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z4547,Z7833,(R u76 Z795 76)⟩,⟨(R u27 Z1554 27),Z5222,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2402,(R Z5824 u114 114),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,Z7287,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z977 52),Z4696,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1782,(R Z5346 u114 114),Z1782,Z1782⟩,⟨(R Z2663 u116 116),Z6751,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4139,Z7468,(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5006 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5553 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6869,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z628,Z4303,Z7652,Z628⟩,⟨(R u121 Z1279 121),Z5116,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z5732 u114 114),Z2223,Z2223⟩,⟨Z3415,Z6970,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,Z7173,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4584,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1611 28),Z5261,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2459,Z5850,Z2459,Z2459⟩⟩,⟨⟨Z294,Z3881,Z7334,Z294⟩,⟨Z1002,Z4912,Z1002,Z1002⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5376 u114 114),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6784,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨Z459,Z4177,Z7518,Z459⟩,⟨(R u71 Z1167 71),Z5027,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z5600,Z2054,Z2054⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z669,Z4396,Z7697,Z669⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5146,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2244 36),Z5759,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3454,Z7010,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7223,(R u1 Z43 1)⟩,⟨Z885,(R Z4625 u114 114),Z885,Z885⟩,⟨(R u1 Z1675 1),Z5282,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,Z6245,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z320 71),Z4070,Z7379,(R u71 Z320 71)⟩,⟨Z1051,Z4933,Z1051,Z1051⟩,⟨Z1902,Z5394,Z1902,Z1902⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨Z486,Z4228,Z7572,Z486⟩,⟨Z1206,Z5047,Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z5625,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3190 62),Z6916,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z705,Z4434,Z7772,Z705⟩,⟨(R u28 Z1407 28),Z5165,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2284 76),Z5779,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3503,Z7038,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,Z7265,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z932 27),Z4659,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u36 Z1723 36),Z5303,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2613,Z6716,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z4102,Z7428,(R u7 Z342 7)⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z5415,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2848,Z6849,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z590 76),Z4275,Z7613,(R u76 Z590 76)⟩,⟨Z1226,Z5078,Z1226,Z1226⟩,⟨Z2177,Z5650,Z2177,Z2177⟩,⟨Z3352,Z6938,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),Z4459,Z7798,(R u71 Z745 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5184,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z5800,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3627,Z7142,(R u1 Z15 1)⟩,⟨Z800,Z4556,Z7847,Z800⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5233,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u63 Z2409 63),Z5832,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z267,Z3854,Z7299,Z267⟩,⟨(R u28 Z981 28),Z4704,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5350,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2668 52),Z6758,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4156,Z7478,(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5564,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6874,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z641,Z4307,Z7656,Z641⟩,⟨(R u28 Z1289 28),Z5120,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2232,(R Z5739 u114 114),Z2232,Z2232⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7182,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4594,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1620,Z5266,Z1620,Z1620⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5857 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z298,Z3885,Z7340,Z298⟩,⟨(R (R Z1020 u92 92) u116 116),Z4917,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5380,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 Z2684 52),Z6788,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u76 Z467 76),Z4183,Z7534,(R u76 Z467 76)⟩,⟨(R u71 Z1174 71),Z5032,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5608,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6897,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z678 u46 46),Z4404,Z7706,(R Z678 u46 46)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5151 u114 114),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u36 Z2250 36),Z5764,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7232,(R u65 Z63 65)⟩,⟨Z892,Z4635,Z892,Z892⟩,⟨(R u65 Z1694 65),Z5287,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z6377,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4080,Z7387,(R u71 Z327 71)⟩,⟨Z1064,Z4939,Z1064,Z1064⟩,⟨(R Z1919 u103 103),Z5399,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6815,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),Z4240,Z7585,(R u76 Z523 76)⟩,⟨Z1210,Z5052,Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R Z5632 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6921,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4440,Z7777,(R u7 Z714 7)⟩,⟨Z1453,Z5169,Z1453,Z1453⟩,⟨Z2306,Z5784,Z2306,Z2306⟩,⟨Z3519,Z7044,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7269,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u91 91),Z4666,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1756,Z5310,Z1756,Z1756⟩,⟨Z2629,Z6723,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z362 71),Z4108,Z7453,(R u71 Z362 71)⟩,⟨Z1093,Z4976,Z1093,Z1093⟩,⟨(R u110 Z1952 110),Z5516,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2864,Z6855,Z2864,Z2864⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4283,Z7619,(R (R u76 Z597 76) u92 92)⟩,⟨Z1230,(R Z5082 u114 114),Z1230,Z1230⟩,⟨Z2193,Z5713,Z2193,Z2193⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),Z4464,Z7808,(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),Z5190,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5805 u114 114),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3569,Z7076,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7152,(R u65 Z19 65)⟩,⟨Z808,(R Z4567 u114 114),Z808,Z808⟩,⟨(R (R Z1601 u91 91) u127 127),Z5239,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2428,(R Z5839 u114 114),Z2428,Z2428⟩⟩,⟨⟨Z272,Z3873,Z7314,Z272⟩,⟨(R u52 (R u28 Z985 28) 52),Z4722,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u36 Z1820 36),(R Z5367 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6764,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4163,Z7494,(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5017,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2033,(R Z5572 u114 114),Z2033,Z2033⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,Z4379,Z7662,Z650⟩,⟨(R u28 Z1300 28),Z5124,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z7196,Z35⟩,⟨Z864,Z4602,Z864,Z864⟩,⟨(R (R Z1653 u92 92) u94 94),Z5272,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5866,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4051,Z7350,(R u7 Z306 7)⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨(R u36 Z1836 36),Z5385,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2731,Z6798,Z2731,Z2731⟩⟩,⟨⟨Z476,Z4200,Z7541,Z476⟩,⟨Z1195,Z5037,Z1195,Z1195⟩,⟨(R (R Z2081 u100 100) u103 103),Z5613,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3058 121),Z6902,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,Z4412,Z7719,Z683⟩,⟨(R (R u27 Z1367 27) u59 59),Z5155,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u36 Z2259 36),Z5769,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3473,Z7022,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7242,(R u65 Z67 65)⟩,⟨Z904,Z4642,Z904,Z904⟩,⟨(R u65 Z1701 65),(R Z5292 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6577,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,Z4088,Z7403,Z334⟩,⟨Z1073,Z4944,Z1073,Z1073⟩,⟨(R Z1923 u103 103),(R Z5404 u114 114),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2825,Z6822,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z574 76),Z4247,Z7601,(R u76 Z574 76)⟩,⟨Z1217,Z5064,Z1217,Z1217⟩,⟨Z2145,Z5636,Z2145,Z2145⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z4447 u114 114),Z7783,(R u7 Z722 7)⟩,⟨(R Z1469 u61 61),Z5174,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5791,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3527,Z7056,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3823,Z7275,(R Z190 u100 100)⟩,⟨(R Z969 u91 91),(R Z4676 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5334 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2655,Z6730,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),Z4115,Z7457,(R u71 Z366 71)⟩,⟨(R Z1102 u54 54),Z4982,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R (R Z2877 u103 103) u127 127),Z6859,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z605,(R Z4291 u114 114),Z7624,Z605⟩,⟨Z1234,Z5102,Z1234,Z1234⟩,⟨Z2204,Z5718,Z2204,Z2204⟩,⟨Z3378,Z6954,Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),Z4520,Z7818,(R Z779 u12 12)⟩,⟨(R u62 Z1510 62),Z5199,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5812,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3583,Z7092,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7162,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5243,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2451 u103 103) u127 127),Z5844,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩⟩,⟨⟨Z290,Z3877,Z7325,Z290⟩,⟨(R u52 Z989 52),Z4905,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5371,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6773,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨Z436,(R Z4168 u114 114),Z7506,Z436⟩,⟨(R u71 Z1158 71),(R Z5023 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),Z5579,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,Z4387,Z7674,Z654⟩,⟨Z1322,Z5140,Z1322,Z1322⟩,⟨Z2240,(R Z5755 u114 114),Z2240,Z2240⟩,⟨Z3447,Z7003,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7207,(R u1 Z39 1)⟩,⟨Z877,Z4614,Z877,Z877⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5277,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2489,Z6037,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z316 7),Z4059,Z7366,(R u7 Z316 7)⟩,⟨Z1046,Z4928,Z1046,Z1046⟩,⟨Z1871,Z5390,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6803,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z481 76),Z4216,Z7553,(R u76 Z481 76)⟩,⟨Z1202,(R Z5042 u114 114),Z1202,Z1202⟩,⟨(R u57 Z2091 57),Z5620,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6910,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z691 110),Z4427,Z7729,(R u110 Z691 110)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5160,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2274,(R Z5774 u114 114),Z2274,Z2274⟩,⟨Z3495,Z7028,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7260,(R u65 Z71 65)⟩,⟨(R Z913 u114 114),(R Z4651 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1712,(R Z5298 u114 114),Z1712,Z1712⟩,⟨(R u52 Z2563 52),Z6697,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4095,Z7417,(R u7 Z338 7)⟩,⟨Z1077,Z4948,Z1077,Z1077⟩,⟨Z1931,Z5409,Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z6833,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z581 76),Z4263,Z7606,(R u76 Z581 76)⟩,⟨Z1222,Z5068,Z1222,Z1222⟩,⟨(R Z2161 u46 46),(R Z5641 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z6931,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z736 71),Z4452,Z7788,(R u71 Z736 71)⟩,⟨Z1484,(R Z5179 u114 114),Z1484,Z1484⟩,⟨(R Z2321 u61 61),(R Z5796 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,Z7062,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z7280,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z4686 u114 114),Z973,Z973⟩,⟨(R u36 Z1768 36),Z5342,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2659,Z6735,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),Z4127,Z7462,(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z4986,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5547,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6864,Z2888,Z2888⟩⟩,⟨⟨Z621,Z4296,Z7631,Z621⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5110,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2217,Z5725,Z2217,Z2217⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩,⟨⟨Z787,(R Z4531 u114 114),Z7824,Z787⟩,⟨(R u62 Z1518 62),Z5203,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5819,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3591,Z7102,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7137,(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z4548,Z7837,(R u76 Z796 76)⟩,⟨(R u63 Z1557 63),Z5228,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2403,(R Z5825 u114 114),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3839,Z7294,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z978 28),Z4700,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1791,Z5347,Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6755,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4140,Z7474,(R u1 Z398 1)⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5557,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6870,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z631,Z4304,Z7653,Z631⟩,⟨(R u121 Z1280 121),Z5117,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5734,Z2224,Z2224⟩,⟨Z3417,Z6973,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,Z7174,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4590,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1612 28),(R Z5262 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2461,(R Z5853 u114 114),Z2461,Z2461⟩⟩,⟨⟨Z295,Z3882,Z7337,Z295⟩,⟨Z1008,Z4913,Z1008,Z1008⟩,⟨(R u36 Z1829 36),Z5377,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 Z2681 52),Z6785,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z461 u12 12),Z4179,Z7519,(R Z461 u12 12)⟩,⟨(R u71 Z1169 71),Z5029,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,(R Z5602 u114 114),Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6894,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4399 u114 114),Z7698,(R Z675 u46 46)⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5148,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2245,Z5761,Z2245,Z2245⟩,⟨Z3455,Z7011,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7224,(R u1 Z44 1)⟩,⟨Z887,(R Z4627 u114 114),Z887,Z887⟩,⟨Z1680,Z5283,Z1680,Z1680⟩,⟨(R Z2505 u128 128),Z6257,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,Z7383,(R u71 Z321 71)⟩,⟨Z1053,Z4934,Z1053,Z1053⟩,⟨Z1903,Z5395,Z1903,Z1903⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨Z491,(R Z4232 u114 114),Z7577,Z491⟩,⟨Z1207,Z5048,Z1207,Z1207⟩,⟨(R u121 Z2115 121),(R Z5626 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6917,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4435,Z7773,(R u7 Z707 7)⟩,⟨(R u28 Z1409 28),(R Z5166 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2287 76),Z5780,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3505,Z7040,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,Z7266,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4662,Z940,Z940⟩,⟨(R u36 Z1724 36),Z5304,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2619 52),Z6718,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4103,Z7435,(R u7 Z343 7)⟩,⟨Z1084,Z4971,Z1084,Z1084⟩,⟨(R (R Z1949 u46 46) u54 54),Z5511,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,Z6850,Z2852,Z2852⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4276,Z7614,(R (R u76 Z593 76) u92 92)⟩,⟨Z1227,Z5079,Z1227,Z1227⟩,⟨(R u110 Z2180 110),Z5709,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3353,Z6939,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),Z4461,Z7799,(R u71 Z746 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5185,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,(R Z5802 u114 114),Z2336,Z2336⟩,⟨Z3563,Z7073,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7146,(R u1 Z16 1)⟩,⟨(R u76 Z801 76),Z4559,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1581,Z5236,Z1581,Z1581⟩,⟨Z2412,Z5833,Z2412,Z2412⟩⟩,⟨⟨Z268,Z3861,Z7300,Z268⟩,⟨Z982,Z4712,Z982,Z982⟩,⟨(R (R Z1816 u100 100) u103 103),Z5363,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6759,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4158,Z7485,(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z5566 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),Z6875,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z644,Z4308,Z7657,Z644⟩,⟨(R u28 Z1291 28),(R Z5121 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,(R Z5740 u114 114),Z2233,Z2233⟩,⟨Z3425,Z6979,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7185,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4595,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1623 28),Z5269,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5858 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3886,Z7342,(R u7 Z302 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4918,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u36 Z1833 36),Z5382,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6792,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u76 Z469 76),Z4184,Z7535,(R u76 Z469 76)⟩,⟨(R u71 Z1175 71),Z5033,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5610,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6898,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z679,Z4407,Z7707,Z679⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5152,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u36 Z2253 36),Z5765,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3470,Z7017,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7233,(R u65 Z64 65)⟩,⟨Z895,Z4636,Z895,Z895⟩,⟨(R u65 Z1695 65),Z5288,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6425,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4083,Z7389,(R u71 Z328 71)⟩,⟨Z1067,Z4941,Z1067,Z1067⟩,⟨(R Z1920 u103 103),Z5400,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6817,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4244,Z7597,(R u76 Z526 76)⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z5633,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6923,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4442,Z7778,(R u7 Z716 7)⟩,⟨Z1455,Z5170,Z1455,Z1455⟩,⟨Z2308,Z5786,Z2308,Z2308⟩,⟨Z3521,Z7046,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7272,Z141⟩,⟨Z966,Z4667,Z966,Z966⟩,⟨(R (R Z1759 u100 100) u114 114),Z5330,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2632,Z6724,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),Z4111,Z7454,(R u71 Z363 71)⟩,⟨(R Z1098 u54 54),Z4977,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1954,Z5518,Z1954,Z1954⟩,⟨(R (R Z2872 u103 103) u127 127),Z6856,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4284,Z7620,(R (R u76 Z598 76) u92 92)⟩,⟨Z1231,Z5083,Z1231,Z1231⟩,⟨Z2194,Z5714,Z2194,Z2194⟩,⟨Z3373,Z6950,Z3373,Z3373⟩⟩,⟨⟨Z754,Z4515,Z7809,Z754⟩,⟨(R u62 Z1504 62),Z5195,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5807,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3570,Z7077,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7158,(R u65 Z20 65)⟩,⟨Z811,(R Z4568 u114 114),Z811,Z811⟩,⟨(R (R Z1602 u91 91) u127 127),Z5240,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2434,(R Z5840 u114 114),Z2434,Z2434⟩⟩,⟨⟨Z285,Z3874,Z7320,Z285⟩,⟨(R u52 Z986 52),Z4723,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5368,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2673 52),Z6766,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4164,Z7495,(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z5018,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2035 36),(R Z5573 u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4380,Z7667,Z651⟩,⟨(R u28 Z1302 28),Z5125,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,Z5750,Z2237,Z2237⟩,⟨Z3443,Z6988,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7199,(R u1 Z36 1)⟩,⟨Z871,Z4603,Z871,Z871⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5273,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u110 Z2484 110),Z5869,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u7 Z308 7),Z4052,Z7362,(R u7 Z308 7)⟩,⟨Z1028,Z4924,Z1028,Z1028⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5386,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2735,Z6800,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z477 76),Z4201,Z7543,(R u76 Z477 76)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R (R Z3069 u91 91) u127 127),Z6904,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u110 Z685 110),Z4414,Z7720,(R u110 Z685 110)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5157,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2269,Z5770,Z2269,Z2269⟩,⟨Z3488,Z7023,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7257,(R u65 Z68 65)⟩,⟨Z907,Z4643,Z907,Z907⟩,⟨(R u65 Z1703 65),Z5293,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6581,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4089,Z7405,(R u7 Z335 7)⟩,⟨Z1074,Z4945,Z1074,Z1074⟩,⟨Z1924,(R Z5405 u114 114),Z1924,Z1924⟩,⟨(R u63 Z2827 63),Z6823,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z576 76),Z4248,Z7602,(R u76 Z576 76)⟩,⟨Z1219,Z5065,Z1219,Z1219⟩,⟨Z2151,(R Z5638 u114 114),Z2151,Z2151⟩,⟨Z3321,Z6927,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R Z4448 u114 114),Z7784,(R u7 Z723 7)⟩,⟨(R Z1470 u61 61),Z5175,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5792,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z7059,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3824,Z7277,Z194⟩,⟨Z970,(R Z4680 u114 114),Z970,Z970⟩,⟨(R Z1763 u114 114),Z5336,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2656,Z6731,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),Z4116,Z7458,(R u71 Z367 71)⟩,⟨Z1103,Z4983,Z1103,Z1103⟩,⟨(R u110 Z1965 110),Z5542,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨Z609,(R Z4292 u114 114),Z7626,Z609⟩,⟨Z1235,Z5106,Z1235,Z1235⟩,⟨Z2207,Z5720,Z2207,Z2207⟩,⟨Z3382,Z6955,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u12 12),Z4523,Z7819,(R Z780 u12 12)⟩,⟨(R u62 Z1513 62),Z5200,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5814,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3585,Z7098,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z7164,(R u65 Z24 65)⟩,⟨(R u1 Z828 1),Z4576,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨(R (R Z2452 u103 103) u127 127),Z5845,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩⟩,⟨⟨Z291,Z3878,Z7326,Z291⟩,⟨(R u52 (R u28 Z990 28) 52),Z4907,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z1825 36),Z5373,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2677 52),Z6775,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z440,Z4170,Z7508,Z440⟩,⟨(R u71 Z1161 71),Z5024,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4388,Z7675,Z657⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5141,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z5756,Z2241,Z2241⟩,⟨Z3449,Z7004,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7209,(R u1 Z40 1)⟩,⟨Z879,Z4616,Z879,Z879⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨(R u110 Z2491 110),Z6065,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u7 Z317 7),Z4060,Z7367,(R u7 Z317 7)⟩,⟨Z1047,Z4929,Z1047,Z1047⟩,⟨Z1879,(R Z5391 u114 114),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6806,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),Z4220,Z7554,(R u76 Z482 76)⟩,⟨Z1203,(R Z5043 u114 114),Z1203,Z1203⟩,⟨(R u57 Z2093 57),Z5621,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6911,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z693 110),Z4428,Z7769,(R u110 Z693 110)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5161,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u76 Z2275 76),(R Z5775 u114 114),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3498,Z7033,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,Z7261,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u114 114),(R Z4652 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1715 36),(R Z5299 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u52 Z2564 52),Z6713,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4096,Z7420,(R u7 Z339 7)⟩,⟨Z1078,Z4949,Z1078,Z1078⟩,⟨Z1937,Z5410,Z1937,Z1937⟩,⟨Z2837,Z6835,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z583 76),Z4264,Z7607,(R u76 Z583 76)⟩,⟨Z1223,Z5071,Z1223,Z1223⟩,⟨(R Z2162 u46 46),Z5644,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4453,Z7791,(R u71 Z739 71)⟩,⟨Z1485,(R Z5180 u114 114),Z1485,Z1485⟩,⟨(R u110 Z2323 110),Z5797,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3546,Z7064,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z7282,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z974 52),(R Z4687 u114 114),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1771 36),Z5343,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2660 u116 116),Z6742,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z386,Z4128,Z7463,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z4987,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5548,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2897 52),Z6865,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z623,Z4298,Z7634,Z623⟩,⟨(R u121 Z1268 121),Z5111,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z5726 u114 114),Z2220,Z2220⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z790 76),Z4535,Z7826,(R u76 Z790 76)⟩,⟨(R u62 Z1519 62),Z5204,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5820,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3593,Z7104,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3619,Z7139,(R u1 Z13 1)⟩,⟨(R u76 Z797 76),Z4554,Z7843,(R u76 Z797 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5229 u114 114),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u63 Z2404 63),(R Z5826 u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z247,Z3840,Z7295,Z247⟩,⟨(R u52 (R u28 Z979 28) 52),Z4702,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1805,Z5348,Z1805,Z1805⟩,⟨Z2665,Z6756,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z405 1),Z4150,Z7475,(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5010,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5560 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6871,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z635,Z4305,Z7654,Z635⟩,⟨(R Z1282 u91 91),Z5118,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2226,Z5736,Z2226,Z2226⟩,⟨Z3418,Z6975,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z7175,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4591,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5263,Z1614,Z1614⟩,⟨Z2463,(R Z5854 u114 114),Z2463,Z2463⟩⟩,⟨⟨Z296,Z3883,Z7338,Z296⟩,⟨(R Z1017 u92 92),Z4914,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5378,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6786,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R Z462 u12 12),Z4180,Z7531,(R Z462 u12 12)⟩,⟨(R u71 Z1171 71),(R Z5030 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z5604,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6895,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4400 u114 114),Z7699,(R Z676 u46 46)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5149,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u36 Z2247 36),(R Z5762 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3456,Z7012,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7226,(R u1 Z45 1)⟩,⟨Z888,(R Z4628 u114 114),Z888,Z888⟩,⟨(R u65 Z1689 65),Z5285,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6269,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z4072,Z7384,(R u71 Z324 71)⟩,⟨Z1054,Z4935,Z1054,Z1054⟩,⟨Z1905,(R Z5397 u114 114),Z1905,Z1905⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨Z493,Z4235,Z7582,Z493⟩,⟨Z1208,Z5049,Z1208,Z1208⟩,⟨(R u121 Z2121 121),Z5628,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z3231 63),Z6919,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4436,Z7775,(R u7 Z710 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5167,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2289 u100 100),Z5781,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3506,Z7041,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7267,(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4663,Z947,Z947⟩,⟨(R u36 Z1726 36),Z5305,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2620 52),Z6719,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4104,Z7438,(R u7 Z344 7)⟩,⟨Z1088,(R Z4973 u114 114),Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z5514,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2855,Z6851,Z2855,Z2855⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4278,Z7615,(R (R u76 Z595 76) u92 92)⟩,⟨Z1228,Z5080,Z1228,Z1228⟩,⟨(R Z2186 u122 122),(R Z5711 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),Z4462,Z7803,(R u71 Z748 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5187,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2339,(R Z5803 u114 114),Z2339,Z2339⟩,⟨Z3566,Z7074,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z7147,(R u1 Z17 1)⟩,⟨(R u76 Z803 76),Z4560,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1582,Z5237,Z1582,Z1582⟩,⟨(R u63 Z2413 63),Z5835,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z269,Z3866,Z7301,Z269⟩,⟨(R u52 Z983 52),Z4715,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1817 u103 103),Z5365,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2670 52),Z6760,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4160,Z7492,(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5015 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z6877,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z646,Z4371,Z7659,Z646⟩,⟨Z1293,Z5122,Z1293,Z1293⟩,⟨Z2234,(R Z5741 u114 114),Z2234,Z2234⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7190,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4596,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1630 u64 64),Z5270,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5860 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3918,Z7344,(R u7 Z304 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4919,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5383,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6793,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u76 Z470 76),Z4191,Z7536,(R u76 Z470 76)⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5611 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,Z4408,Z7712,Z680⟩,⟨(R u27 Z1353 27),Z5153,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2254,Z5766,Z2254,Z2254⟩,⟨Z3471,Z7019,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7234,(R u65 Z65 65)⟩,⟨Z901,Z4639,Z901,Z901⟩,⟨(R u65 Z1698 65),Z5289,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z6457,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4084,Z7394,(R u71 Z330 71)⟩,⟨Z1070,Z4942,Z1070,Z1070⟩,⟨(R Z1921 u103 103),Z5401,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6820,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z545 u91 91),Z4245,Z7598,(R Z545 u91 91)⟩,⟨Z1213,Z5057,Z1213,Z1213⟩,⟨(R u121 Z2128 121),Z5634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6924,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4443,Z7779,(R u7 Z719 7)⟩,⟨Z1461,(R Z5172 u114 114),Z1461,Z1461⟩,⟨Z2310,Z5789,Z2310,Z2310⟩,⟨Z3522,Z7047,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3809,Z7273,(R Z162 u12 12)⟩,⟨(R Z967 u91 91),Z4668,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u100 100),Z5332,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2651,Z6725,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z4112,Z7455,(R u71 Z364 71)⟩,⟨(R Z1100 u54 54),Z4980,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u110 Z1959 110),Z5519,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6857,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4288,Z7622,Z599⟩,⟨Z1232,Z5085,Z1232,Z1232⟩,⟨Z2196,Z5715,Z2196,Z2196⟩,⟨Z3375,Z6951,Z3375,Z3375⟩⟩,⟨⟨Z758,Z4516,Z7812,Z758⟩,⟨(R u62 Z1507 62),Z5197,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5808,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3575,Z7079,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7159,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u127 127),(R Z5241 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5841 u114 114),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩⟩,⟨⟨Z287,Z3875,Z7323,Z287⟩,⟨(R u28 Z987 28),Z4724,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1822 36),Z5369,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6770,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u114 114),Z7498,(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z5574 u114 114),Z2038,Z2038⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6886,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z652,Z4383,Z7672,Z652⟩,⟨Z1305,Z5138,Z1305,Z1305⟩,⟨Z2238,Z5753,Z2238,Z2238⟩,⟨Z3445,Z7001,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7202,(R u1 Z37 1)⟩,⟨Z873,Z4608,Z873,Z873⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5274,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z6005,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z314 7),Z4056,Z7363,(R u7 Z314 7)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5387,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2738,Z6801,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z478 76),Z4203,Z7546,(R u76 Z478 76)⟩,⟨Z1198,Z5039,Z1198,Z1198⟩,⟨(R u57 Z2086 57),Z5617,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u110 Z687 110),Z4415,Z7722,(R u110 Z687 110)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5158,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2271,Z5771,Z2271,Z2271⟩,⟨Z3489,Z7024,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7258,(R u65 Z69 65)⟩,⟨Z911,Z4644,Z911,Z911⟩,⟨(R u65 Z1704 65),Z5294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6589,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4091,Z7414,(R u7 Z336 7)⟩,⟨Z1075,(R Z4946 u114 114),Z1075,Z1075⟩,⟨Z1925,(R Z5406 u114 114),Z1925,Z1925⟩,⟨(R u63 Z2830 63),Z6824,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z577 76),Z4259,Z7604,(R u76 Z577 76)⟩,⟨Z1220,Z5066,Z1220,Z1220⟩,⟨(R Z2157 u46 46),(R Z5639 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3325,Z6928,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),Z4450,Z7786,(R u7 Z725 7)⟩,⟨(R Z1471 u61 61),Z5176,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5793,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3533,Z7060,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,Z7278,(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z4682 u114 114),Z971,Z971⟩,⟨(R (R Z1764 u100 100) u114 114),Z5338,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2657,Z6732,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z368 71),Z4123,Z7460,(R u71 Z368 71)⟩,⟨Z1105,Z4984,Z1105,Z1105⟩,⟨(R u110 Z1968 110),Z5543,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u52 Z2884 52),Z6862,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z611,Z4294,Z7627,Z611⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5108,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2210 u59 59),Z5721,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3384,Z6959,Z3384,Z3384⟩⟩,⟨⟨(R Z783 u12 12),Z4524,Z7822,(R Z783 u12 12)⟩,⟨(R u62 Z1515 62),Z5201,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5817 u114 114),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3586,Z7100,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7166,(R u65 Z25 65)⟩,⟨(R u1 Z830 1),Z4582,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u28 Z1607 28),Z5245,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2453 u103 103) u127 127),Z5847,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩⟩,⟨⟨Z292,Z3879,Z7328,Z292⟩,⟨Z997,Z4908,Z997,Z997⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5374,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6780,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨Z447,Z4172,Z7513,Z447⟩,⟨(R u71 Z1163 71),Z5025,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2047 36),Z5584,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z658,Z4391,Z7677,Z658⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5142 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨Z3451,Z7005,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7220,(R u1 Z41 1)⟩,⟨Z882,Z4623,Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5279 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2493 110),Z6077,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u71 Z318 71),Z4067,Z7371,(R u71 Z318 71)⟩,⟨Z1048,(R Z4931 u114 114),Z1048,Z1048⟩,⟨Z1893,Z5392,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z4224,Z7569,Z483⟩,⟨Z1204,(R Z5044 u114 114),Z1204,Z1204⟩,⟨(R u57 Z2095 57),Z5622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6912,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z696 110),Z4431,Z7770,(R u110 Z696 110)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5162,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u76 Z2278 76),(R Z5776 u114 114),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3500,Z7035,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,Z7262,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u114 114),Z4654,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1717,(R Z5300 u114 114),Z1717,Z1717⟩,⟨(R u52 Z2576 52),Z6714,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4099 u114 114),Z7422,(R u7 Z340 7)⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),Z5412,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u63 Z2839 63),Z6836,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z585 76),Z4271,Z7608,(R u76 Z585 76)⟩,⟨Z1224,Z5075,Z1224,Z1224⟩,⟨Z2171,Z5645,Z2171,Z2171⟩,⟨Z3341,Z6935,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),Z4455,Z7793,(R u71 Z740 71)⟩,⟨Z1487,(R Z5181 u114 114),Z1487,Z1487⟩,⟨(R u110 Z2325 110),Z5798,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3547,Z7068,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,Z7283,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z975 28),(R Z4688 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1773 36),Z5344,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2661 u116 116),Z6748,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z387,Z4135,Z7464,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z4988,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z5549,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6866,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z624,Z4300,Z7637,Z624⟩,⟨(R u121 Z1270 121),Z5112,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z5727,Z2221,Z2221⟩,⟨Z3412,Z6966,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z791 76),Z4539,Z7827,(R u76 Z791 76)⟩,⟨(R u62 Z1520 62),Z5205,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u110 Z2396 110),Z5821,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3594,Z7112,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39630 ok39630)
