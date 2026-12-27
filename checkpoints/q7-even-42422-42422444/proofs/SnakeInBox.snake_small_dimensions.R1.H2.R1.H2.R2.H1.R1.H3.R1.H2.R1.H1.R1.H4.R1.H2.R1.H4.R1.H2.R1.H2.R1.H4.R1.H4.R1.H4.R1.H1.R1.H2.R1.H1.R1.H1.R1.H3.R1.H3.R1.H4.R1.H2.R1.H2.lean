import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s18943 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981883681927544884) (lf 90117) (lf 90117)) (lf 123708011454609) (lf 6375989319) (lf 3162411)) (node (node (lf 95118293082253) (lf 981902374564741206) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 119311441649815) (lf 3449251)) (node (node (lf 1220629) (lf 7453151215494289850380) (lf 1220629) (lf 1220629)) (lf 855784546461073558) (lf 1008928926440472734) (lf 117656804851798)) (node (node (lf 10404098780955983101962) (lf 8191291228506517274698) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 14161633475) (lf 1728691) (lf 10469965852))) (node (node (node (lf 1204359) (lf 8043735279319965663286) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 6510223437) (lf 3547567)) (node (node (lf 385055) (lf 123153356243040) (lf 385055) (lf 385055)) (lf 11745452199) (lf 123709622493337) (lf 3473791)) (node (node (lf 117108525670533) (lf 7305604288900155785236) (lf 117108525670533) (lf 117108525670533)) (lf 1405189058732671000) (lf 1859683) (lf 702645112806801432)) (node (lf 88521223397525) (lf 118211393151171) (lf 16577642678) (lf 8043645201829859950636))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (lf 10847144912192639614982) (lf 14698586323) (lf 3473749)) (node (node (lf 1695903) (lf 5903633718300100444168) (lf 1695903) (lf 1695903)) (lf 12953460881) (lf 999920078253801626) (lf 954848891969896476)) (node (node (lf 100615582834835) (lf 972868789043773462) (lf 100615582834835) (lf 100615582834835)) (lf 4362592287) (lf 61030076604459) (lf 105563317338136)) (node (lf 6375596059) (lf 120410416455883) (lf 3178761) (lf 1008900881645305900))) (node (node (node (lf 1237127) (lf 1008918473831350348) (lf 1237127) (lf 1237127)) (lf 1450121) (lf 990910679573217476) (lf 3514795)) (node (node (lf 11879456905) (lf 972885280778911752) (lf 11879456905) (lf 11879456905)) (lf 93091568025196665124454420) (lf 6510338139) (lf 864791193073483830)) (node (node (lf 1677893641) (lf 999917875270238240) (lf 1677893641) (lf 1677893641)) (lf 106115624206496) (lf 1958094) (lf 774704904928591900)) (node (lf 53328528777241) (lf 112713566560397) (lf 3326231) (lf 105565196386356)))) (node (node (node (node (lf 155659) (lf 123157382692916) (lf 155659) (lf 155659)) (lf 8265006124671624773776) (lf 14027448519) (lf 3178801)) (node (node (lf 112710479093893) (lf 117655798071382) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 122609976533143) (lf 3187075)) (node (node (lf 46732801155093) (lf 8781316788803793485836) (lf 46732801155093) (lf 46732801155093)) (lf 1107989974220062870) (lf 193520556818512) (lf 15033491552)) (node (lf 10537361555) (lf 5704818693) (lf 958517) (lf 8264952087519248678956))) (node (node (node (lf 1335435) (lf 8265123229802647207990) (lf 1335435) (lf 1335435)) (lf 15235113123) (lf 123159329751244) (lf 3293511)) (node (node (lf 1187979) (lf 936825696159399948) (lf 1187979) (lf 1187979)) (lf 16040452263) (lf 123159866687640) (lf 702645113813434392)) (node (node (lf 7822230220957885309074) (lf 7305793440084505690132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12752142506) (lf 1859779) (lf 7527082313574408159256)) (node (lf 720662262378037388) (lf 117661570228358) (lf 1941725) (lf 105564659515436))) (node (node (node (lf 10000375941) (lf 119859653066816) (lf 10000375941) (lf 10000375941)) (lf 12282355879) (lf 14430134467) (lf 3424599)) (node (node (lf 1140957193) (lf 7305586267904576503816) (lf 1140957193) (lf 1140957193)) (lf 1482931) (lf 14832853205) (lf 94567329103916)) (node (node (lf 118209782161559) (lf 7305793441184017317910) (lf 118209782161559) (lf 118209782161559)) (lf 12953575583) (lf 1941613) (lf 116558433779736)) (node (lf 10805829787) (lf 927853687049044106) (lf 3162383) (lf 11543593004))) (node (node (node (lf 10268778629) (lf 112158239965260) (lf 10268778629) (lf 10268778629)) (lf 90068884478223274941366282) (lf 990910679573102740) (lf 3457387)) (node (node (lf 14027202705) (lf 972891877848776712) (lf 14027202705) (lf 14027202705)) (lf 99517749035156) (lf 6376087639) (lf 12214919222)) (node (node (lf 88520954929289) (lf 7674728331454972461094) (lf 88520954929289) (lf 88520954929289)) (lf 12953452704) (lf 16040706222) (lf 810733701679185948)) (node (lf 87046201075363972919787536) (lf 8117504253868195217548) (lf 3375389) (lf 918833287144243252)))) (node (node (node (node (lf 548883) (lf 12080578612) (lf 548883) (lf 548883)) (lf 2617548835) (lf 14966972619) (lf 3391797)) (node (node (lf 7526974222789667537028) (lf 1008926171352268890) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 7449468971) (lf 8191327264458147414166) (lf 3416479)) (node (node (lf 86321931657363) (lf 7305631306099873546252) (lf 86321931657363) (lf 86321931657363)) (lf 8120623157) (lf 123710025179345) (lf 1106026)) (node (lf 8043492070650799079562) (lf 14295867589) (lf 8121147479) (lf 810742498980167724))) (node (node (node (lf 1597603) (lf 1008906380142968886) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 123159329734800) (lf 3244363)) (node (node (lf 1695889) (lf 5903588682303826657288) (lf 1695889) (lf 1695889)) (lf 1369121227842879504) (lf 50033349713947) (lf 954846692946640920)) (node (node (lf 30238650343447) (lf 7674755343157132083220) (lf 30238650343447) (lf 30238650343447)) (lf 4362575925) (lf 1941669) (lf 810731503863889944)) (node (lf 990879889489035404) (lf 5436399625) (lf 210014640652350) (lf 112161729380396))) (node (node (node (lf 13221666949) (lf 12885737536) (lf 13221666949) (lf 13221666949)) (lf 11208532105) (lf 1744981) (lf 3440987)) (node (node (lf 3288604689) (lf 7231844327605877866504) (lf 3288604689) (lf 3288604689)) (lf 1466531) (lf 15101305037) (lf 963869285364187188)) (node (node (lf 7896026205551489900678) (lf 8191246163922941165590) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 864796144030826654) (lf 1941709) (lf 119856968712216)) (node (lf 10671579287) (lf 1679437) (lf 3293455) (lf 8264961099116549947444))) (node (node (node (lf 352267) (lf 123159530176596) (lf 352267) (lf 352267)) (lf 783720904639398026) (lf 12618104422856248672326) (lf 3391859)) (node (node (lf 1812127763) (lf 5903624713299868942348) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 123710025195727) (lf 1008911876090232843)) (node (node (lf 119307817394325) (lf 999917875672891430) (lf 119307817394325) (lf 119307817394325)) (lf 5033746499) (lf 811091) (lf 100066027552796)) (node (lf 88521223381137) (lf 1695823) (lf 3244321) (lf 116560312827956)))) (node (node (node (node (lf 1138821) (lf 7822338321638029361206) (lf 1138821) (lf 1138821)) (lf 6644097059) (lf 16040845519) (lf 3244351)) (node (node (lf 385041) (lf 14630715482) (lf 385041) (lf 385041)) (lf 11879702699) (lf 9076798001593970114710) (lf 3359103)) (node (node (lf 99516339658901) (lf 5903633724897170210836) (lf 99516339658901) (lf 99516339658901)) (lf 8120705077) (lf 123709622460577) (lf 983051)) (node (lf 15944730714125) (lf 954875284410613892) (lf 974903) (lf 8264961094718503436332))) (node (node (node (lf 1409359877) (lf 112163071557696) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 5704933443) (lf 3342673)) (node (node (lf 1302663) (lf 7231790284410349322248) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 1558295504352788506) (lf 83571944390680)) (node (node (lf 84023517438318590189256710) (lf 7231844335302459260950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094074909) (lf 13208400242012121219142) (lf 7527136356769936703512)) (node (lf 4228128799) (lf 58829979623499) (lf 3252619) (lf 954857687056285740))) (node (node (node (lf 188423) (lf 954875279242330188) (lf 188423) (lf 188423)) (lf 1368201) (lf 1531287650685190164) (lf 3375457)) (node (node (lf 10805715085) (lf 7010510420318724866056) (lf 10805715085) (lf 10805715085)) (lf 3557187605) (lf 14832738461) (lf 12080021515)) (node (node (lf 18143619768329) (lf 8781587012478017601562) (lf 18143619768329) (lf 18143619768329)) (lf 35738356162593) (lf 7449960551) (lf 10201530392)) (node (lf 14966579351) (lf 12249124497688531386380) (lf 3211543) (lf 8043645206227906461748))) (node (node (node (lf 1400971) (lf 116556286476372) (lf 1400971) (lf 1400971)) (lf 97318390292645) (lf 122610110881991) (lf 3252619)) (node (node (lf 10403111059) (lf 6493920523659648335884) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 1008928926708973774) (lf 14228185172)) (node (node (lf 972861642219094152) (lf 972886384317087812) (lf 972861642219094152) (lf 972861642219094152)) (lf 15235326147) (lf 2023635) (lf 954848890963263516)) (node (lf 123708011454621) (lf 7449747535) (lf 3227943) (lf 963869283418030132))))) (node (node (node (node (node (lf 155653) (lf 119858847760436) (lf 155653) (lf 155653)) (lf 7084274890716363292816) (lf 7449731143) (lf 3195179)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 135804250415255) (lf 3473785)) (node (node (lf 46732801122323) (lf 7674512144379207122956) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974220161190) (lf 1004422578034032798) (lf 14630469639)) (node (node (lf 10404368998033136959498) (lf 8781587038866296668234) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15235375299) (lf 135255098540210) (lf 7084360466799689891884))) (node (node (node (lf 1335431) (lf 8265096208204882935862) (lf 1335431) (lf 1335431)) (lf 12013854883) (lf 53331750395921) (lf 3211591)) (node (node (lf 647199) (lf 15033368672) (lf 647199) (lf 647199)) (lf 12819226795) (lf 123159866687700) (lf 3506559)) (node (node (lf 117110136348821) (lf 7231844334202947633172) (lf 117110136348821) (lf 117110136348821)) (lf 12819259563) (lf 7181492323) (lf 6641602569237720039448)) (node (lf 88521223397517) (lf 963883583311200390) (lf 206716307161204) (lf 8265006130714777223212))) (node (node (node (lf 10000343173) (lf 963875880219361344) (lf 10000343173) (lf 10000343173)) (lf 10847144912193109417990) (lf 14295916739) (lf 3490133)) (node (node (lf 1695919) (lf 6124994647185017716744) (lf 1695919) (lf 1695919)) (lf 864788446912544912) (lf 990912328639266970) (lf 85770967498780)) (node (node (lf 118207768879251) (lf 8191102048734865047574) (lf 118207768879251) (lf 118207768879251)) (lf 11732417495893667069982) (lf 13355938164705535475786) (lf 864774699392434200)) (node (lf 4228112407) (lf 120410282221763) (lf 3227913) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 1008918474770874444) (lf 1368199) (lf 1368199)) (lf 96768164659336) (lf 990910679573217428) (lf 3457383)) (node (node (lf 14026940553) (lf 8191237149027105013768) (lf 14026940553) (lf 14026940553)) (lf 99517816152213) (lf 53332690034719) (lf 954863185621057590)) (node (node (lf 2214797321) (lf 8781541981979301953572) (lf 2214797321) (lf 2214797321)) (lf 12953567408) (lf 1958062) (lf 94568469331996)) (node (lf 53330676293661) (lf 130306155323589) (lf 3195163) (lf 864790092555223092)))) (node (node (node (node (lf 286731) (lf 1008905280631341108) (lf 286731) (lf 286731)) (lf 8265006124671624741008) (lf 14966989007) (lf 3211569)) (node (node (lf 112711552835717) (lf 14362165334) (lf 112711552835717) (lf 112711552835717)) (lf 7449485359) (lf 135804653068439) (lf 3219847)) (node (node (lf 46732801187861) (lf 7231817308207136849932) (lf 46732801187861) (lf 46732801187861)) (lf 9076653868811560468630) (lf 193520556818464) (lf 123153356161031)) (node (lf 120407060603027) (lf 117111747289283) (lf 2023543) (lf 810742497772208172))) (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (lf 8338730055520019054755) (lf 1008921229322190992) (lf 3342663)) (node (node (lf 1187975) (lf 1071971068376105040) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 123159866671256) (lf 810731504870522904)) (node (node (lf 7822230218758660702340) (lf 7674728321559367811092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12752142490) (lf 1859747) (lf 7822230218754297856024)) (node (lf 990879889489084564) (lf 963883583311200390) (lf 1933532) (lf 864785694508711980))) (node (node (node (lf 11074117765) (lf 981890279936835648) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 14430134419) (lf 3490135)) (node (node (lf 2214731785) (lf 7674521149379438624776) (lf 2214731785) (lf 2214731785)) (lf 1499315) (lf 14832853197) (lf 819754097288069172)) (node (node (lf 118209782145171) (lf 7674728322658879438870) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372703) (lf 7315742797) (lf 954846691940007960)) (node (lf 10805829783) (lf 981897982156300426) (lf 3211535) (lf 94566053920812))) (node (node (node (lf 10268844169) (lf 13691191372) (lf 10268844169) (lf 10268844169)) (lf 10994736874783047434250) (lf 1761367) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 999917873659625480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148048020) (lf 6376054815) (lf 12214255627)) (node (node (lf 119307817394327) (lf 7674737338654227218470) (lf 119307817394327) (lf 119307817394327)) (lf 1597507) (lf 16040706222) (lf 810733701947621404)) (node (lf 106113677910173) (lf 8707800064226900869260) (lf 3391773) (lf 112162266251316)))) (node (node (node (node (lf 548899) (lf 8265006136212335362102) (lf 548899) (lf 548899)) (lf 2885984291) (lf 16040714443) (lf 3424565)) (node (node (lf 7527046280383705464964) (lf 119854821326938) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228243495) (lf 9076798002144061571222) (lf 3441021)) (node (node (lf 117108257235091) (lf 7674584201973245181964) (lf 117108257235091) (lf 117108257235091)) (lf 8120705079) (lf 123710025179297) (lf 9060679786)) (node (lf 1286173) (lf 117111747289221) (lf 8121147447) (lf 7527091331768779194412))) (node (node (node (lf 7158066364012550996100) (lf 12214648886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1417381) (lf 1728595) (lf 3342667)) (node (node (lf 1302667) (lf 5534689829625983565832) (lf 1302667) (lf 1302667)) (lf 11215908654132681342992) (lf 1558297154224275530) (lf 963853892201398296)) (node (node (lf 47830836387863) (lf 972891878654083092) (lf 47830836387863) (lf 47830836387863)) (lf 4362575917) (lf 1613989) (lf 7084369463003828371480)) (node (lf 1302559) (lf 5436383241) (lf 210014640521278) (lf 918828890037256236))) (node (node (node (lf 13221798021) (lf 12885770304) (lf 13221798021) (lf 13221798021)) (lf 1368229) (lf 1531287650685304900) (lf 3490139)) (node (node (lf 5436088337) (lf 7305631303900850290696) (lf 5436088337) (lf 5436088337)) (lf 1466515) (lf 15101304989) (lf 981883683873701940)) (node (node (lf 7896026205551422750854) (lf 999917874599149590) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1581121) (lf 1941677) (lf 981868289704280088)) (node (lf 12819095707) (lf 44535388921925) (lf 3326223) (lf 100067638165556))) (node (node (node (lf 614411) (lf 1008922872817385556) (lf 614411) (lf 614411)) (lf 26941055131685) (lf 12618104422856248672278) (lf 3424627)) (node (node (lf 10134659219) (lf 6051198665889813790732) (lf 10134659219) (lf 10134659219)) (lf 3691307031) (lf 123710025162959) (lf 12886007872)) (node (node (lf 119307817394313) (lf 972886382974910512) (lf 119307817394313) (lf 119307817394313)) (lf 13356277955) (lf 679987) (lf 864776897207730204)) (node (lf 106113677893785) (lf 5436465227) (lf 3277089) (lf 954862085102796852)))) (node (node (node (node (lf 1204357) (lf 8265060179407863906358) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 8781650092566125297862) (lf 3309887)) (node (node (lf 647185) (lf 15033221216) (lf 647185) (lf 647185)) (lf 11879702695) (lf 123709622509781) (lf 3383707)) (node (node (lf 117108525703317) (lf 7674521155976508391444) (lf 117108525703317) (lf 117108525703317)) (lf 8120606745) (lf 1013431976714764448) (lf 1138808)) (node (lf 18143888187405) (lf 6912794691) (lf 7986798679) (lf 819749697295401004))) (node (node (node (lf 2483101701) (lf 918839885153534016) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 5704933395) (lf 3375445)) (node (node (lf 1433735) (lf 7305577260705321746440) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 122610245001371) (lf 810733703893778460)) (node (node (lf 84023517546404981246148614) (lf 7674566193072293806102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094009373) (lf 13208400242012121219110) (lf 7822284261949826400280)) (node (lf 6375612447) (lf 99739700883462732043010058) (lf 3260675) (lf 117659287601196))) (node (node (node (lf 319495) (lf 117661435084876) (lf 319495) (lf 319495)) (lf 11879620745) (lf 121510599237781) (lf 3408225)) (node (node (lf 11879456909) (lf 7231871349203642138632) (lf 11879456909) (lf 11879456909)) (lf 4094074917) (lf 8265136760400524181660) (lf 12080734260)) (node (node (lf 2214797335) (lf 999917874867585050) (lf 2214797335) (lf 2214797335)) (lf 4362477601) (lf 7449960527) (lf 6641602571436743295004)) (node (lf 14966841503) (lf 12249124496039062568972) (lf 3227927) (lf 8265006135112823734324))) (node (node (node (lf 1663115) (lf 14228062292) (lf 1663115) (lf 1663115)) (lf 130304007577741) (lf 135804653084887) (lf 3375481)) (node (node (lf 12013723795) (lf 7010429357724455305228) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 8265145767599913156766) (lf 116557293224020)) (node (node (lf 972865490711134344) (lf 972891881875308612) (lf 972865490711134344) (lf 972865490711134344)) (lf 13624729795) (lf 2023603) (lf 117658213859356)) (node (lf 106113677861009) (lf 5302214727) (lf 3260711) (lf 117659824472116))))) (node (node (node (node (node (lf 286725) (lf 981883682867068980) (lf 286725) (lf 286725)) (lf 8264866511433774596240) (lf 7449862223) (lf 3309867)) (node (node (lf 112711552868493) (lf 1008923972329013334) (lf 112711552868493) (lf 112711552868493)) (lf 3288719403) (lf 122609976631495) (lf 3506553)) (node (node (lf 29139004497941) (lf 972858892767887372) (lf 29139004497941) (lf 29139004497941)) (lf 1107989974220161174) (lf 1843297) (lf 14630469643)) (node (node (lf 10671595675) (lf 1071975472529522768) (lf 10671595675) (lf 10671595675)) (lf 1613893) (lf 991349) (lf 7527082324569524437036))) (node (node (node (lf 1597575) (lf 954863183674900534) (lf 1597575) (lf 1597575)) (lf 15235080355) (lf 6510223377) (lf 3227975)) (node (node (lf 647215) (lf 983142) (lf 647215) (lf 647215)) (lf 16040452267) (lf 1008925627905638552) (lf 3539327)) (node (node (lf 6641530511650192507012) (lf 7305631310497920057364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819259547) (lf 7181459523) (lf 6715425574329711493144)) (node (lf 86322065875085) (lf 113263053914246) (lf 892989) (lf 864785693300752428))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 14295916691) (lf 3359063)) (node (node (lf 7600842271574581133446) (lf 7010438362724686807048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 3691421747) (lf 999919527894007962) (lf 85770967646236)) (node (node (lf 100615985504407) (lf 7305766419586253045782) (lf 100615985504407) (lf 100615985504407)) (lf 12953575607) (lf 13355938164705535475754) (lf 112160387203096)) (node (lf 6375596055) (lf 120410416439491) (lf 3260681) (lf 1008900882584829996))) (node (node (node (lf 1630343) (lf 13691043916) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 972894631594852500) (lf 3359083)) (node (node (lf 11879587985) (lf 972886380290555912) (lf 11879587985) (lf 11879587985)) (lf 12148162724) (lf 6510338135) (lf 963870384875814966)) (node (node (lf 88520954929301) (lf 7305766428382346068006) (lf 88520954929301) (lf 88520954929301)) (lf 12953567392) (lf 16040706222) (lf 774704905868115996)) (node (lf 53330676293657) (lf 121509793800333) (lf 3244315) (lf 7896125296833490157620)))) (node (node (node (node (lf 548875) (lf 12080431156) (lf 548875) (lf 548875)) (lf 8265006124671490523280) (lf 16040730831) (lf 3244337)) (node (node (lf 112711552966797) (lf 14362280022) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 135804116066455) (lf 3375485)) (node (node (lf 46732801122309) (lf 7305604284502109274124) (lf 46732801122309) (lf 46732801122309)) (lf 4362526773) (lf 1585320401457250336) (lf 123153356161035)) (node (lf 14698127515) (lf 13758931139) (lf 991351) (lf 810742498040643628))) (node (node (node (lf 1335443) (lf 981884782378696758) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 114912791199888) (lf 3490121)) (node (node (lf 1302673) (lf 5460866824533992112136) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1794139) (lf 819738704125280280)) (node (node (lf 7822230220957683957892) (lf 7674737328758622568468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12752076954) (lf 1859749) (lf 810731502655930392)) (node (lf 990879889489084556) (lf 5436399685) (lf 7449862207) (lf 7822338316140471222316))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 819750800901554310) (lf 14698569923) (lf 3359067)) (node (node (lf 3288473609) (lf 972859992011096072) (lf 3288473609) (lf 3288473609)) (lf 12282388643) (lf 14832853149) (lf 864790093561856052)) (node (node (lf 6715326495144419672198) (lf 7674737329858134196246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292335) (lf 7315742765) (lf 117657945423896)) (node (lf 12819112095) (lf 981896882577490058) (lf 3244303) (lf 11543707692))) (node (node (node (lf 684626317392527492) (lf 117661971955796) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611234467) (lf 47834326425623) (lf 3482023)) (node (node (lf 1204243) (lf 5534689831825006821388) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 105784551419033653416149022) (lf 100064618807350)) (node (node (lf 119307280507017) (lf 972886382303821862) (lf 119307280507017) (lf 119307280507017)) (lf 4765294659) (lf 974931) (lf 98966515908636)) (node (lf 123705863954589) (lf 8707854107422429315212) (lf 3490077) (lf 918833288083767348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565330604086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 2886000675) (lf 14966972615) (lf 3309881)) (node (node (lf 7527046286980775231620) (lf 14630600794) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 7449468967) (lf 9076770979996205891734) (lf 3473789)) (node (node (lf 117108525670547) (lf 972888579582279692) (lf 117108525670547) (lf 117108525670547)) (lf 8120623129) (lf 123710025113761) (lf 983047)) (node (lf 18143888236565) (lf 13758931077) (lf 974951) (lf 7822239236948668891180))) (node (node (node (lf 1089541) (lf 12214681654) (lf 1089541) (lf 1089541)) (lf 1482917) (lf 5839167571) (lf 3457357)) (node (node (lf 1433739) (lf 5682263782215928414216) (lf 1433739) (lf 1433739)) (lf 1369129474381430800) (lf 1558297154224275482) (lf 981868290710913048)) (node (node (lf 47832447000599) (lf 999917874464931860) (lf 47832447000599) (lf 47832447000599)) (lf 4362575901) (lf 129757540286628) (lf 100065759117336)) (node (lf 2214846491) (lf 1477224662940811272) (lf 3187075) (lf 954857686116761644))) (node (node (node (lf 7231862348606289805445) (lf 12885884992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879637129) (lf 1531287650685304852) (lf 3318163)) (node (node (lf 5436219409) (lf 7674566185375712411656) (lf 5436219409) (lf 5436219409)) (lf 1482805) (lf 14832804045) (lf 98965107032116)) (node (node (lf 1253401) (lf 7231844337501482516506) (lf 1253401) (lf 1253401)) (lf 4362592305) (lf 15906480301) (lf 123155503644696)) (node (lf 14966579355) (lf 44535388921869) (lf 3178773) (lf 7527136372163099492404))) (node (node (node (lf 1155211) (lf 14227914836) (lf 1155211) (lf 1155211)) (lf 24741897609229) (lf 119311441748167) (lf 3473779)) (node (node (lf 10403094675) (lf 6124985642184786214924) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 122610245099727) (lf 105562176946240)) (node (node (lf 720660063086346376) (lf 8781541988576371720240) (lf 720660063086346376) (lf 720660063086346376)) (lf 13624713411) (lf 13651122103079349665842) (lf 864776897476165660)) (node (lf 123705863938201) (lf 5436465223) (lf 3162407) (lf 8043744285419708792884)))) (node (node (node (node (lf 1335429) (lf 918834386655871030) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 1712209) (lf 3350935)) (node (node (lf 385035) (lf 123153356210272) (lf 385035) (lf 385035)) (lf 12819243183) (lf 119311441764505) (lf 3408255)) (node (node (lf 117108257235077) (lf 972859992816402452) (lf 117108257235077) (lf 117108257235077)) (lf 8120705049) (lf 1013431976446263456) (lf 6346382606463792283672)) (node (lf 10478020867438799962132) (lf 6912925767) (lf 7986667575) (lf 100067101294636))) (node (node (node (lf 4630585349) (lf 954868680964603968) (lf 4630585349) (lf 4630585349)) (lf 10846928735012479320070) (lf 6107619411) (lf 3391829)) (node (node (lf 1695879) (lf 7674512142180183867400) (lf 1695879) (lf 1695879)) (lf 11879686289) (lf 999920078253867210) (lf 819740903148535836)) (node (node (lf 84023517546408279848181766) (lf 972865490508840982) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1564735) (lf 61030211084387) (lf 7896071238244798824472)) (node (lf 2080595991) (lf 99740291179273090748661770) (lf 3293443) (lf 119858310889516))) (node (node (node (lf 581639) (lf 119860458373196) (lf 581639) (lf 581639)) (lf 1450149) (lf 119311307415701) (lf 3440993)) (node (node (lf 14026940557) (lf 7305658325498614562824) (lf 14026940557) (lf 14026940557)) (lf 4094074901) (lf 1826911) (lf 98965107179572)) (node (node (lf 1677910025) (lf 8191246169420499304480) (lf 1677910025) (lf 1677910025)) (lf 11806208975238779502624) (lf 7449927759) (lf 6715389547731715719196)) (node (lf 1318945) (lf 12249124497688531337228) (lf 3277079) (lf 864790091347263540))) (node (node (node (lf 42334217707533) (lf 981902373356781654) (lf 42334217707533) (lf 42334217707533)) (lf 1062946280693907620) (lf 122610110881943) (lf 3408249)) (node (node (lf 14161207443) (lf 7231790286609372577804) (lf 14161207443) (lf 14161207443)) (lf 135802505322663) (lf 1008928926708973726) (lf 981902375571374166)) (node (node (lf 972865490711117960) (lf 972891882009526342) (lf 972865490711117960) (lf 972865490711117960)) (lf 14161600707) (lf 1859795) (lf 981870487519576092)) (node (lf 123705863905425) (lf 6375989323) (lf 3309863) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 548869) (lf 1008905279691817012) (lf 548869) (lf 548869)) (lf 8265006124671624773784) (lf 14027448523) (lf 3457325)) (node (node (lf 95118293049477) (lf 14362132566) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 135804653068487) (lf 3539321)) (node (node (lf 46731190542357) (lf 8191020978444014092300) (lf 46731190542357) (lf 46731190542357)) (lf 1107986125593821334) (lf 53332689952801) (lf 119855828107354)) (node (node (lf 120407194837147) (lf 8781650092559614853200) (lf 120407194837147) (lf 120407194837147)) (lf 5704884293) (lf 958549) (lf 8043591158634331406380))) (node (node (node (lf 1204363) (lf 116560447045686) (lf 1204363) (lf 1204363)) (lf 12013887651) (lf 12396644407632502292496) (lf 3260743)) (node (node (lf 81605370723245044590002182) (lf 983146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819226791) (lf 119311374647448) (lf 98965106622475)) (node (node (lf 7822122132367603810436) (lf 8781397857995132813332) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819194011) (lf 7181459491) (lf 7084360455804573614104)) (node (lf 88521223348365) (lf 117661100425350) (lf 208914994790460) (lf 864785693569187884))) (node (node (node (lf 13221568645) (lf 981890278728876096) (lf 13221568645) (lf 13221568645)) (lf 12282290339) (lf 14698602707) (lf 3408215)) (node (node (lf 1187857) (lf 7231799291609604079624) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 15101305051) (lf 85771236081692)) (node (node (lf 118208171548823) (lf 972881983183503382) (lf 118208171548823) (lf 118208171548823)) (lf 12953575599) (lf 13355929156955920744490) (lf 918817894920978456)) (node (lf 6375858207) (lf 8043708269824413548682) (lf 3293449) (lf 11543560236))) (node (node (node (lf 9739988966106397196292) (lf 13691076684) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994466657705893576714) (lf 990909030104334484) (lf 3391851)) (node (node (lf 14027071633) (lf 8191246156226359771144) (lf 14027071633) (lf 14027071633)) (lf 12148162708) (lf 6510338079) (lf 981884783385329718)) (node (node (lf 119307280507029) (lf 7305793449980110340134) (lf 119307280507029) (lf 119307280507029)) (lf 106115624206496) (lf 16040706222) (lf 7084360458003596869660)) (node (lf 87045020344130017658339344) (lf 8707854109071898132676) (lf 3277083) (lf 8265060178308352278580)))) (node (node (node (node (lf 286739) (lf 12080463924) (lf 286739) (lf 286739)) (lf 1335331) (lf 13893198023) (lf 3309873)) (node (node (lf 6346382602072256233604) (lf 123159932829786) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228243499) (lf 9076798002144061571270) (lf 3391869)) (node (node (lf 83418980732527781374738436) (lf 7231844329804901122060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691421721) (lf 193520556703776) (lf 9060679782)) (node (lf 14698111123) (lf 14295802051) (lf 8121147495) (lf 98967589650476))) (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 123159329751184) (lf 3195211)) (node (node (lf 1433745) (lf 5682227753418909384712) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 52232909840411) (lf 864774695634010123)) (node (node (lf 7822230220957885309060) (lf 8191246162823429537812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11946770586) (lf 15906660549) (lf 98966247473176)) (node (lf 990878240020267148) (lf 4765294601) (lf 210014640652382) (lf 8265060173910305767468))) (node (node (node (lf 11074183301) (lf 1008911877701107776) (lf 11074183301) (lf 11074183301)) (lf 11879637157) (lf 14698569875) (lf 3391835)) (node (node (lf 5435957257) (lf 5903651732698609958920) (lf 5435957257) (lf 5435957257)) (lf 12282388627) (lf 15101305045) (lf 954862086109429812)) (node (node (lf 7895918115861830975622) (lf 972886381230080022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819292319) (lf 7315497005) (lf 981868288496320536)) (node (lf 14966595743) (lf 981897982089117834) (lf 3260687) (lf 7084369478396991160372))) (node (node (node (lf 221195) (lf 981901275053113428) (lf 221195) (lf 221195)) (lf 11745452195) (lf 52232641372183) (lf 3359091)) (node (node (lf 1543675923) (lf 5682263784414951669772) (lf 1543675923) (lf 1543675923)) (lf 4228309031) (lf 123710025195735) (lf 963875882433953856)) (node (node (lf 88520954912905) (lf 8191246172719034187814) (lf 88520954912905) (lf 88520954912905)) (lf 5033730115) (lf 974899) (lf 810733702887145500)) (node (lf 106113677910169) (lf 8707854109071898083468) (lf 3178785) (lf 954862083894837300)))) (node (node (node (node (lf 1106053) (lf 864791192066850870) (lf 1106053) (lf 1106053)) (lf 3422871587) (lf 16040714439) (lf 3162431)) (node (node (lf 253969) (lf 119854821359706) (lf 253969) (lf 253969)) (lf 7449600047) (lf 9076798002144061472918) (lf 3506557)) (node (node (lf 86321931657349) (lf 999917873928060940) (lf 86321931657349) (lf 86321931657349)) (lf 4362510361) (lf 123709890961569) (lf 1106040)) (node (lf 18143888236557) (lf 14295801989) (lf 974935) (lf 8043600165833586163756))) (node (node (node (lf 872488965) (lf 12214796342) (lf 872488965) (lf 872488965)) (lf 1351813) (lf 6107603027) (lf 3490125)) (node (node (lf 1695883) (lf 5903624711100845686792) (lf 1695883) (lf 1695883)) (lf 11879702701) (lf 1558297154224209946) (lf 10201653272)) (node (node (lf 84022336846697872777953286) (lf 1071975468502990868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074925) (lf 61029808136231) (lf 819738703118647320)) (node (lf 2214846487) (lf 1663051) (lf 3227907) (lf 116559775957036))) (node (node (node (lf 73735) (lf 954875278302806092) (lf 73735) (lf 73735)) (lf 1450151) (lf 12544308434414017740820) (lf 3342687)) (node (node (lf 9731940489) (lf 972865489569316872) (lf 9731940489) (lf 9731940489)) (lf 3557187621) (lf 14832803997) (lf 12080701492)) (node (node (lf 1677910037) (lf 7305631313796454940698) (lf 1677910037) (lf 1677910037)) (lf 4362592289) (lf 1957999) (lf 10201415704)) (node (lf 12819095703) (lf 12249124497688531386436) (lf 3162391) (lf 7822284277342989189172))) (node (node (node (lf 1269899) (lf 14227947604) (lf 1269899) (lf 1269899)) (lf 90673421238059478307602444) (lf 119311441748119) (lf 3506547)) (node (node (lf 12013707411) (lf 6272559594774731063308) (lf 12013707411) (lf 12013707411)) (lf 105015642841255) (lf 122610245099679) (lf 112159515148364)) (node (node (lf 972865490711134356) (lf 8781541996272953114686) (lf 972865490711134356) (lf 972865490711134356)) (lf 14161584323) (lf 2023651) (lf 864776898415689756)) (node (lf 123705863938193) (lf 6376005711) (lf 3211559) (lf 963869283149594676)))) (node (node (node (node (lf 1597573) (lf 918834387595395126) (lf 1597573) (lf 1597573)) (lf 12013838499) (lf 6510223439) (lf 3522881)) (node (node (lf 385031) (lf 15033253984) (lf 385031) (lf 385031)) (lf 16040468655) (lf 123709622509721) (lf 3441023)) (node (node (lf 117110136316053) (lf 7231817312605183361044) (lf 117110136316053) (lf 117110136316053)) (lf 1405158271735988248) (lf 1013430876934635680) (lf 6641530511643681980440)) (node (lf 10478020865789331144716) (lf 98531217821735768159698950) (lf 16577650871) (lf 7527136367765052981292))) (node (node (node (lf 1409392645) (lf 954868681233039424) (lf 1409392645) (lf 1409392645)) (lf 10847144907794593103878) (lf 14430150867) (lf 3424597)) (node (node (lf 1433759) (lf 972858892499451912) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 999920078253867162) (lf 864776899422322716)) (node (node (lf 84023517546408279781031942) (lf 7305658333195195957270) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362592311) (lf 61030076801099) (lf 864774698184474648)) (node (lf 4228112411) (lf 99740291233317385788735498) (lf 3318163) (lf 981879284820557868))) (node (node (node (lf 1122439) (lf 981896877006602316) (lf 1122439) (lf 1122439)) (lf 1351817) (lf 121510330671253) (lf 3490145)) (node (node (lf 10805715081) (lf 7674593206973476683784) (lf 10805715081) (lf 10805715081)) (lf 3557072917) (lf 53332690034775) (lf 98965375615028)) (node (node (lf 2214797333) (lf 8781541979780278698016) (lf 2214797333) (lf 2214797333)) (lf 106115691323553) (lf 7449927727) (lf 7084324429206577840156)) (node (lf 18143888220177) (lf 114912724082885) (lf 3293463) (lf 864790091615698996))) (node (node (node (lf 42334217805837) (lf 119861129461846) (lf 42334217805837) (lf 42334217805837)) (lf 1062944631225090188) (lf 135804250415303) (lf 3424633)) (node (node (lf 7748434236364146507923) (lf 7305577262904345001996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 135801968320663) (lf 1008928926708908190) (lf 14362402902)) (node (node (lf 1269787) (lf 999917877820375110) (lf 1269787) (lf 1269787)) (lf 15235342531) (lf 1859763) (lf 10469851164)) (node (lf 123708011454617) (lf 7449731147) (lf 3326247) (lf 981883681659109428))))))
set_option maxRecDepth 524288 in
private def p18943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fa09cc059027104ee02c813a827b016409e413780b204da1ddc07307750b862c482e088b3161c22c44578b0e115a22ac58708a909ae038826a877f01cc1df44538b0e114a330c6810ce5192634086488c431a4433b45eb8d2217aa2dbc6790b6d172634485c88c3f188430f465f8cc2197a329c6610ca5192e330864a8c87198432146378cc218da316c6610c5917b633085ec8cc719b433446578cda198a31ac66d0c6916ee34d85ba8cab1a6c332461d8c3a195a31cc61d0c71185632a86148be719ac2f945a78d2e169a33bc68f0b4d19d634a85a68aeb19dc2ba466f8cea15d22ddc66f0ae900562dd80148b6f16dc00a4a3b8196015c51d4a8d837e0a3c1a149f980b627e250ac0f100b228524edc4d713b5274603c89d0933f01944cf43c780f60f1a04ac0750129024e03a8092879301ec1e443cd80f60f32126c063049909c603c8270829b01840a6415180c205420a9c06102a5024603a8090811f01d4047414f80c2053a0c8c07703210e9e03283a6875301941d443a386f60e8a545c0471361262e031898a9513010406b806c8c0318041344a878aa216aa51dca3b00cd28260e5806102ca2822511c061039605a40a646039446180a52ac1bf00b60bd452a43a5804200bc1d24a85839e144c1024a838a26081a1d5c0650755186650e8618950313fc2808a5b888e130a30dc6550c35281e0668a5a8c670bcc50345fd8c3a18ca2dec0150b7a17f253fc07703aa29d23d0c7870f7e0c643d04a7d8396031253dc41914cd29e60a080fe8b9f011c4d144b18962265a053c5cf014d29de0748409018929d60748a7388160312538c05713e929be289849494db01c451c487d89ca21f2535c46b0a05293e52781e894bf0dc452f4a17942e029a4fcc28d13f11a2e0748a688c47188c317c68b0c5d29a603c829901890f2e03d83ca9433029c50c8138879f01ec1e74a6780c60a6c0624a63837e01bc5314a6585ea281a531c0f114c30bd451c45d38ba6029a52fc541077d297613982ae94a3056452845c98b92029a4fdc9fb047d296e0ae8a068ce31a44338857494b3015c01d8066944b05640658287140f015c2e386550bfa08f40078005140d171e02b85c70bbe289250bca170485181632a860494af01840ec847d029d18ae30e862a8b97172c0534a3b9476079a52ac0f1026d294e21e84df0969099e038826694a3015c06581b703ce04dc527ca1d0be129360ff851e8b7b19542de4a4b8b4e19f4348868e94931a74327c6910c9d19fe340867e8ba3174405349c58c961984351463d8d2218f2300c601138a0aba523c59709ca16ca346c68d0b4d1a6634d869913c9291620680c49487106427f4a418d12180251fc511092928f610a8537048917e633c85f8947717c42e1c6790b8528e602c80a7143204fa51bc0e70a32082a51ac60314460ac24cbc5750b4e265c3374a33945e16ca518c58513ca28be2d389970d311a4e34985a6945b1a2c3014a17942e17e2515c1f906d1176e02d85da945308cc13e45cd8b9a029a312c6790c49289e2fe86550c51176e10a823e8b730dc4237839e82df05744fa4043808605ba2dac059019a057405385c90b9a16d42dc85c10bb628960338003026d288e345860a944301ec20380c4943f2864053460f8c1e029a50ec6790bb5286e429855910a128662ed8a178cf21732307c5cf137e04da2dfc5bf0c1d175e34485d69407016401d80cb02b227d603380a713ea17022f3c66b0bcd17d650185f4942b06f409b406d80be01b2509c35b055d284634485f48bc71a2c2f14a0f814e178c34585ca9403029c50085d0941b079c505c0a713ea17ba504c0f3029917762ee866b0bf5281e09b8067140b175c501c6890b81280611e89ff8b7e17f24fec69d0ccf1a4433349fb8bfa029c2df85d093f3085411e49f7855e029c30489f58d1217224f9c58d0b6226464c885a293e308d417249ef89aa11824f6c223044a160a4f5c06b02f507860f0850a93d3052418349e78b1e168a4f2c58d0b65278e2a485aa8c231a4430849e18b360e7423849df8232277616482e693b707c408d81aa93b310fc24e89d789ae046c23146738ce615d231fc6810c7d275631d864d8d361932322c69b0c89274e195832d05a209c2309c6810c2507de26c808303ee06b24e8c2a104e1273e26a855107220f9a218c5a30a1219fc340865c885310a40588430939b161c21a8452843f087c10e832e93970cac1978079043a0a8c13849c98912121407f49c78bea271634486088c2f1a2430b49c38162030410249c180ca0e920b7c05f01be05bc03646278c4e26fe33585dc937b0b2417249bb816e02f401943a380ca103c1d149b9883203124dbc5770afa124a4dac1cf09f5109e1f984269367037c0e58169040926c606f805f02e601b24d7c1710955083605580b90411081e10680ad040d26b6205842e935702fc1044497853e15a2248c4970af212424d4c40b085e02b427f49a180f60dd44d049a7881213f60328373074913e627e80c109f126960e78515081613fa4d1c05f01c601b24d0c3df080e0f1a4cfc4090745267626c85aa93370ee42a584b31333169c32689978d361a32303c5a70c0e19b434a499589a216aa4c9c3b90971264633d898f8d361a624c6c443088a00ca4c5c221054209324c4c4df087a12ca2d1c5850b45) (ReplayFast.packedGroup 6 0x9400b84cf14c92e6e2be84669733018402f88c711970eb44654b9785ea19925cac06500c215f42bb84989687033414385c90c06170400180669677085434045db851a176a1f1c0bd01560f8c2164af58b3e2d0a532c4d1073116ee008839e8433009400b85510731085e10c82170b75255e2be8577092924a636281e30de9244631785f6921b0a4c53248cf919e255c0cc8910919f066c0ca890c8adf15cc2b784709177175c09b48b7887e135457a48b58b1a16ba458c1bd167522be45788b7115a065c45a48af915e22c40cc88ce915f066c0ca88ae9173019445c83b1076624a245cc06500be22ec1d688b89167018402f88b2918302f405c806500c2140446084fe92330194030843f092923ae02f88ea9183111c24a48b3923223040af815b11652306030891900be23040ab88b69233058c0b0815d12312e4e12285dd027d2c6e58d86588d830194031806112a20bcc4b746958b661a5435146a98d821aa25c8c4cd0b5524ee0318061058e0c1a46ac06100be24ec465815b11a924ee0b1815d12752e3e21a89e10a12191432c4ac583722b125c6c2870d0118ce0ae8632971715f42c0822a971308445c3c295047d2e164dd89c097070304058816b041528360dc835714192e061aa82b496ff12bc0c14b7d837a03c409f4b7b80b207142e84b7988920e0c2c1416582ca053a5bbc28d04892dd60e1813e96e7132c1e084f48d9f0e5c02785348d630c643fd46a98d521ac408586aa8d831b3c35d81090d811b3e08381050d9d2dc621f8b6f8b3e160a5b6c1490b3e2dae22384bd160a12625b4c1cd16492d9e2a189fd0b5d2d8619d8b6096cb16a45b1c1ad035601240494b618a9e01fc1eec6750c6a0f72247c59f091d12ce27084b296bf128457d4b5d809a02525adc4d5150d2d6603d8077099a13025abcb270a152d560ff836896a715d43218452969f01d403b8b4e96a3133c24d8aee969f134c0fc81ac969b10dc22a4ad780f601dc2648441098528be56b85448b6328bc2d84b4b84b60da225ac4e10969296e03d807714b52d260f98364968f01d403b84d303ea06b256fcadf0d252bfe57f8452968b01340494b43829210fc2308493092a105427e4b418a9a1564310869d166908a611382290b05196e4c484df0c9e196c285462380e20a142e843bf87f60dc41cf8623077d2cfe2898500967b0ffc1b88537073d2cee0788602825f0f241e784cb025d2ce603983fd0b912cde14981c70b992cd62ca85b09667105c1d44b31881210b234cc6990cf52cae0308b2a965f111c5674b2d964a031403b832e87ab0f541e988fc9493292425a4b2b80ca1242594c0e701b2240a493c2870516249a593c65f0b4d2c9603c82a30189286607780f111dd180e02c8a18855f0a14157860304cd09a6142821304e609a2591c1d101f2054a590c479082a0ea2582c40f1609287e0db8a1f02792c7e2a2833d04ca0ca213dc27b01b6024a58ec34505960ca258ccb1906d12c6e4c785ae96332a7428f4b1783fe2c3a58ac43508a92c4e21a8a4708aa18fc34f4b1183e62c3e15d8368961b133c2d54b0b899e1182097c447097d04a6097801b02512c262728435139a2c2428445eb8bd6196a584c597075a11c2583c44108c12c161bd89c09607154c2d54b0181ba024a57fc6430b4d2bf6270850a95f71324220846295f30b241974af78882119a57ac39108cd2bce2cf849895e310fc2324aef887e118a576c3910a692bae2cf814906092ba626985aa95cf07e41b24ae58cb61422571c59f0292127424944b789c212da33fc65d0cfe168a570c4370ca22b7e31f845495bb16342d14239847226f256dc4cb150d2b660908466956f14ac55b4ad78caa1a32525ca4b0b452b5610e827095a70aec1b1436783ba0d9a568c4cd159f063425f44b9886e12e2566c05b0c5218944ff85cd001608fa565c07307fe1722564c4cb098519be32b866e958f073c0738a728c4f016423785b90c4e04fa562c28906b20d0a561c28906b21744560c61b06852afe26981b0957b010404844f589ea111c25e4abb816202bc2b34ab985e204da55bc52900652ad622384c709de12f2501c2730426280a500c06f00b60a4c0df8a0086ff135c2d5437d86fe0df42c14ab385ea29542ee823c95630ddc1cc4aaf887e1182556c21114b217d411e4aab882e2702554c4d9150d2a9e1798136954b0bcc4fc4aa385de27e253ec06114f92a860df8180953f0d240624a9d853a076c53a49b983b626e2172c127025e03dc1724a9b81e6054a54cc14f005e0eaa54bc01b00d926e615589b8952b0bcc50a85dd04852a4e1798a14952312241d54a8f86e629de23c83aa94c711bc09f4a5f855615a251ec373075528d620b84fc944b075c50bc0f30299280e1428a3504d127ee4fc85dd142918060388273042618021bcc16100cd0dde1bc83770b051a6e0338a0514291a5e51785ae8d2b197c2844691886e0e1c229468f808a01b2344c5f913f10c260ac8a1486030c042bd83088c030a14300468180b627ea33cc05b142d19de0db8a028ce701cc52f466d8526298a335c05d147916e61fe85b88cd3019453b4665836e2892033c05700cd06060378180847b016c11e426980e209a20c1c06f03050ef603983bc873f01741cf424180b60902122c05b048908fe02d823e8487016c121413f80b2)) (q (ReplayFast.packedGroup 6 0x27f451984e110f9092e125816687b32c741ec83cb182e0f322a1c311105d0f661c8855117f6305458e8189108e02bc061826f079e0e042178ad884971f0c1db83370b12153433a86630a86226a113c345163a167c5e34167844e0edc44f816704950d362728508849716241a688350f921dfc433807f0b4e18dc21083d882cf2b6c1138167076e227c5f78876844f059c1258083899a2f0411385510105092e0b383b7113e2aa441a85890f920cdc43b8bf11129059e0b388a683c313940f041678f4e2ef42648c0f0b12059c44f824b070a219c3e4877f08422d82125c24b0f4d20d6433854f0f91092e264844108c2119c18c83110636092a388c34506c9092e42988350eae0d140b8836482cf01ec1e184c908820e4423084670aa20c64188831b0e2220d44298757163a04740b38847049600ca3d3c7a7114d2d6e0bf8c148f4f1e9c5ad83cb079a030c0188271163a307618888348f4f0c64429476186620cdc3d3434d86720cdc3b0424b84960d3418047a5866e1e923d1c3370f45306e0d083649823046c254433f8b320cfa442c331066e1eaa427cc11109d1f6e27484e111091cb618e872c867f0cfc519478b8fba0ccc3c547898f120ccc3ed43ef87260fba56cc4d500f62b64019837507de06942334c19865e0cac15182708e670c64188831b0e652fe6210850897bf0b2c5b84a4b8b0a292a570c33d06591f3e18a87ce913b150c44e49fd8ab2150c4fe8b34908f211c1384783818a09c41a483288ecf152c2a189fd13311d6e3c1875b06661d9a3afc33106720cdc3af49899312168a423c52b17bd14f62c3853d0f420cdc2a686750632198c42349998ab216542d748478a86211a3ccc43715fd1e5e18887988aeb0c443cb453d886e16342c38beb09c22b844cc865305b21a8c29e85749333161c5f58bf91331305e061803104e12f86237890697b713942d74b098d06195c29c48238a4615645f0464b8622208a1f0c1e50a1d0e5632f864b0c862c22041c4cb181e0f040c68bc1097e15f42c089cb065614d415183e1072a09c40d6808300462da257fc58715fd07c658e8345178d020e04181ad03e206ba2b9c57305c12f1e4e88bba90330c4440c479586221e525e2c1ff0a352f062668bc0977f19d43318542965f0c443c945438a4615642a14acf8a9a152c3c2478386760cd43c14227978a2f1c5df89d100f62b3c0c68b2f035a030c06083c5137612fc0d789d3044e15e4095816503e62f6a60ac2cb068a0caa5e2c02d005e2f12609c07f0b4e18dc1ed4c11861a20c2607c44f031e12fa606c34506c50dee1bd840f0791302e26a83df080e11842218441079d123e2478490931319f43278988981302c41e74c0783c625825f2c11500651dd61e7840707dd19fe33f850a8ed71dd43b54ad989aa0e4c56c4bcf979e2f94602c6f506221b82601c5850b121b7239dc31906361cea600c31b06321d025fdc02517f52ffe15d828097fb08cc29a47d18fa21f6a0f8c1f102552fee05e83ce97f310dc5f58bf30ca11da63b483350fb9214618c885097ef0c140e880f903212fd618c883c8ae715cc22a47d186261f425f9c63f05ba11525f7c89517de2b865708bea97e326645f5434f869e0c125f7c77f021621da5f6c55910192fae21b84b297d300cc16989d58896160a25cc43713aa12e25f3c4b313ab27542294a9b953605ea15fc2bf05012f9618c8be3861a1bb25e6cbcd0d992f861ce85388a7b14f42d74bdf843a14d25eec6430d0a2b725edc30706a11fe652387f897b31e04085887a97af16142c387f2943f016450f473d8e7a0e7439f4bd583c6143a5e9c6210cfa2b723bac33906621dd23b5c76b066a1f7a35fc6bf0d9a0cd435d46bf86720cc435f40f581ea04b25e8c1e310a91c9e3f087d306262042371c10b0df60c4437147258e621c9c1898724979f1b3436e8bcd86261b2a5c0c28917012f2e06a82b4966f016c59b4af5893a2bd2509c0d11425189e0e2862695670a4c5594a07850e281a5bfc1c116fd2cc60748b30967f073c59f4ab983862ae2339c3fb0ce519ae148866a8b7301742dc4bc3899a2f0a5dec4c917790dbe1f9836e923b075448e4ba383aa2e8a57dcb5115f505960e5816497930aa41264b2f899a2cba5dfcbbf178e024a567c3cb07920e045674bc7803a007c5e2c27101860f225e1c18d09812f060c684bf0b020cba5dfc0af016209c401883c8951f10545474bbd831a0f4a5ddc2cb0605123e2478a088beb0c04376437985e60574077803906f204dc0508097048617d403343798072177c4df89ff0b8a090c04c8378977316041834bb785920caa54dc151153605f25dac413054a15925d9c21104792dde10a8b769763013c0964baf899e118a13cc32f04f2272a55ec211052608f24c8c0d715790f4e22084be877716344c885ae86df0dbc1e983ba93a308844e84bad85260bbc33c4bab82c6032c033491d882212ec27f456380f6018417f82f913da160c1c180328ac315840618562917f22fc0ae891c9753011c0364b878a6e2e1a5d3c4d903612e660308b99075e0ec44a54b8d886e114a593c2111719143e593850e974b144425684fa974712ec0c84ba1836e03443014b9f8da20e7436a4afb80c2019424880bd01722bec27f4b9d838a04e62378138817702ec055855305850c2e2cf830a94cb) (q (ReplayFast.packedGroup 6 0x1c3438585471122228432a82c5070e16644cd899707720f6c22b81c10a4e149401f81030302179c00a44b98b12169c321831110361a44414447b88f612e4410831110dd12e625c863f066e1e543dc463f8b1218fc43c879f10b118fe2c4881906221e7c41244b98972153c2a587b48973215c2a687ac88f7192c439430b822a0c2c554853d09722f5c3a9863f0f5e11ea31fcbd70ea618fc32884b502fe30543a1878507722faa31fcbd70ea618fc5c687af070e1e123a9c7250596169c31086430ca619f43c4875310091e263928437096a1e6422a817f070a04042a489cb183214d400e85a907c11d4e4f387fe8e4b2b3c3f4878c89731f9c3fe88070e0a0ee41c3879909722d6c3c4453d822a1fc2185caa90a7a0c2a32ac8630a8e22444c988a086171ebc08a87b70c9a162416588850b4e190c32a872513a20c2c60c801d006209bc1cc88470b52226421b83e1020211521f0c1ab035e0364049430b8b4e194c32182cb02fe0c9c25a885f109610841c383e1139a1d4c440814906151c9632685890b4e194c165832f065205fc19e84b50e49195632685890d1a1954431889111420ee444e47b78c9a1624437887310f21ee442c83370f3d14f629e87af963a274460a8189030a0d145dd83010b3e2d240a747a1886e264a3bfc56d15fd12d621b84b48e0b1c142a5854d0f5d1c16430854f0f8114f655481150f6e0c643d887d9066e1c143b0853d0efe1e823ecc58917a51ede18c88408f4f22143f183330f211e0e43b854d0f6d1cde295822f0a691c962c488970f7e224c19b8b408a9315fc2958c188a8f224421b887288af115c439452f8e6e1c92174c7a30651059e0d58b2302ed048603b8029183104563c181150242135c2208bbd031a130c20885468243059c08a839110220e3c1e682e913b2135c2d5852f17be0482174c42909f2202417485488f0f138440047858f0a0ccc3ea447b8f0e0ccc3ec427188c23044233411582ce135c08a844115ae2ef40c6846108ce130c138811b02461044280847b04963064165812110211e0e164812305cd15263f58803101e0ee43d342e989ca13843fa411582ce135c174843f13b2119c0918811022a04863c1872e822b10fc165859f17be092c08a80771831045626b843f08ce048408a852b0a5215244dd80b909fe2e523a1c78d06661f7a174c4d705d2046c3f287428f070c543e9474385d2046c26b881702ce0ba4091874302fe0cac19e87828fcb160440b479f87720f2a3c1c81110122b7433d898f148e1fea3a1c2e90b0210cc0b38123155220443a18add10121e7c19e8c1b06551d0e0b38aa905d2048c219881285d3135c23484a909ae119c22185810e862aa427c84290b560ba40f981b1079a1e0a3cfc67b131e19f432787f90f3e291c3fa479f94a6264c3f247838ac20e9c20d836506d20d1c13d80db003a005c3c142e989ae2aa423385810f3e16ac0bf843302ce14c417488139026204240bc4a908c1204e2c28add0cfa193c40b8813159e1fa62a787e8902f193c310881306661f7c3ea89930fb1204e3c6878513261e1a196c32b065a01e43d147c380ee01e419647a385a20b4c019474380ee01d40d747378e860d4c399830d062e1cda3a1c7330e86205a3cfc11b09ae06bc60c89db003a024a3bfc3b90f3d1d0e18787428eeb1dd41f6470586621e8a0b3c1670882135c0c684c3177a10442a38ad704e21404230847b0496306416589d90e0a1d6418788368e6b1bb418786b88e0b306416583110ab70c6c39a45478722108e1ba83c884970b44295858282cf059c2ad87c30efe151c3d8824b08462262125c7b104961c143e4c3370f991dfe2ad81670f86227c3d8877f112e1f2c19b87048f8726a44e747b1906a152c2a687b0869b0d342d3477f8326225418c858d0b1213843e483370d1a169c5198b57131e197c188831b037222d4284829701a60d0c0f386170bdd1d5e2918559163e2cd22adc55b09ae278a3a8c8a70a9a1f32326c64d0a9615343d9464d8f96153c434455b8c9a156c44c434d8cbe0d32326c55b0a8e059c38283370c9a1f0c26b8a868e0b13842c485a70cbe1c1445383cb077221aa382c9cf083a14222adc4d713c6156a381c54d0f39156e2a38aa90eae108e21183370f79108e44a85890326217438187050d1a169c4c7865f0ea221fc2728a47116a142c28482970ab60c6c2118a0c8ea3276418d87508eaf1dfc125c757066e1ec41dc824a8f8713843d883b908521e9e21089808eff19343abc4e10b121a344c78757079626641dc88648eaf13842c4868d14620cf418d898f116a1dfc1b281f30ead1dfe18c8a1a8ecf0c44415464d866e1f222b8c3451775152626b857d0a5614a45f284668a8f228c25b8311063620bc3aa8345169112de18c884c87b3213c188831910250e0620b83aa82cf01ec0b38411123a13fc138c0bf03b6274a0b3c2d502cd092e27087b10ece1f1a0b3c27104962ef40b383810f7e1e841ec857487032ef426b83b70f9a0e041ec84b386221e721c0c5890f5216ac1988549079509c60b3824b04e22ef42a683370b120edc1c083cb8d1a193433a866309c212dc259817f0ae215b42a38a3307070994570438190560c4444c4271977a0b2c2a6833709ae16241db85ab0aa20f2c1e680c300620e041c182710b062f7c194858b067a) (ReplayFast.packedGroup 6 0x8400b81a503260ce4092817b03ba06742f5850a834b018c4b8806512fe1ff422084c9097e06944eb86c2834b01844a98021002e04940d081a512c2245c0ac81b7006e0c6451d40ef81de1b420b8c70909ca043e368870101df0c643df86ee80731b8423585a106261f940f184a30b5e168418987e50dc202f423580b90a021bd4384806500c2017c01c895d03ca24a440b86b88073114403187e500ca02f4370846b017214042d7896f00c2254402f88e70b420c4c0f185790156082c104817102aa064c49781f7007203bc087830115a2175419e87070bae2a4c1ee45af86261f9c37041e3817a11ac05c85010e121bd42bc80ab00ca018c3fa897f12e21bec2d786a30cbe078c36289d70d72082c38646e186261b823f2c313100e1b862d086f50dba1c042cf8be28627168437086cd06261c243f284e50ddd1f962cf8c048dc30c6418987090b422f342cf84e50da10c4e2d0806300c21b8418c83130fa3206c36546e180c60184366831110361b82258c31b096116863e888050fca1684409c8191025206e1808819867a0afa40bc11b02e9204e03180610601202e188831b0d5920163e88805100f13943844805900a1f943dfc06300c20c443df86e48dcf0c4437348058e121f4436884e5017a02e428087e500c6018415f8801867a1f8c18086ca8fff057435547fd8a6e0eea239c7e313ca0bcc23947f985e225923fac06500c625c44bf85af072a1a8a2d7c58b0b5e14dc38746fd8e12139427086fc8d67139435947e58fa21f923f4c4e50e011f9605e80b90a021c2438087e50fcf0e7438747e589ca018c03086c10f7e1bb23f1c06300c20bc417789428fbf07cc0bd47d18fa21c5a3ecc10b08b11f4636b859f0f9f0c4437447cb8b3e24ea3e4c23504c51f1626484bc858f0b1c4f847c180c601843dfc345060116f610885bd15791ee61458bca8ebf0bcc503475b8ebe1d6a3dbc55115d91ed62648b0682cb03cc0b2460f80b2183a1f5c1b915850fa61f585a907d11eb61778abc8f3f0a242e885bf17011e6e29b8b3d144e090a3ccc06f1161039e0738a448f2f12845d7479589422f120f1c1e30a151a66453854b10d50afe34c8adc8103020415f479380ea01ec1f6478d82961e2624a8643092518fe2ce863e8f0f050418345438af215ec07f40d78f4600cc088818908961e1a049c0d701250f661ec87d089eb133427a44ff8a5608bc123822a8207133408143998b1a13fa012c017004a0e6227ac543098613d40ea80c48207296c08180328f0f050c07f47858596115a185c59f06151d8608d8b5e8ea70e3c22184668e8701dc03c832e80ab045c02a466180f61982399c44716dd1c360f289608e1707440a74157917e05840ab88cc8e0b074407c814c8cc30dd40194655879a14a41ba85348ca715f429a4121815a0482328c58917ad13fe2cb84fe8c9723045954643882a2702320c3c307cd040e266844f0316190408184c28c8313342a184bf0792062c4dd4187830e12fa31fc59f13a91676166859c8c6f07640bd4635890611dc2c1462d828605d22cec2cf00651666205842a8aeb016c5a14549887a13a44f0454782920c022a2c2871559150e26684bc8a7f0d1c54f43c18782210229ec94b118e0ec44a4452f8e6614bc18e87ce8a4f2ba400a45258ec21d0a27fc595111113c605780ad06a1139e0fa851e89830dcc1d344b9886e10d443f43c186321fc20fbc4b90db9048605885028047048400a818d183207dc01180c5078213c45e144b997c61bd2259c5230a8912c618e86cc88e72714239447b862a1cba22bc59f13d110e6427880a87c3164c36543dd8b2e10f42748a490b6502260448ba687b70b142ce866087af05fc0d542d385a630621e5cb1b0a150ed627084e510fd0cfe322868c822b0df41d5407d8926125420a84fe802b01f400a818d0229005600a82c9859227c2185c4490b05045616489cb1379020e1c38afe80fb0c2c08a80151552020c03e84dd0fd60cfc351865f17f10cfe407899910190c2e40480839552045400a807d09ba020c3e485890f620436310869d114e26644524083822a00540c6808300fa137460a8aa9021a0c2c19b84b2861706342c487b1099a2d5c0ee81ab035a012404980db06d1043600a818d010630542a140838b12020c442810d1552045400a807d10aa1374326830b067e20da185c11510f6063426e864d0a921334165832b18320cf400e83e102022c4c519888d0b16111c2c1410d8106228a081c4110791020e55487b106321f6419b87a880fb063426680830981005600a8aa91012040c40187250fd610dc1c3842100fa2e341dc863d0f0e2b92081c53d002b0c2c554801480fb0e1c210845307ae18d43204015822a11ec00a807d066e040c3df87cb0f6610dc1dc838717cd040e19b8575020610dc2708bf30cba2fe2081c337165d01f62c48193007e19342d3862d0c6e190c32f8103105a225c3df885f070e10841ca8aff08b2143c1ee850907ae10e4084810d03ba01f41fe84e7061a212c51d81e706ca0ed42f8833d0c4a2d041cf41038b121a344c785a70ca612d408183870f31040e2c48869103e0f2c2cc84e1058a12c429f85ae807f1f64188803f0a9e152c3cd403f903a15343c94015822a11ec0c98705002a0cdc3cb87c4802b16242d386370c86194c25c883110c6)))) (q (q (ReplayFast.packedGroup 6 0xad240fc28707ea017406a80b10832104c483890100e60d0447881bb0a0e17242f783ad11fa2ea40aa835b03d116ee3f288ec8aaf0d0459444a582a623b2087c401021e241a159c341120504ee2ab84a5103e23b413088f9056605543f4828b080614dc17982430bf617fc4df862b0b7604ea159c82113460aca410c0df175223f4252804511e61fa4314c36d0a6e18a44ff8b88903f242425280df02d22ea447e83411206097c4d188f30036098412c8a2311f223d449382ed06da289c5d944a588d6129440f88ec894b11bc252890704c2102c47c82b38566240a40fc1cb02d2053c00d89a312060acc40bc26111f11fa612c88f4894b11ac06f846f120a241c0b98a8b0a262a144da84a509ae2bda305c0df00be29f406288ed039e2f821a0c3b1075a22b44828a8b11f90ace3f487f4856309cc15842698a820a14038826904e628b430585cb06820aca340c817115a0d6c47c881f11de01bc340821104b623ca40fc819103b0c9c47b481980e22cea40bc05b102d1f7e0d981bb036e241c3ef88ec902f058c35982ef11f620042e486810b8200145d5481380e201cc47b8901080e2c92359c2430cf2284400086b2900f0ec412f88ac821f0fec1fa8901120601ec087480587be23f2400c07100de1ffe47b87fd864e23ba3fcc75f11d903be0ee81b7036a23b44778ba701dd1fd61d888ac8fd30a2c06a825904be23d4479853717120eb42fc88fd120a183454582b506b623c23f1c1d70fc605443f3c47d12091f8e3f188ad0fcb05b448247e383ae0ec448289030fbf11f43eac40b0f83144428047bf890224121b6c53706da100c1cf479389121de62d689068e5329bc24c45838b0623841d8897a8b070eb41d788e8890f1ca4243831b062e20ea243c7d5063a1fb223fc47f08ea160a242c485090e27b23a3c8d702ba24f20c3c4cd030d136626c83e68e73058c0ae89388e531d1c39483190e711c360ac813c8e1701440964707866a2f52197c32f03a60ca2238c55109aa0e443c9433f867e11c232cc2bb0cb1114646784508dfb140426384c28deb0b2c3a146ef80f201dc57c46e582b6234a370c4d507222e6c3db46cd8aaa2672196c033031e0cb206dc27f01b60242118c52b04621eda361c33b0c411b0628381bb03d11ad625d89b48a3707e428d46b38b82019a084c77902121dba350c2bd05011a5623c83a28cdf09b4197465b8092025232cc2330aa60a0231fc4d5072211822fac63f0065137e2d481ac886310fc2cf81490929024e2c884df0861010602080928bd710fc57145d596a2133c24d805108c116be0a481788b43135c233447380f20a94073446d88120ea20cdc1d90a0506660cd8199032a243a0cdc90b03362552228c8ff124a065c490443d82b6058c466437987be0de2211c4ad03210d9e19e836687a712840be4379880e108a1a5c2fb06c10abe1098273055d0c4e0db8a4f026d085e038828504e627da106c2f30ff1082e07c870a84130034009868083ef2a2413141e5829205ea0f1cbdd08a906962c0857b092506863378538833b0d2c1b041718cae1a820abc1f306c1014e0298660821f038c02f81db14e503c603c82a1018903be07c8ba281930714531403789920f4a001c037000602f405c85010e12032427280ef00c6018440040ef89ca0afa064c70906221ba42728812806f03bc001c701000600dc0aa84a881330c3c3764037800602f405c850100721c2403180610132201c06480370dd903262cb810100be1b0406486fb08ba1f8c34a83b1075a238a064c7e31625026635c80bd01721404384806300c2017c0ba81dd0fd2142c32c898f148e0cf43f185f4806f0b2c1834003817a02e4280870900c2017c0018179006e055c35c403780c2017c0bc806500c6055c35988eb12fe25c44a989350ffa0de2001c0bd017214043848021002e000c096812b01321394475806112a6018c4b8815500be05ec17981a1034e256c48b80c9006e1a6a04cc021002e000c095812d0da2018402f870106321f7c37740038072000c368870100c60c6418886ef0ae21b92001c10f0dfa02f405c8501007202ac031806100be23ac00180990d72046c0bd820901e225c417985710dd903c60308952813305744a9400391d6165c05c806500c60184010801712fe25c44a987fd08da11cc0018193024a06440aa895b142a177c4ff8a9504820264002869a8007165c031897100c2254c032897f08da11cc0b88c030172008400b8003024a06440aa895b037a03c450a85d90bc60602001c59700c625c4030895300ca25fc236847311d6046c0ce8159036e0c645288003147506762cb870900c625c4030895300ca25fc236847311d625840d081a712b6245c064819d06361ad20cec5970cb6142c1fd8659131e085c50085b282e323ac2cb806300c21b74369843d12e2254c23986cb02e21aec08d87fe82e31c2405c80210326064460a81e2821f1c2405e80b90a02019403180610882132425f8171021e165c475819d0dba25fc4b8895308da11cc36581a50d761f040f1c20d180e1b320d2c06112a6275c0d081e30d5506764758441099212fc3848061033a069436289d70342254c35c81e382b225820d2c021002e064c092806300c225c44a980b90156018402f82f302f61bb43e08208833b23ac22084c9097e05fc080806100be) (ReplayFast.packedGroup 6 0x304056829306de23b40e881d9039623bc48388f100de032c18f83570c7217bc3404639827223d402d81b30c711a060f48505085d18e62e485e9880205cc47f431f863e0dbe1b7813911ea0bd414981b30c7217a447880cb0c6518e62ef89ff027223d417a81b3121a2af406688f30643097447c428f839a075c478815911d905ce1fe8172827304e414788f101aa072c19088ac851f0a3c305c25911590a3e0b18139827217c2139c0c1015a10ba09cc13904ab0344066821b91e20354456413982720d6c1aa88f1039a23ea09cc2550bae086c30685c30c1622b412888f3027209cc47f413981aa0ab40d9813911f60d8431c828f120d18e60ec81d511da286455c428f80ba10043cf89050d5e05a40b688ec84e70a3c06080bf049a00c44e0421b851e086c479898b11ee0a1452e421b84362f2430a8908827306cc0eb81d303b623b450c8139120d095614785c10c12182c45680d504aa094447888f911e6262c47b828504e6284a30ac28b0569182e12b825311f223cc0668a58851f094c479828f0be3095c47c45e9839607244768a1511dd0a3e12c88ad00760bb40d980cd00ce170430b85d7051e171c47d428f839a075c0e988f1051e23b22e3c35505120d0a2d6c3a911fd138e0ae88ac88e7056c478436f82c623c40e5832182ba23b218fc8ed03960c260b188f085b7100c20283ff11fe241c34a8900852f0bc447d428f861223ba120c285051e23e20f3c0cf02c61b0209ec3b111fd038606a88f102b6017c09e85371212208448081e701c223e4143835b176611cc2fd41e7882601ec15580c503a623bc4fd8bb511ed04f610880d511e2034c0ad81b700be09042fd89bf08e604f409b868106b611bc50c829511f2241c03b890901c226e20b4c36f1206017406a88f1036e056c1fa80d3084e23d4178835708e6138c2ef8a1d0c3618542f88321063e07a40f382db0a0e0a5c03780a7051205a214bc19f0bd2263c1a182971169138e06a88f1036e017409e813708de002450c8907014e01dc0ea8289052e23e448480e114f511ce06a88f101a6056c0db89bf0be604f409b81e708de03b450c8193120e2e8c4108900884f0bc41088293047a17ec2fc89bf0b9a0f56004813686df0bc406a88f102b606dc12c88f504220a4c11e8ab30bf623bc4df813d08d611bc48381d50fa9099e17888ec82d3095447c413b8a2a140206fc5ad1211035606a88ff0276099c47d40d58fd203544848aab003e26c448240d581aa23ec13088f905de05a447680df120905a612f88f301aa23ec3d685f90c1a098447c83550f72240c20481cb02d21e4c54c426784b20dbc47a413b8276242412c88f504c223e4133840d103e240a06ac0d504cd05ce582890081bf070c144835501be22b4066815d1582171a06fc0df02e6211c0368907003e16b4555890886df097c47987ad0bf626fc2fb8a2d04c223e41778293042204ec484836f11ee01e415283d5018207240e5860b10c623ba1eac2a500f2037c02f84731206207c062436f84be21bc479426781be097c47982110476017c5b488f7051a098447c889104e608f42fb8a2d04cd03563f4840f081210541f8805f01be07344498909102e0a5412f88f3042208ec02d890100e6241c48180d5112e23f41ea8891047a17dc2ff85f90c5e18e42e6836f09c6109a44bc8f3042208ec06f8ba902d22244476823d13fe2dea449c2ab1556105c01580c491230bb406f88f505e623b45118169152d201e48485ad0e1909160e1805905ea002c2e68a390bf2003c122400b8012002c5c942b181aa0a0c15382a311ea23dc40388f30bb6271c158488185060a6c14e88f511f6085417a887f848a17745be470d920e11e44824677836e06e4242c8ed05f623ea1f9c8351209084e109828d047d0a3e07088ad0076039447880e91206031c05781b702b221fc47a828f07e60fd4242890111fe09341d182ed08d6019c502870c851f031c07088ad01ca23c443f88f502b206dc01d8071016202bc44488ff1102093417680670cee170414785d711f604f417b82fd08d60452444c0e1115a03a4442c3b11205220601880b1138112161f983f507ee240447f8907090a0e8a43fc1b7051a18ca43ec15502b221e60a688ec90e70a14437c27304cd1296235846f094921a655d89b890cf175c4c582ed05f623b40ae813c90c72df447646fd8dfa140a430c63311e9217e02f80e10189215e1d88903105f14444824375920e1a2c02b80c70762240c59480e911e20dd447c81bb120201cc59c8857050e20bc47d437581620ebc1d888fd12060dd41ef83c890b303a43e0890290af06e414485c8909f05540638a5910752136038828f0b991a2e48287e5115a0fc40a4868b12060fd447f884b947a1f061d988fc8d170fc40a4814508da23fc20087c1120d0dde143828d11f21a2c47b403580c6296403388f3006a086c01e803306ee23f2423ca8b11fa144c59088ff01be26b41d68902904301741f9807301a62094482890704c223e441488350b92208241dc53311e520d60d981b7036a23b4477816d08fa03e40a74831920a05b452b482f85f623d2416cbb31057097c4794821964223fc1a0882111e12096039826111f220a41a088f101a60fd402e81bb0b922092414c2870fd120961a088f104c223e406988218c12096447a835b050e)) (q (ReplayFast.packedGroup 6 0x336244899e801b033447f800d07490336066890104b6242401380210182003406280c7029623ec07388f501f223bc07e809d005e14dc201855711e206d40d48282819b096c48483ff004e0084060800d018a031c07388f500b603e4477806f01f6027407681df11fe03444e480cd120d034612d890907fe0edc01380210182003406280c701ce23d407c88ef01fa027407680d10dfa241a0efc25b1212039c47a853703bd096e006814b14be23ea0efc0270042030400680c5018e052c47d80e711ea03e4477809d01da0fec0688907035206d40e8c55711e106a6037867905da1f8a068c05b00de03360e080a70bce2dfa006c31f029623ec07380f901fa030406982231206102c20384c5001a22b406680cb11f223c41af81d11209003647780d31206101c480840b120e12bc48480d50352035447880d111f223d40698903081223fc29b877d03be096c3a7800d11e50c7e07c88ef063e07040da890711e2105420582b311fd0c7e00d831f081e101c47f890301620ec445687e500d90c7e07c88ef00de02741f880e711ea016c05385e70162052c47d80ed003624045bf8907082a102c47f8903076222b43f1814100d90c4e0c183fb051f12b41e7890085070f3c1e484cb097d04be0978380844b12241c042238042009c06080c701a603142068902837f23fc29b8bac829703e419e80fb0655039e11182fb11f6008401380c101ce031c06980c51206103420587791211039e11288ff00ba03e4477822305f623ec0df82ed00de0274073890307ea174430d814b06ae0d04478414b837e02741a140e781f223bc11182ed05f623ec11288ff050624240a0814b0042009c06080e7081a23c4062835701d2038c1a588ad02c61cf2141c05d037e01bc04e8021004e030420185d10c3609e44818283018a2ca407488f1158a23e2141c90308161de213cc2590fe9089611182fb11f6052c01783810756242420a8778844700b4126409f84a623ca04ec09d013e242414585f0813f027c20684170832104c48188ff120e2404108c3b10449027e141856a813b0a0c47a82951212159c47a82951212104c480841711fe0dc420c89070042088c481828d11ee0a1c47c829311f6027c04e80ed005e006c01387a3064e23bc5bf85e504f223cc10885b70076089641288ac84470a5448480c1081a0dda097c413025d086e0aa814e806300c4111822508fe2412018c031074d079e14a846f0a6e21fa0ecc8f1036e2ae409b88fb05da13c20eac1c300b2034c2e080090b920a4c14485f111e9074e01d8011849e23ca006c8f5042223fc5c385fb0bfe27fc4df862b001a0044483846f0b75004647a88ff04222e1c2fd89bf0bf2100c14a815500b6035447881b31206034c482816d106a23b42e682f307a9003620182950a6e016c06a88f1073e003400881d3120e06cc48180d307e617420e9c155173a16ea0e8c16b146d073e1a980d306be23c40dd8a0b03cd073612b88f48367102c07189050a2210ba0b4c5f90c1a0ad209ccb21120903864ff8b76818306cc09c88f5051e240c06981cd115a035447881cf120e07640ed81d511da23ec4778a1905260bd403780c10c1e107c0b440c1839e241c0e688ad01c223fc06080ad02aa01b4482801f14ed073e0e688ad01c223fc06080ad039e0554036801f1381073e1478903039a22b406a88f10a0e0fdc069813911ea016c0d981cf11da075c0e888fb11de0a4c03780a70be60d5c0f441cf851e240c1fb81cd115a035447880d301c223fc09c88f50182073c0e988fb05260bd41d48b0508d624040398a1e839f04e447a81cd115a23bc147890301aa23c428383f701c223fc0d980c11526178430e83a9160a11ac48084af09d90736147890301c223fc06081c9876613f447e416986ae0c4a069c0cf01a6086a070c28f12061fd4147890301c223b4056890502da01b402383ad11f90386147890307ea04e447a805b0366072447880d301c211bc48381db03aa23ec4778a1905260bd403785cd0c1e17e40aa8159115a04e447a80ad0d1e2af447940e1851e240c0e488f101a60fd40b488fb03a623bc070815b0f31038609c88f5050e23e40b488fb051e240c1fa83b1115a04e447a825b11e60bcc0704169851e240c1d888ad120a097c0b488f283930a3c48183f5027223d406a81c9039e073445688ef120e23ec067846f0cd90a3e14788ad01aa23c409c88f504c223e414380d1051e22b412f88f301aa23c409c88f5063e056c47681d703a207641b788fb11de241c2fc806f0bd22cda18fc13911ea18e448385e9064201bc00488ef03a2074c47688fb063e0bd42e246398c720764476463983aa23bc0ed88fb027223d417a8a550b8b177409c88f5051e20b44564321851e22b412f88f3027223d402d81b3014e17444df89ff06de0c84476436f827223d40eb88fb05de2eca190c28f115a097c479813911ea016c0d9831f1432074c21388fa863f04e447a81b3154d0a3e09c88f5063e23ec0eb81d3051e23b44778321137e2a4a190c31f11f6076c483828f03a6073447880cb06de23fc0b988ef00de04e447a805b0366171452c88f3014e04e447a828706410dbe18f88fb03a623bc03781cd11e2032c0ed890703ae23b450c828f027223d40d9840108de2e742ba89bf11f2171452c825d11e50c7e09c88f50366) (q (ReplayFast.packedGroup 6 0xa8447b8071013a0a6c47c8255001a23b402c82a711f6070c2e985fd05522424061800b120e029c477801b11fe060423589050a2604bc4da8901095a19ca0c0c0d5115a037c14d88f904aa003447682a711f6070c15088f700e202bc0058907014e23bc00d88ff013a03b43018155120a2a141d8818b134a240a06fc60b003623fc1d880de8287106459f412f88221ad206fc00b120e032405388ef001a23b404e8021004e03044818ac7081623c406281b701c622b40ac80df08d6241428884fb097624040398a7101f700f401d883b11f9037e0058907014e23bc00d88ff001a23b404e80ed0c0601cc1d7890111fa12ec4d040c98042009c06080c701a6031420589028017032406f82ed005a002c47a80e7854e093206fc00b11ea032400688ed038a006c47f846f014e23bc04e80ed030228e4038881c8193002c47a818111f6006c47f80ed001a23b407381c508de027451c814b01bd002e0a1812f11f2006c47f819b121214dc064800d11da0714237809d01da064c0058a388193006c47f800d11da03b414c829d11ee23ec17a80fb0191066e09788f9001a23b40e2801b11fe11bc05388ef013a03b4060829f0446052c3018a390336055417a88f111f60d7c07281890405052e05388ef005e01cc0a58900833704bc47c829f0446003447681c5003623fc237809d01da06f2097c00d11da071400d88ff08de02740768255025e22b406a88f1033606f60ad8602833701c40cd88f6835314dc066419b814e23bc00d88ff001a23b4076832711f60bd406481518c322b12097c255025d052e209818f079d04be00688ed013a043e0e28632819b2b34104839e814f03340978909014e23d400688ed037a027401380c1053e088c087885f0c6622b2087c12f1212006c47f84130832103448089070422240a066c00d11da029c47a82f311f2033405388f5003623fc00688ed0042009c060814b11f605441f883f5021e031459488ad0cca23c20a8c8f9029623ec12a812f1212003447681bd00de006c47f809d01da00840138a3908de21a4483414b819a095405388f502a2006c47f800d11da008401380c107e20fd4062890301c62ca44568b9711e1033612a812f1212029c47a800d02fe150c47681bd003623fc04e80ed0182030c15582a511f623dc17a80cd0296060c20083f5095a241c48185031486112c51f412f814e23d400688ed037a006c47f809d0a6e100c0d481bf11f209540cd82f5025e23ea0dfc1a90186006c47f80a711ea14dc00688ed037a03b40608299053a23dc47d821511020bd40f3846b0cd6066c48389050bee034c2f18903174a060a0d4c01b11fe029c47a8537001a23b40d482f3032506a600688ed014e23d4179819b803623fc201800d11da06f404e806f014e23d429b86788327006c47f800d11da03b401080270182031c06980c51206102c20389070c4e2402053c0a7030309542f840a782fe060400688ed014e0a84153829b11ee23ec47c82f10295029e037800d11da06f404e805902fe060405389bf003623fc076802d0182093417682cf04f228e406480ff120611ac483844f120a102c28884fa8303006c47f800d0042009c01680c107e2100c2008909120e0aa412680c5059e03fc227844b0241054600d88ff001a23b403781bd01da027451c890508de241c307815500b2174430d85cb0bc60fac1a1818111e20d4c0c98a828297006c47f800d11da01bc0de80ed013a28e4482846f120e183c0aa80590ba2186c2e585e315422a340c983eb06a62a0c4784143801a0bcc476412f853a0a8c47c88f704aa206207ec00d11da008401380c101f9006e017801b138103f654e80e911f6299c17a88f48037006c176800d11da00b4061824d00db0bcc47a401b874a1054483800d11da0fc40e284091206034c076809d081e2404039860f02aa02c400d806d09c503ee2ee8b7681cf003413340d1882a103c48384af120103362f285f9042a004e17a823c801b0274076802f01f223bc037800d01a2004c484829f055223e447a825500b6033447f8225120e04bc4808b7f07fa283a066c00d0026242415488f5055623ec15288f7154600340098909055223d402d80f911de0a7c47c825501a2030c037809d01da00bc2fb85f90bc60c4c2e64013819a17dc006801311f20a6c47a829d11f60a6447b80e711fe0bbc33540cd81f223bc006801311f20a6447b829b11ea085406880c3013a03b40178a2d0bc609ac0c18541051d004e00980e711fd004e00988f5019a22b402b80f911de003415388fb04aa0344037809d080617442df835504aa1852066c00d002623d415382a111ee23ec06a88f106b20954157825111e5004e12a80d1001a030c07c88ef00de00bc0668907080a004c45680fb138223fa07dc2550a6e2c9c415401381a2016c07c88ef00de02742e686250ba227fc06080e711fe14dc5c3867900260014176839f13ea11ac0aa815081cf003406180c101ce1efc54c40e7805e050c1d540cd805e039c1fc84031206033447f40e780b60954068800d01f223bc037809d005e17444ff80e711f6034407c88ef00de0034061802f152206fa073c0c3054623dc10a8b87152223fa068c00d018602bc07c88ef01fa00bc0e081b5120e23c406a88ad152223fc1d883af10ae240c48288fd0b3211f41ef8ac90335) (ReplayFast.packedGroup 6 0x29640aa830900b30a2c51b8353056900c601880fd11fd00c600d8255008e22b402b800b0182094c09c88f3120e00ec1fb8059121200c4145824d05da03244828b05120201cc2da814313e90166060841700b9006e05b890311f2006c032806f0182097412b88f311ea01642e08a1104262e2447b8909082e29a202cc047115a034c00580c114b205540ae8059120902de47c801b00ca01bc02388ad0182009c204890914d210bc47b829104ae23d410a825d047e23cc508803b0b822eac09788f08037073405b801b11fe011c45680cb1202035409fc3af11f903561ef842c819702dc00d8047115a035406588f1085e04be28c890481ab01cc05b802712120a5447f8403003601bc02388ad00160304217890510ae146448388f1037619e406682ed094902de09788fe803723fc03780c3017a02dc02388ad0182097412b88f311ea00ec06a8909171217fc508862b0b822eac47883b1120629d42038907120216e459e801b11d9035602380d5115901be02388ad04ae23d403788ff021f14dc48480d5804e2212037c06f021e240c59889a7160a0352087c047115a095c47a80d301c2105420b890712120a541d988fd06e60e9c4828481021e23b2070c047039222b2037c25d11e6095c47a80c101c20ae40378903027e23fc02e80d3008e22b402b83f1082a103c20b8907120224240398295039e23ec59b85f90f5904fe12b88f5057201bc09740e1808e22b412e88f304ae23d409f80c300de240c09e890301a6011c456803b082a105c4838909052a2414070814b0c6623b20a5c40f120201cc20a890707e2011c4568057001603040708481043627d20a1c15500b30164476413f812e240c02388ad027e072447f413f812e04be48180fd808e1fd2077c87d11e103860dd81c511e223b428b8b8281ab15441f6405d80ca0174062406f8182009c484853711fe1024334805d8056270202cc481029d011e06a88f1008e23b402c890301a6098412c825f11f223d4479882906b60bcc0b48bb280b3205c0138909008e23b406a88f101c6056c0d98907080a097c47981b700b2017c06082551052096447a82f31766109c2fc88fb10261732023c05d08d6011c481825f004e23cc484890502da12042e788ff04b223f431488f4808f017406a88f1008e06ec0dc81b5120e23ec4778489091623fc4108901082203bc25d83c7064a2de202ec00b01821f940a74047902e038406a80d3083a011c47f805d02da04e4483851d07ee0354478835b02aa07a42f78829055a01bc2e4805b0fd101be038806f0de223dc47780ed864e0d8202ec00b01821efc0a7404781aa23c4410890100160eb447e805f008e19841fa805d01a603041ad890502da097c0a788f3090611dc10b822911ed038606a88f10016141c418890681bf06ec47840c9838a071c242409b841e21cc47b4027804e026a053c53304c5026e55d8905081a10bc47c82550a22146448388f10bd206ec04d88f500b6159415582a511f623dc1778689109902763fc88ac81370aa42b24097885a13442174027881a125a00dc00b018211ac00cc14f02d62412006c8ad0136028c052801b00320304006829f14e900660058029003200ac03d890107f62e1447f401b80c62182006c8f1115a23e400683f10ad1003615482ab11ea2e5c47d400b803623fc05388ef001610041fd83f5120e2404481882f1239002e05388ef001a23b404e80ed0042009c060800b120e04bc04b80df1212052c20c80c50192240c5948a7f01c623c447c88ad02b22e82064c0970016241c06f890902960324097800d11da027407680e111e206dc0de40e180360d0447f40df803623fc06f88f50a6e002c4838097019204bc00688ed013a008401380cd036e062c4784097825e037c47a801b11fe0034476809d0286025c0c089090a6e091447d829d054623e447b82b10bb6240c2ff862b167a0db448089a111f9025e061812f01be23d40058907003623fc00688ed01da025c0698255120623e407e829f053204fc48488f70bbe14dc0704181825e037c47a800d11da027407682ab054a23ec47b81c305ea29b20a1c12f01be23d40058907014e23bc00688ed013a03b425d890100e6050c0c08909055623ec0e18a608303050c05388ef0016241c25d8901095a04bc06f88f5003623fc00688ed013a14dc12283bf11f6150415188f68287030c097800b120e003447680ed012e034c12a890311f203f414f8299027e242447b85d90c5e0602097c0df11ea002c483801b11fe03042358905025e034c12a80c9120623e4061851101fa0a7c14c84fb121223dc29b8b7712220602097c01b11fe0034476890508d6002c4838021004e04bc0db88f10286062e56382b28287030c59f412f801a23b406f88f505e60034476890508d6002c483809d01da04bc484814b028611cc307412f825e037c47a801b11fe027429b86790016241c05388ef0042009c06080731202104425d8121018904be0058907014e23bc06080c3025e01cc48084bb0a0504be06f88f5001a23b402c809d0b9a17e40978909054a27e447b412f803623fc04e85370485037e005890701be0a8447b82a9121201c404e829b11f2095400688ed00b20a9c47d81c30ba617f40c080c301da030409788f114d606f20c0c0a711de006c47f84ad097619cc480412f81be))))) (q (q (q (ReplayFast.packedGroup 6 0x22b402b803d13e9000602388ad003223b40ae80090002004c2e04001800e031c02388ad00ce003c0008004802728442eb801911da2a9454987fe801f001c00c88ed036e23c459481c5120e011c45683b311fa0d0447f8a8f1209001600788f9003223b400380c70162011c45680570b9a27d42ba85f9000a11ac11f839d0b59003e00c88ed000e031c02388ad01ca23c40db86328013001c0638047115a015c00c88ed11f6070c00485cd0bf228742e485c1003602c401388fd006223d417a801300b2003c1d88b7511fe11ac51e4031808e22b4018803d8076027a018c01911da23ec0e18047115a015c00380c7001205ba013c047115a00f40184009803623ec00c88ed000e02ac02388ad001601c40398001001223dc480802711e6087402988fd006217042eb815d157100c600380c7008e22b400580c10766019c59480ee804f23ec02388ad003223b40ae8047115a002400c88ed0386001c06382f100dd006e00c88ed11f6070c00380c70156011c456800b05da006c47a803100e201cc00488f71202088403688fd00a623cc0138b2911e205640374027800e011c20e825701d6001c0588557004d01be09b8a0514b101b60038047115a01b447c80e90766240a036c03100120bb400c88ed0386001c02388ad00da2ca4478815902a204da02cc007018e011c456805712062ca407488f107d623e2018c01911da070c02388ad05da095c2da88f8804f13f447f401b803208ec1804019800e006c07489030032011c4568905090204f200dc019006223e400d88f5003211ac01387e7120d009e14380070802009c0dd81d0804f001c0638047115a043c066401b8032001c06380a9008e22b400580c1003605342cf82f9004e23fc02c85c1006a058c0e84059804e23fc47c801b0c2e0304005814d05f623ec17680070b8e19dc0e840278182002c00d814d05f200642cf800701620df44e0401b82aa001c0638047115a006c2e08a59013d006e00c814911f2290400380af04a6262c126809b11e5006600380c70152011c456800b0182054c0a78155003223fc00d88f9004e23d417d82ff05f223ec01a85c10c2e0dd41768007016203042e3867711e207f42804027803223fc02388ad021e006c47c8287008e22b400c88ff001603040a9814f05da001c1d7824311fa28442e0884e8037006447f8889000d006600580c1000e02c402388ad120a03c451e846d10b203aa003c00b0182001c47f801b004e105448381bb038a23c447680590031009e02c80271206001c47f8047109622b202cc01b000e23fc02c88ed038a1c3202cc00700631efc47f401b804e240c02388ad0f82016447b8079013a001c47f8065003600c447a8287008e22b412a805701820dcc03785cd00e624042078b25018a23ec1528807074501be02c88f700f2001c47f8065018201bc59280c5075623ec152880680df17e402388ad00ae006c12a809d006223d4143800711fe103c48080730b96178c20a89071672182415a83530186016447b80c100de23ec1a882ed064e08f4477800f01a2060a037c01b006223d41438255008e22b402b800711fe103c4808415120e2ce43048b8080b3009c481809d000e23fc00d803111ea0a1c02388ad04aa015c10a86230c0a0ecc47e8373160a2aac48089090a8209aa013c027000e23fc2048065008e22b400d803111ea0954060805901962c9447b89a711fa00f406486310b8617e4033806f13f1032600388ff081227041b580c912022424060806500b2032c59288f70a8202741de83d10859016600d803111ea0a1c12a80c9120201cc02388ad00ae02744848acb0c12001c47f80c1134e11b447e8905007a12044fa88ed02aa056402c88f0819723ec20480c10386071c0dc88ed120e23c4244813a8193001c051cb0511fd0276482800711fe02740b98906813b0b6c484800711fe11e4599406d808e0ecc45640078016030400380a3013a032c235814f0d16054a003c00b01822414070800705da01b44768153029a11f40b580df120d01b6003803100d901be176800b018205540988878800f038407e8903008e22b400d803111ea0a1c0138909075e23f4003806f0f360322037c15500160304235813300dd001e01888f501fa240c06a8047115a006c1438243142217042ff862b01c20954482800b0182019c00387df073e23c423580f111da0714483840b167d03c60b5814e81c300c447a80fd1206035400d8287008e22b412a800b01820274065846b02a6053c17681550d65035629b80d2819703541fd84011202032c48340d581fa240c00d803111ea0a1c12a81a901a7009c48440cb81fa240c2058047115a0ebc42b88050855027600d803111ea011c04e406f829e23b2018c047115a01bc481813d00de240c01880c301c102de09c890680df00c415088f7054e23ec1548909003601bc47f8b051202150412988f704aa23cc1aa860080df01bc05b80c986f2240205bc031054223dc154890900de100c15388fb0036095402388ad00ae14cc13488f280df011c09f88ac8063018c06080311206288448080311206018c00d80c100de241c20580f111ee009c484854111ee0954501809e80df00c4481801b001603040138905121201bc06481bb038a23c4476816b029901be1458255008e22b402b8acb0c121704060825311e6) (ReplayFast.packedGroup 6 0x48c08f820503521ae205dc0a700ca018c030812b023210fc05d8039093213740de81bf06361f420dfc06300c2206c35641bd862a0c4435540bb8232001405c80ab024602ea095c0a7000a02e405580030246047c05dc20506d1029e053806300be1f240028021002e04b40e1812a814f029c002805f00c205d40f981dd038205e4251806304c614cc0de823500c61c240df80610176137440d81c90dc60f8433f41c98d7a0c4435d40bb837e02ec36b8311038f1b8c35e40a783820194031805f0956029a0e0c06500c6017c0e080a7814e006a0e0c1c5000a28ac0e086a9037a086453285aa838b0014030805f03fe05d20e0c00500ca018417383690b0215ec0ff8729094d06fe002806300be1bec1318533038228ac36281bf000a008400b8b55024d0706032805f00c6098c299801b000a12ac0e086c5038707cc1b441c18df6019402f806304c614cc00d8005037e26bc1b441bf837a042c11a86dc837b019402f88b9125a24ac1d788bc835f0bbc0d741ad893e06b208cc49d02322bea067c00500c2017c0f980ce83730c54374416180c20ebc1d88161037211741f1891a83770ecc46441b980ca018402f815b0a3214f20dbc7350db906d625081ad800a018402f81ff02f505162648af6811b13bc5b5403d811a00f208cc11f0289033e08c817481770194031806101d62bca002c2c900ca018c0308bcf01d606d400280bb000600e424a40bb80be018436e84b10d5605ec0ee86f30d4e018c180833d05da01940d681f50da21afc36a8b9f13ce23944a789f3057e1a1c2af855d09d6187c2da835c800b017c0da80610de60c6418b86b902f605e40808063179e0c041768021002e00143c281f507321c3c380812d073a1bcc0ee831706620cf4032806300be23944b680bb0b6625fc34e869f0d4a145430886490c3e25f42b7835d019e151417040bb80c201944a7806312da017c47284eb0ebe25cc05d8b0c836b01840318bcf06020cf437982cb060e167c01c81b7062e0c6435c870f0e02128437d81b5162a18ec4c78b350ab21c4a0dbc6dd0daa27cc2ac880e836b018402f8101021605d40fa86c4836701940318061041a25120d7c06300c2017c46c82f3118906b6031878482b7018402f8739118e056c46841a9895200620d3c76306721e3a0cdc2c103f60da2020cb230081064e26b84688323092c5f44121824214720c5c59f092a255c2c08182830f26342334183861617d20c0c13908c905ce227844d006505be5d8870b0a6905b60b4813d827a1d0418d87e0827b0c6409e41698eb2215418b881082c7262c1314107820e26da0aec447092503a6074842e82b316a427341518c7e15f43db414f8b2a13842d9414d887e004424e812f02720dcc23041098a961faa083c64312ad04160a68109020e04143f9414d8e961c840858730806300c43ac414b907a156441f4145807224620a1c8a317a21e0209fc7e1027b0c74397413b960a124209cc113023a00ca09bc7c313a503062ca80c080a70b3c02941338b2e2f6a098c1ff07a504be24e843080db069c0364115887e1752087c58716a503f622384f481f716145e940f98b120f6a078c4cb0c8103be21f89d90f8a0642075c5791771006e2c1801b12f1019e2bb857f00cd039e3bf8a4a81cb0054070c55306fd026e19e809a81bf161c56f40d989a62c6457340d58942275a069c10107ad03462a88994819b134c28d40cb899e1e5200dc01b12f903262a982bb1451031e39380c7102a0c6441b40c7861a0c4442a40c3914a156445340c18a46156429d40b789ee061a054c33b00fe181c13b40a581ce098a020c04102e9028e1a2809a8143132c5b6409f8ab212ca04ec4d70361026e1658aea812306b402481aa809f013c02581ae80e707ec4f5407189e61474204849080df0e7458489e680db0364024809080cf0df41d3405987b210e202bc4e10795014e1a28c1501f20c12023c14505960d3a022c04f008a05e201ec555050100ee267851e806b00bc00f812480631e040828810804f0ed4447401b8b060ecc4724019887a1d1a009c43f0c7d004624e8aee801f0cec2a78c12801b154c29a400b89ae09c2004c0dd011d001e2bf85770605001600180390c95000600c88ed00160a5c00488f5003223b402388ad000a23c40ac8001000e031c006824f11e600ec120806711ee17042eb8327058228640ec400d808e0014000800d000d002e02380050002001c005800d91f203ac14580d28017002447a8001003223b4003800b11ee0904008400b801623ec00488f5003223b402388ad000a23c40ac8007018e0c9c47781d30d35002e00380e91206002447a801911da011c456800511e2056400080a50142031c0e980670b82075445d400980020a4c14688fb11ee1ff400c88ed05e6001c02388ad000a23c40ac80c701f61a6a002c0071652011c45680e511f204f4000828911f60a1447b828711ea028400c88ed000e031c05880a9008e22b4005898b05ee0bf408a815d08d600d443385c08003001c0008005001a2ca2002c001008e003c00380eb000a240400480a2800b0064476804707fe0ff4002400f8002001c0748903001b002447f83f7016d002600c88ed000e011c1fa84030802240c5948005921200344834001803223b402388ad02ba003c004800111ea200400380c7008e)) (q (ReplayFast.packedGroup 6 0x98e391833b0e3d096e0d380fa83971ec4525415382fa05e40e5815284ab21d41ce886c813309bc04c420f893a2bc2025c20f0095091601c879682cb0594195400980120f9a11ec2450f56091411e425195aa0ca41978350849f18dc54d424d96b2040c25f41fd84be006a035c06b03fa05ea11ec3350ec9001611e800481b7036c13e41639322058a012c4790049091619d83330eed090605f80ad058506663828a25065505861b1824f060102de12e825302c20d82055c0b7048202aa0cbc451115e0ebc0cc8001048a065c48f424592460ebc4924241878a017a11ec2f30a7a08f4120424388c216a429a42419196232211fc4d507d9001600288df11b60eb446e4005800a0ecc1d88966800b00144b5423d87660ebc4a640a5814a0d8a11ac88d09d22262013c3b5004d08a6210886a804f220c27480268257167c24f814902550486062809716e1012e02586e081bb2d145808120809711c41c884d50aa21d4c3ba804b000608c404780b101ba0f3c4e742258b1e164442142238ab220ca110c2c9018d003e1c2800e84371c0c525416793b2059a10cc4710dc21edc089811d0189085e03c807504fd085642088390d222122109c553172108462a6878e82bb11c4118815c841f0e440a241e383c6277c063416789a607d408d84a102cd03c62a8838d01e1083621087ea841308cc2a981e8840b15343d442038a9620e2100c54d0d8507de01c826d171507a613e8281131607da0f3c0150eb5016e02d85bc819f1f0c06741e3859214ba042c555010a1a820c3c1870f4a1e2a0efc11b09ae06aa0edc77106221db20ecc4b908a5075e3b4833906621dca0eac17d01e605ea0c7c18f05a5067e0ed81d70921007e00f808e82ff05fc0cf41d383a60ccc198878e83a71ea419b87e083a30744188847a83a3156c3e9404189ae276408d81f3036201040d541cf81b200420e6c49f019907165c68802834f069c0e2833b0ed9072618c87248213042440741c7889606b20e2c2d5066e069a0e0c445036d002e06a800a837f20e42a787a882af0d1415d8156837b0aec51541bb85961d5a0dcc2cb020106de11b822f006506ce01c81b2836b214440641af8e7606ba0d9c0d90f2d06be395831d0fad06b62cf878c8353127400941078a52041a0c8c73f06361f720c5c54b07722efa0c3c3310f15037e19c810b01bd060e18c872c83030c643fb417386ae142a0b2c20b060105860b28300816f111c05b403b894207fc01d415d89aa05742318461071603620aec4d5088600e406c839308d1056e165834517ee30520a6c4b7101104e635888448153153c0544135859e1e1a098c17f07b902f610082c106d1026604c80bc825713bc0ae40d7857607dc5ff40cd83f22d3c06b80cc824f0adc15e805e824702bc4d540038006061a08cc0030315040e00181728203000c0c140fd80060602075c003032103a6001814c81b3000c09c40d780060362067c003065903160018ab6817b000c17440bb8006040a05cc00301ad02ae00180fc814f000c3304099800614fa04bc0030b39019600187a280c7000c592406180062cb202fc003018900ce00180328073000c4c6402586f61312010c319101d005e1c589ee800b0ebc4b44003812e001400b800303f2009401080ea8007000c35b80a7017a001407480250e2e018c030831500420d7c18086e88043018402f8019116611740104025800600e425580a7017a03a400b806500be006c10c899d004900e600186b7002e00140fc84d30b56086405e80ab017200860ad806500be235405d83ad07661b9200bc71700061adc00b80cf0f9606e200bc0170042000c092809901d6005c0108003024a0c6c00180a7000a018c03081bd116600e436540cf820201840318005014e005c0108003019e049407588b306be0c040dc4101802e008400180cf024a026636e80030d72029c002806300c222cc1af83010131033e4ee82c7019e03ae00186b6819f06e40018021002e049c00280a700ca018c03086b90e021bb409a8123099e16ac067835f01d60404177894102c224fa080c0eb00c206cc0b0894681d7018c030805f035e230a067c0030d7204d405e80ab00c2017c00c845d017602e6068842c80730d7c1804003817200e4053825d019e03ac080811f000504060108017137a04b2067c0b90072033c00140eb85d6000a05cc71700722b740e28101036a1be433e863d162a1bfa01cc1ad02321be401c812b014d00e608c8717014e0014031806100be008400b80eb025a05d40ee835f060200e42b685930262071c365403980c2018c18080390e12019433f84dd0932111c27080b881d700e438b800500ca018c030805f03e605d408081310866126426e82bf067a0c04075413183c61c5a095c25d137903ae3e786d681731b9c36940a7814e025e05e80ab085a025c54340a780c6017c05380b9025606a413189dd00be001409884cf00c601840db853301d6119a0d4c05f000a04c4267806300c227740de82630a66119c075880b0d9504ae05380b9000a018c02f8021002e28ac0da8263046a049205dc06500c2017c5cc853d0376253205cc0a700ca018c030805f01761c5c0958119087e277401c849909ba098c05c88b3037a06fa05cc0b90156081429985a0825702ec4ee8002817702ec38b4123817202ac030805f0006) (q (ReplayFast.packedGroup 6 0x2a034c1df005e01a2011c00b0122008c3d380b10156127c0ef809b005e194405b812b0107229444c886b0316229a034c09b0292127c0b7817900d200cc08c8373010502de055809b093e154405b85af03ca07d40b740b78aa201a4019838d0107097c29a40138936004a011c811016202dc00580910ca21e9c06f81f50ea2223443d8435114a0e742cb885501d2020c2a880cd0ac2030c4af835b06ae25d44bb8241053a0b2c01140e9911a21ec21a8235067d037e446887b086a1e043a880de819b0e8c23684c109b102de408809100161e9c05884a1022e229444685890c9a19d432b83991046229a058c09102d1026e26780e88123002c04d81eb022a024406640a1982a0d1410581608137002c0b281ff0e21009e0618561126d002e005809b029a002c04d880906361d54051889b0b1e220c4f386830cae208c44f400b8136163400581d314960086088802106320842005c2270015007e32f8133072a02840a5400b813616342d18685003e04e400583950781002e013809b003e074c2c6800b03ae292a013c09b003e16342d1867b0c8a19f40a0809b03a61614310854d0041007e04d801f004e01542c685a30d0a03ec0af8783072a1eea013c58d001601540e5401f813616342d186850cbe19ec322867d0c7a13e40138bf9027e05442a880b70946142420e815912fe0e8c1d484c1074e0fa405884d9003d057e2a68877072a222a0acc255075a07620a8c15110c902de2a884d50722086439b823700060d1405b415190b6152442e41418f7a1eec2a487c6827f16342d186850cbe009c5fc867d0c7a12a409f81170cfe050418d815f04cd05063a683950e9104fe3f5831b0e89026e04d88a2824f148c517410d8b2e26640b888228137204408681270b121f3419b822702d221544528751114e1a345a0898f06ae026c06a850e824f16243e6888d10f60cdc1ca87510b4d04360868127027e12740668168824f043400585890f9a223419b8140801711042a88117072212a439b8145001607e408e812682830354326834c821b04344084083810621aa086c7510f9a0cdc2c4889909c2043209fc1ad0f6904b610c8006824f0f0c00440218042044208bc01702a2070431f40e389ca0e540718b8f0d46191c3248425083e04cc523863d0cba157c58a850b02162832088c20510a5043e2c4818a819b07c42cf816480af165402b40918592127c066809081cf10d42cd810e814313940b98a468137026c4528595029e16cc44c84dd0141039642a83311021038e21a84e513c10376272869681ab08a4451400989aa002411f40ab859a02aa05dcbed101d01f62cf802f00fa1124019402b805602ea069c86d10e2139452383670a15022608b808881731db440187f110122d3425a819515f902a6054878e8157091c22b409d8b1e2032048c1ff093e06740f2802f00d204b203ac24f00df038c216402b805602aa035c4cd049900be01781c68017276400540178886005a02ac015034d01462c8806e809b127c5e2400783860b2409e81bb000e034c03a80e4800f070c1648585000e06bc24381830b1e075c2d1867d0c7a0e1c310805108b1001e02681bb01a601ac00384290aa615841098655001a14a429585770afe15f42a986f5008e015425184f900ce106c0938281010e027406240558dea015422b4007968e07d42698007001901ae0e182c9037e01ac0f380fa80d701340dd80d300d60b240e1818101a60b2c0e185a3059206fc0c88a4a80d707d40a481df093e01ac0388535085a0562028c2dd027d01360e181bb009a0b241c2821315ba19f431e8090809b0b240e181bf070a06ec069804d03ce292c2c780e717ea1fba026c2cb037e0e1406a8051009a2afc0fa8add032202e206ac2cb0b0a2ac42c585a30cfa064431040b9835e0724073409d8222050453c81a302ed015605c8259010e0152048c1c50632085203ac1f513b21d8408d80d50942064c1cb809d00ea0374122824703ed001e29585290312001c0888032800f154c043809104fe0a041938006831306ac0d88189010e03120c8c67b131e19f433385250eae061a0c1c183032106ee0e182c901a616340eb81ba8393300439241bf839206fa101c653161507e63da814501b212a2097c49d025d03f621f849d01f904562678af5022906ee2d1867d0cf6199c4c781bb1495075e08483190406214a0ddc5a50ed606ec0eb41818b22163c0c0822482f3052424f817882fb04b40be41ad887e0e3c0d68121872e0e3c090412f887e17ac09781490c86041c1c7824283c70d1456941c383860aec0f187af01a507ae0fc871083d307e42698b6283c7070c15d825a82cb0b2c1a28b1d13a20592003c53504ae001a08acb51022a10fc24d8035035a04920efc149093e041a046c4c70119070e60680d2833b07fc24f814902ed059e0f5819c81a709a40f180d30aa609a415d81c303d103b606482bb041207cc07681de81a7034c00a826881a70b241348ae901a61ec43e9879d066e03ea069c3150622034c0b3872e81a70c442c981e303f2134c13785a30cfa18f432788030fd61fc4069880e84df00540fc84d3031a137c048827b145507160e287f081a71e840698b4c84d70ce419b875c84d3088412d855317fe032415d816284cf1fc45a6880284b71ec4164825a84c7098c19c83370e39) (ReplayFast.packedGroup 6 0x12012c4d507dd008625e806a803f00dc0354017815e013a003c49d155d00161648005002e001c00f8003062203ec381858d104e01342d182231066076c33e868313e6148c08586110c7a195c29d853908b215cc22a839b071210ec02c40078592001c00fcc1d101d001e16480070622000a003c0050b1a088400382c90436005e0688055009a000c19c81da800f01a400b40058592001c1198005003e00540d3800704661ec407d401f899e14c42d54005800e08840028b4b0592001c11b8233045e088401f80150042001400f809500ea128c0ba862d090200941b283250a66065c0ed40258e86031431a402181ea00f460c4005800e097411082c9000e08cc01f8015003e07ec0f78429010a16ac1b184db068e00845d8825f010e05ac01f84a3067a001c119801508520b243d8852d04a614cc2c68025000a292c4f9826b01750096012832508fd021e117823702a614cc0fe805d80ba0e845c240858a62001a01fc0070a620b24003823315d2007c110800704ba2d5200fc01f0e5e098c01f408380ae1d62035c89900d60b24401407d8852162403e88aa810310d407c407d841a202203ac1d502f901b6130836080b70e3c020405980b2016a00cc207003100ee0ff80cb094200ec205807480d7002c3b34069846604b2033cc0b079101963f6876f00fe1e42030c54d013d0166164800b0e321b6418886ea80af0b2400fc057061e0c5400f40578016000c18d883680a713f4248402793b2009c00580ec80a300cc032866e807b03dc01e400380062042027c0b50131009623a8024809b08cc3668006808f002c02c40418a5214d2010c02d031d007e1648810802f002c00f4003901e161400b800b0fa6164c2d1867d00061e3c00a82010ed9000e00b800300161f4c2c985a30d0a197c33e864f0c7a00e402080210171005e01c858501a21fac003822d002e134c3b6804716aa08cc15680a8802f0344581801700a201044018047017a2b9c0e681e9067a04c43fd4017808203443f580030fe2200c21b85851336137427480170ff501060268adb02120102026c04d1012131c02780519606069a027c04d1012131c56d8007031a087c027806b09ba02ec1dd404d95b6001c282823300a9005e02680468007000c0038233002e000c0d387250083027452540178072000c005804701da0102001c0170016031c0018046802f005c02883910f6a1284023401780a2011c02583910aa21354250811d002e05743ba808f18120022028c04b101e1db402887fb0352011a028c8090b0a1b6c2c885a30cfa1a14100865f0f1e08c4028880309ca0784284872f083a03c406c40518b22024c4c4841d076e273a023c00b03a10116247851c807b0b8c5d8402f8aa608cc10b802f0a5615dc2bf857d0d9a008c32c82bb0116031401e8053014900f65448259026a08845698b0f16aa03241938043136603fa017c2330aa6003401785ab07ca0a0201cc00b018d00be15d80228057032432c82bb046603b40b14003843211c41c884d503e6022408d822f0005008615d82330041009e164816c8047002c110401f85760822005c6f50592002c013802b037a007c0b68553093e07d4011402b8056007c013800b0aa605b424f80ab00d100ae0f1800a804f002c0138233000e1b34005801f004e08cc00380850b3e00ac09e814d036a279c341867b0cae263c1658785008e2bac11d824900c20cf40a780c116e62252015c6590116167c02980c505961ccc0ad40278016007c1198027005604bc01780390ca2154c5c880e5010500e611980d50d3204bc32888550f021c1c451402f8d9a228c0138553018616ac2658899114a050c02b402b8016007c0b480278146009c15d82330cb2154c21480d501ae091c124803902ce0204043802b01c212ac017807d018a0be40804039807204142558129126500e632c82bb0b3e014c1a2812102b60d840368144804f028c32c808b04660aec01e8039020a0b942558026807319640458233057600f42cf88b700a60492011c1e504c2097c12c827d08ae0c8c2a34021807a001a00fc00b0466008400f8b170046001c10c81810aa604e456e867d0c7a16141e089cd162a10d41c285350a4219c416c80bb00a22032011c0210016007c1198811004622944538523111a21ec2a980c30ac210d41ce859b0b1200e429a8067008900e61ce8385098200e407340238aa608cc2508023040501160d0803985ae258a011c397071e00e404b826d09fd007e00582330042008c00f888d10da221c3fd80070272279c0ab867d0ef618f43ec83850121007e011800b003e128c119800701aa10a406185611309007e011802102aa002c02283990b461a1432f867b131e19f431e808d070a024400f814c8123154c11985350a5215dc39b865902ae0d1404580cf02b502364e683c10576034a022c87b10221c5438c88a301c62292011c021001608cc10c8007111a08cc10c80071146229445384e50219008600581e302d9002e04d800b011a00840a4849f0046001c02280ab03be06e2010c09100460084048802315ba19ec4c7867d0cce0604525818705961d5c2924039899e12840d98039071e1182046c023027a002c0f5809b0046002c00380b1046e08bc08180a10b3e2ad4046857100a6158a058c0a10b3e056a050c02301360284003409b81a2)))) (q (q (ReplayFast.packedGroup 5 0x2a424e8013013e10a4003838f02260474002817b03de07ec007801d00f6017c00b8032803b106404d8984801f00640038113093a10fc247813b146a0084077809b130625642578986800b003402b80a9093a041c00c8013013e10a4003838f02260474164800f0016010c4c8801d137600ac0d387b1000a0964115801f84ca02ea00ec49d0026001c1c7805300f600cc24e810700e6190c0368259033e018c115401383fe2934038806f02f5003e4ec8036801b002c009800d004e27640578a17015a0052006c00b001a047400980f3003200fc00e852b018a01dc007401d8032002c0068007071e051c08e849d002603cc21f801f00ee03ac245848d01de0f2400e84130136011404f8984803f00fc00c800b001a001c1c7811d023e127400980f3087e003c014824b00a2122c0d38b5d0f62029400f80ab004a00d4016810f00a900d60448589017100b61dc807f1229009602c810f0115003e003838f087e073c0538079012a024403583b9001e020c2a980da801f024c2c4800e801b03cc3828a25142e2edc05f8125072e0cac2bf800d026d004e079800b08e2154410c80130f6e285c062804904e6009200dc04d0175006621f85a908be116c00c801b048601042bf852b001606643a180fc8037006426b800b1412135426782330cb60b2412e809f0f620da404e80bc8033006422d810708be16a45fe401989ae01942d4845f08b6041c29a802d099e135421486cf00320b2412f825d00360d8c1b48349068e011c01a89c31381011e089819b00b90066005845b020e13543d884d70cb616a422f8535099e10a404f80a10032047c002804704be169c0bd865f03ba048c28684dd034a094200cc0a904be0062016c02d05a2087c10e832f084501ee03b807b01662a0205ec1d30852001428780468177029405d803e815f02bc29340bb8136049a049c6ef012502b605681ed030a2d9205cc5590b2a049c1c185b0816f02bc01e40b5802a02be11c803901c202ba058c3b9010d02be0de86cd01361584214809f162212ac4c2402180ca0082055c4ad079901ae261806a80cf0f0c0354065899201aa00ec40700cd005e00e8016800b1624454800500c902a60028758814b001445240a3800a2f62050c0050479027e00280d4813b00140a14031800a00c204dc005018502660028750812f00143ed4095800a1bda049c0050dbd024600286c6811f001438d408d800a2232045c0050f65022600287ec810f00144354085800a1e02041c0050d9101d600288a280d3001441b4059800a1e4202ac0050edd013e002887a809b001434c403f800a229a01ec0050f9900de04180058016) (ReplayFast.packedGroup 3 0x69c2c480990d26184c170803f0b4e17b405280bb017209d40bf40058592000a000c0050002004401b4001800a000429980068003000400288b7010d00060078023001a001416485a9116e2d44001800117fe00f2000c09f085201fc00082df1225003e26b8084801b135c0428005116e135c16485a900b60194006820f007e02ac018800500ca2d4445b809f085202c4498400d800a0b2426b85a9116e0e5c5ae80db000609942c483390035001e1078036800b00dc00c80050226001c1c7808f036d00160028219006d001600289bd00710016006805701521274002843f0032001c1c7857b0f11001600c800d00ae)) (q (ReplayFast.packedGroup 2 0x160018001006e0344005803a80070014164800306720cdc05b8084800b00fc02785870046001c1648005003e0322002c003009e161c00386750cc61a4c01180a5007a148c0308265000a2c74046808100d1001e026802f013100160028023002a073401b4005800a002c03482c5010a00f400080a305aa) (q (ReplayFast.packedGroup 1 0x2c01581a7011a037403a4007800a026c0018001014a165405a803f0a460e4423882190aa2012c39b8233046e044c01980990012019c1db809716cd) (ReplayFast.packedGroup 0 0x23006e001c0268005013615840018001014a165405a82c900fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18943 : (runProg 6 (evenMask 217) (s18943,get4 s18943 0) p18943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h56 h63 h64 h84 h93 h94 h100 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18943 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5393 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,Z804,(R u7 Z1995 7),Z3517⟩,⟨⟨Z287,(R Z5794 u124 124),Z287,Z287⟩,(R Z1128 u94 94),Z2224,Z3861⟩,⟨⟨Z440,Z6895,Z440,Z440⟩,(R Z1388 u92 92),(R Z2452 u127 127),(R Z4614 u124 124)⟩,⟨⟨(R Z620 u29 29),Z7834,(R Z620 u29 29),(R Z620 u29 29)⟩,(R u65 Z1703 65),(R u121 Z2963 121),(R (R (R Z5054 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5465,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),(R u36 Z2041 36),Z3620⟩,⟨⟨(R u7 Z314 7),(R (R Z5848 u117 117) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2281,Z3884⟩,⟨⟨Z484,Z7061,Z484,Z484⟩,(R u28 (R Z1419 u20 20) 28),Z2507,(R Z4749 u124 124)⟩,⟨Z679,Z1802,(R (R (R Z3069 u115 115) u124 124) u127 127),Z5239⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5614 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z941 u20 20),(R u121 Z2115 121),Z3712⟩,⟨⟨(R u71 Z331 71),Z6749,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1225 84),(R Z2345 u125 125),Z4082⟩,⟨⟨Z522,(R Z7223 u44 44),Z522,Z522⟩,(R u63 Z1563 63),Z2735,(R (R Z4835 u56 56) u120 120)⟩,⟨(R u7 Z720 7),Z1899,Z3351,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5734 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1015 84) 116),(R Z2183 u122 122),Z3763⟩,⟨⟨(R u71 Z366 71),(R Z6859 u44 44),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1313,(R u63 Z2404 63),Z4318⟩,⟨⟨(R u28 Z560 28),(R Z7483 u44 44),(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z1653 u92 92) u94 94),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R Z4933 u117 117)⟩,⟨Z771,Z1957,Z3430,(R (R Z5349 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5400 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,Z808,(R u71 Z2010 71),Z3545⟩,⟨⟨Z291,(R (R Z5809 u115 115) u124 124),Z291,Z291⟩,(R u7 Z1137 7),Z2233,Z3866⟩,⟨⟨Z456,Z6900,Z456,Z456⟩,(R Z1392 u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4662 u56 56) u120 120)⟩,⟨(R u93 Z631 93),(R u36 Z1727 36),(R u62 (R u57 Z2972 57) 62),Z5201⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5481,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u65 Z856 65),(R (R Z2077 u100 100) u120 120),Z3649⟩,⟨⟨(R u71 Z318 71),Z6081,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u71 Z1174 71),(R (R Z2293 u100 100) u124 124),Z3974⟩,⟨⟨Z489,Z7145,Z489,Z489⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u121 (R u114 Z2541 114) 121),Z4788⟩,⟨(R Z699 u94 94),(R (R Z1816 u100 100) u115 115),(R u126 Z3207 126),(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5629 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z948 84),(R u121 Z2123 121),Z3719⟩,⟨⟨(R u7 Z335 7),Z6757,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u93 Z1268 93) 121),(R u126 Z2380 126),(R Z4248 u124 124)⟩,⟨⟨Z529,Z7265,Z529,Z529⟩,(R u93 Z1582 93),Z2772,(R (R Z4865 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R Z1920 u117 117),Z3382,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5748 u117 117) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1046,(R Z2188 u122 122),Z3806⟩,⟨⟨(R u71 Z370 71),(R Z6874 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1339 u94 94) u122 122),(R u63 Z2413 63),(R (R Z4358 u56 56) u120 120)⟩,⟨⟨Z577,Z7607,Z577,Z577⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4947 u115 115)⟩,⟨Z783,Z1972,Z3451,(R Z5369 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5415 u56 56) u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z814 1),(R u71 Z2018 71),Z3564⟩,⟨⟨Z295,(R Z5821 u124 124),Z295,Z295⟩,(R u7 Z1145 7),Z2237,Z3875⟩,⟨⟨Z467,Z6939,Z467,Z467⟩,(R u28 Z1398 28),Z2485,(R (R (R Z4710 u56 56) u117 117) u120 120)⟩,⟨Z647,(R u114 Z1755 114),(R u57 Z3021 57),(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5492 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z897 114),(R (R Z2082 u100 100) u120 120),Z3665⟩,⟨⟨(R u71 Z322 71),Z6716,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1205 u20 20) u56 56),Z2313,Z4010⟩,⟨⟨Z499,Z7158,Z499,Z499⟩,(R u62 Z1513 62),(R u116 (R u114 Z2599 114) 116),(R Z4797 u124 124)⟩,⟨(R Z704 u94 94),(R u36 Z1825 36),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5644 u56 56) u115 115) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z999 84),Z2136,Z3737⟩,⟨⟨(R u7 Z342 7),Z6785,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u93 Z1279 93) 121),(R u126 Z2388 126),Z4278⟩,⟨⟨Z544,Z7275,Z544,Z544⟩,(R Z1604 u127 127),(R u126 (R u114 Z2815 114) 126),(R (R Z4880 u56 56) u120 120)⟩,⟨(R u71 Z742 71),Z1924,Z3388,Z5320⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5771 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1072 u117 117),(R Z2210 u44 44),Z3835⟩,⟨⟨(R u1 Z398 1),Z6886,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1347 28),Z2429,Z4443⟩,⟨⟨Z585,(R Z7627 u44 44),Z585,Z585⟩,(R u1 Z1672 1),(R u57 Z2945 57),(R (R Z4963 u56 56) u120 120)⟩,⟨Z795,Z1977,Z3471,(R (R Z5379 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5454,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u1 Z827 1),(R u71 Z2023 71),Z3609⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1158 71),Z2241,Z3880⟩,⟨⟨Z478,Z7038,Z478,Z478⟩,(R u28 Z1407 28),Z2498,(R (R (R Z4723 u56 56) u120 120) u124 124)⟩,⟨Z657,(R Z1760 u100 100),(R u63 (R u57 Z3031 57) 63),Z5215⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5605 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z908 114),(R u57 Z2091 57),Z3696⟩,⟨⟨(R u71 Z327 71),Z6740,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1213 84),(R (R Z2320 u46 46) u61 61),(R Z4042 u124 124)⟩,⟨⟨Z515,Z7194,Z515,Z515⟩,(R u62 Z1519 62),(R Z2634 u52 52),Z4827⟩,⟨(R u7 Z713 7),Z1879,Z3322,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5715 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1006 84) 116),(R (R Z2162 u44 44) u46 46),Z3758⟩,⟨⟨(R u71 Z362 71),Z6809,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1291 28),(R u126 Z2394 126),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨Z551,Z7391,Z551,Z551⟩,Z1614,(R u63 Z2836 63),(R (R (R Z4901 u56 56) u120 120) u124 124)⟩,⟨(R u71 Z749 71),(R Z1948 u46 46),Z3424,Z5344⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5784 u117 117) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1103,Z2220,Z3854⟩,⟨⟨(R u65 Z424 65),Z6890,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1381,(R Z2448 u127 127),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R Z596 u92 92),(R Z7799 u44 44),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u65 Z1695 65),(R u121 Z2956 121),(R Z5019 u124 124)⟩,⟨Z800,(R u7 Z1987 7),Z3501,(R Z5386 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5394 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z805,(R u7 Z1996 7),Z3519⟩,⟨⟨Z288,(R (R Z5799 u56 56) u120 120),Z288,Z288⟩,Z1129,Z2225,Z3862⟩,⟨⟨Z450,Z6896,Z450,Z450⟩,(R Z1389 u92 92),(R Z2453 u127 127),(R (R Z4637 u56 56) u120 120)⟩,⟨⟨(R Z625 u29 29),Z7836,(R Z625 u29 29),(R Z625 u29 29)⟩,(R u65 Z1704 65),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5195⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5466,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z851 65),Z2045,Z3644⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5850 u56 56) u120 120) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R (R Z2289 u100 100) u124 124),Z3885⟩,⟨⟨Z485,Z7074,Z485,Z485⟩,(R u93 Z1484 93),(R u57 Z2518 57),Z4768⟩,⟨Z680,(R Z1813 u100 100),(R (R (R Z3092 u44 44) u52 52) u64 64),Z5240⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5620 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z942 u20 20),(R u121 Z2117 121),Z3713⟩,⟨⟨(R u71 Z332 71),Z6751,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1232 u120 120),(R Z2346 u125 125),(R Z4102 u115 115)⟩,⟨⟨Z523,Z7224,Z523,Z523⟩,(R Z1574 u29 29),(R Z2740 u61 61),(R Z4836 u124 124)⟩,⟨(R u7 Z722 7),Z1902,Z3353,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5736 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R Z2185 u122 122),Z3789⟩,⟨⟨(R u71 Z367 71),Z6860,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1322,Z2405,Z4330⟩,⟨⟨(R u28 Z563 28),Z7551,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R Z4934 u56 56) u120 120)⟩,⟨Z774,Z1962,Z3443,(R Z5350 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5401 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,Z809,(R u71 Z2012 71),Z3546⟩,⟨⟨Z292,(R (R (R Z5811 u56 56) u117 117) u120 120),Z292,Z292⟩,(R u7 Z1139 7),Z2234,Z3868⟩,⟨⟨Z459,Z6924,Z459,Z459⟩,Z1393,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4665 u124 124)⟩,⟨Z632,Z1743,Z3018,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5485 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z859,(R Z2078 u100 100),Z3651⟩,⟨⟨(R u71 Z319 71),Z6685,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),(R (R Z2294 u100 100) u124 124),Z3986⟩,⟨⟨Z490,Z7147,Z490,Z490⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u121 (R u114 Z2542 114) 121),Z4789⟩,⟨(R Z701 u94 94),(R Z1817 u115 115),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5630 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u121 Z2125 121),Z3722⟩,⟨⟨(R u7 Z339 7),Z6759,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u93 Z1274 93) 121),(R u126 Z2382 126),Z4254⟩,⟨⟨Z535,Z7267,Z535,Z535⟩,Z1585,(R u62 Z2780 62),(R Z4866 u124 124)⟩,⟨(R u71 Z736 71),(R Z1921 u117 117),Z3384,(R (R Z5308 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1049 u29 29),Z2189,Z3823⟩,⟨⟨Z386,(R Z6878 u44 44),Z386,Z386⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u63 Z2420 63),(R (R Z4359 u56 56) u120 120)⟩,⟨⟨Z579,Z7613,Z579,Z579⟩,Z1659,(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z4948 u117 117)⟩,⟨Z787,Z1973,Z3452,(R (R Z5370 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5436,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z817 1),(R u71 Z2019 71),Z3566⟩,⟨⟨Z296,(R (R Z5830 u115 115) u124 124),Z296,Z296⟩,(R u7 Z1146 7),Z2238,Z3876⟩,⟨⟨Z470,Z6954,Z470,Z470⟩,(R u28 Z1401 28),Z2487,(R (R Z4714 u117 117) u124 124)⟩,⟨Z652,Z1756,(R u57 Z3022 57),Z5211⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5500 u56 56) u115 115) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u114 (R u84 Z903 84) 114),Z2083,Z3670⟩,⟨⟨(R u71 Z324 71),Z6731,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1206 u56 56),(R (R Z2316 u46 46) u61 61),Z4014⟩,⟨⟨Z500,(R Z7163 u44 44),Z500,Z500⟩,(R u62 Z1515 62),(R u116 (R u114 Z2602 114) 116),Z4800⟩,⟨Z705,(R u36 Z1831 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1000 84) 116),(R (R Z2157 u44 44) u46 46),Z3739⟩,⟨⟨(R u7 Z343 7),Z6786,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 (R u93 Z1280 93) 121),(R u126 Z2390 126),Z4282⟩,⟨⟨Z545,(R Z7287 u44 44),Z545,Z545⟩,Z1606,(R u126 (R u114 Z2816 114) 126),(R Z4881 u124 124)⟩,⟨(R u71 Z745 71),Z1925,Z3390,(R (R Z5324 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5772 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1077,(R Z2212 u44 44),Z3837⟩,⟨⟨(R u65 Z415 65),Z6887,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1349 28),Z2432,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨Z590,(R Z7714 u44 44),Z590,Z590⟩,(R u65 Z1689 65),(R u57 Z2947 57),(R Z4986 u115 115)⟩,⟨Z796,(R u7 Z1981 7),Z3472,(R Z5380 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5457,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),Z2024,Z3611⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5844 u56 56) u115 115) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),Z2269,Z3881⟩,⟨⟨Z479,Z7048,Z479,Z479⟩,(R u28 Z1410 28),(R Z2503 u128 128),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨Z663,(R u36 Z1768 36),(R u57 Z3032 57),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5606 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u57 Z2093 57),Z3707⟩,⟨⟨(R u71 Z328 71),Z6741,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1219 84),Z2336,Z4058⟩,⟨⟨Z517,Z7197,Z517,Z517⟩,(R u62 Z1520 62),(R Z2635 u52 52),Z4828⟩,⟨(R u7 Z714 7),Z1893,Z3323,(R (R Z5282 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5722 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1008 84),Z2175,Z3759⟩,⟨⟨(R u71 Z363 71),Z6810,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1299 28),Z2396,(R (R Z4304 u56 56) u120 120)⟩,⟨⟨(R u28 Z552 28),(R Z7392 u44 44),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1623 28),(R u63 Z2839 63),Z4921⟩,⟨(R u71 Z751 71),(R Z1949 u46 46),Z3425,Z5345⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1118,Z2221,Z3858⟩,⟨⟨(R u65 Z427 65),Z6892,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1384,Z2449,(R Z4582 u124 124)⟩,⟨⟨(R Z597 u92 92),(R Z7808 u44 44),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u65 Z1698 65),(R u121 Z2957 121),(R (R Z5026 u56 56) u120 120)⟩,⟨Z801,(R u7 Z1990 7),Z3503,(R (R Z5387 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5395 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,(R u7 Z1997 7),Z3524⟩,⟨⟨Z289,(R Z5800 u124 124),Z289,Z289⟩,(R u7 Z1132 7),Z2226,Z3863⟩,⟨⟨Z452,(R Z6897 u44 44),Z452,Z452⟩,(R Z1390 u92 92),Z2454,(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u93 Z628 93),(R Z7845 u44 44),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1712,(R u62 (R u57 Z2966 57) 62),Z5197⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5469 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u65 Z853 65),(R u36 Z2048 36),Z3645⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5866 u56 56) u115 115) u120 120) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),(R Z2290 u100 100),Z3886⟩,⟨⟨Z487,Z7075,Z487,Z487⟩,(R u93 Z1485 93),(R u57 Z2524 57),Z4784⟩,⟨Z683,(R (R Z1814 u100 100) u115 115),(R u62 Z3192 62),(R Z5242 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5622 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,(R u121 Z2119 121),Z3716⟩,⟨⟨(R u71 Z333 71),Z6755,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u57 Z1239 57),(R Z2347 u125 125),(R Z4114 u124 124)⟩,⟨⟨Z525,Z7258,Z525,Z525⟩,(R u93 Z1580 93),(R Z2741 u61 61),(R (R Z4856 u56 56) u120 120)⟩,⟨(R u7 Z723 7),Z1908,Z3355,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5744 u56 56) u115 115) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R Z2186 u122 122),Z3801⟩,⟨⟨(R u71 Z368 71),(R Z6865 u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 Z2407 63),Z4334⟩,⟨⟨Z573,Z7598,Z573,Z573⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z2874 u115 115) u117 117) u120 120),(R Z4935 u124 124)⟩,⟨Z777,Z1968,Z3445,Z5364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5409 u56 56) u115 115) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z810,(R u71 Z2013 71),Z3547⟩,⟨⟨Z293,(R (R (R Z5814 u56 56) u120 120) u124 124),Z293,Z293⟩,(R u7 Z1141 7),Z2235,Z3873⟩,⟨⟨Z460,Z6925,Z460,Z460⟩,(R u28 Z1395 28),(R (R Z2478 u46 46) u64 64),(R Z4667 u124 124)⟩,⟨(R u93 Z635 93),(R u114 Z1744 114),(R u63 (R u57 Z3019 57) 63),(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5486 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R (R Z2079 u100 100) u120 120),Z3658⟩,⟨⟨(R u71 Z320 71),Z6713,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2295,Z3990⟩,⟨⟨Z491,Z7153,Z491,Z491⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u116 (R u114 Z2590 114) 116),(R Z4794 u115 115)⟩,⟨(R Z702 u94 94),(R u36 Z1819 36),(R u63 Z3231 63),Z5258⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5635 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z969 u115 115),(R u121 Z2126 121),Z3733⟩,⟨⟨(R u7 Z340 7),(R Z6760 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1276 121),(R u126 Z2384 126),Z4262⟩,⟨⟨Z540,Z7273,Z540,Z540⟩,(R u93 Z1590 93),(R u62 Z2781 62),(R (R Z4873 u56 56) u120 120)⟩,⟨(R u71 Z739 71),(R Z1922 u117 117),Z3385,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5758 u56 56) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u93 Z1054 93),Z2204,Z3830⟩,⟨⟨Z387,Z6884,Z387,Z387⟩,Z1341,Z2423,(R Z4362 u124 124)⟩,⟨⟨Z581,(R Z7614 u44 44),Z581,Z581⟩,(R u1 Z1663 1),(R u57 Z2940 57),(R (R Z4949 u56 56) u120 120)⟩,⟨Z788,Z1975,Z3456,(R Z5371 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5440 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u1 Z823 1),(R u71 Z2021 71),Z3586⟩,⟨⟨Z298,(R (R (R Z5832 u56 56) u117 117) u120 120),Z298,Z298⟩,(R u7 Z1148 7),Z2239,Z3877⟩,⟨⟨Z473,(R Z7023 u44 44),Z473,Z473⟩,(R u28 Z1404 28),Z2489,(R (R (R Z4721 u56 56) u120 120) u124 124)⟩,⟨Z653,(R u114 Z1757 114),(R u63 (R u57 Z3029 57) 63),Z5212⟩⟩,⟨⟨⟨Z35,(R (R (R Z5503 u56 56) u117 117) u120 120),Z35,Z35⟩,(R u114 (R u84 Z905 84) 114),(R u57 Z2086 57),Z3675⟩,⟨⟨(R u71 Z325 71),Z6732,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1207 u20 20) u56 56),(R (R Z2318 u46 46) u61 61),Z4018⟩,⟨⟨Z503,(R Z7167 u44 44),Z503,Z503⟩,(R u62 Z1516 62),(R (R u114 Z2611 114) u122 122),(R (R Z4810 u56 56) u120 120)⟩,⟨(R u7 Z707 7),(R (R u36 Z1840 36) u44 44),Z3318,(R Z5273 u117 117)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5650 u56 56) u120 120) u124 124),Z87,Z87⟩,(R u84 Z1002 84),(R (R Z2159 u44 44) u46 46),Z3756⟩,⟨⟨(R u7 Z344 7),Z6788,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1288,(R u126 Z2391 126),(R Z4294 u115 115)⟩,⟨⟨Z546,Z7299,Z546,Z546⟩,(R u28 Z1611 28),(R u126 Z2818 126),(R (R Z4886 u56 56) u120 120)⟩,⟨(R u71 Z746 71),Z1928,Z3412,Z5341⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5780 u56 56) u115 115) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1082,Z2217,Z3839⟩,⟨⟨(R u65 Z418 65),Z6888,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1358,Z2438,(R Z4462 u124 124)⟩,⟨⟨(R Z593 u92 92),Z7717,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u65 Z1692 65),(R (R u57 Z2948 57) u61 61),(R Z4987 u117 117)⟩,⟨Z797,(R u7 Z1984 7),Z3498,Z5382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5460 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z2030,Z3613⟩,⟨⟨(R u7 Z309 7),(R (R Z5845 u115 115) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u71 Z1163 71),Z2272,Z3882⟩,⟨⟨Z481,(R Z7049 u44 44),Z481,Z481⟩,(R u28 Z1413 28),(R Z2505 u128 128),Z4734⟩,⟨(R Z675 u46 46),(R u36 Z1773 36),(R u57 Z3034 57),(R (R Z5219 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5612 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z938 u20 20),(R u57 Z2095 57),Z3708⟩,⟨⟨(R u71 Z329 71),Z6743,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u84 Z1220 84),(R Z2342 u125 125),Z4062⟩,⟨⟨Z518,(R Z7198 u44 44),Z518,Z518⟩,Z1553,Z2720,Z4829⟩,⟨(R u7 Z716 7),Z1894,Z3325,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5729 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1009 84) 116),Z2177,Z3760⟩,⟨⟨(R u71 Z364 71),Z6811,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1300 28),Z2401,(R Z4306 u124 124)⟩,⟨⟨(R u28 Z554 28),Z7471,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1630 u64 64),(R u63 Z2842 63),Z4922⟩,⟨Z758,(R Z1950 u46 46),Z3427,(R Z5347 u115 115)⟩⟩,⟨⟨⟨Z263,(R Z5791 u115 115),Z263,Z263⟩,(R Z1124 u94 94),Z2222,Z3859⟩,⟨⟨(R u65 Z428 65),Z6893,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1385,(R Z2450 u127 127),Z4590⟩,⟨⟨(R Z598 u92 92),(R Z7823 u44 44),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u65 Z1700 65),(R u121 Z2961 121),(R Z5031 u115 115)⟩,⟨Z802,(R u7 Z1992 7),Z3505,Z5390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5399 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,Z807,(R u71 Z2007 71),Z3531⟩,⟨⟨Z290,(R (R (R Z5808 u56 56) u115 115) u120 120),Z290,Z290⟩,(R u7 Z1135 7),Z2232,Z3864⟩,⟨⟨Z453,Z6898,Z453,Z453⟩,(R Z1391 u92 92),Z2463,(R Z4642 u124 124)⟩,⟨⟨Z629,Z7847,Z629,Z629⟩,(R u36 Z1723 36),(R u62 (R u57 Z2971 57) 62),Z5200⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5470 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u65 Z854 65),(R Z2054 u56 56),Z3647⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u71 Z1172 71),(R (R Z2292 u100 100) u124 124),Z3911⟩,⟨⟨Z488,Z7106,Z488,Z488⟩,(R u93 Z1487 93),(R u57 Z2525 57),Z4786⟩,⟨Z689,(R (R Z1815 u100 100) u115 115),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5627 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z945 84),(R u121 Z2121 121),Z3718⟩,⟨⟨Z334,Z6756,Z334,Z334⟩,(R u121 Z1265 121),(R u126 Z2377 126),(R Z4116 u124 124)⟩,⟨⟨Z526,(R Z7261 u44 44),Z526,Z526⟩,(R u93 Z1581 93),(R Z2744 u61 61),(R Z4857 u124 124)⟩,⟨(R u7 Z725 7),Z1919,Z3357,(R (R (R Z5304 u56 56) u115 115) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1044 u29 29),(R Z2187 u122 122),Z3803⟩,⟨⟨(R u71 Z369 71),Z6866,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 Z2411 63),Z4338⟩,⟨⟨Z576,Z7605,Z576,Z576⟩,(R (R Z1656 u94 94) u128 128),(R (R (R Z2875 u117 117) u120 120) u127 127),Z4939⟩,⟨Z779,Z1971,Z3446,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R u71 Z2016 71),Z3550⟩,⟨⟨Z294,(R (R Z5820 u56 56) u120 120),Z294,Z294⟩,(R u7 Z1143 7),Z2236,Z3874⟩,⟨⟨Z462,Z6938,Z462,Z462⟩,(R u28 Z1397 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4702 u115 115) u124 124)⟩,⟨(R u93 Z644 93),(R u114 Z1746 114),(R u57 Z3020 57),(R (R Z5205 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5491 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 (R u84 Z894 84) 114),(R (R Z2081 u100 100) u120 120),Z3663⟩,⟨⟨(R u71 Z321 71),Z6715,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1203 u20 20),Z2310,Z3999⟩,⟨⟨Z492,Z7155,Z492,Z492⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u114 Z2592 114),(R (R Z4796 u56 56) u120 120)⟩,⟨(R Z703 u94 94),(R u36 Z1822 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5261⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5636 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z997 84),(R u121 Z2128 121),Z3735⟩,⟨⟨(R u7 Z341 7),Z6764,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1277 121),(R u126 Z2386 126),Z4274⟩,⟨⟨Z541,(R Z7274 u44 44),Z541,Z541⟩,(R u93 Z1591 93),(R u62 Z2792 62),(R Z4878 u115 115)⟩,⟨(R u71 Z740 71),(R Z1923 u117 117),Z3386,Z5314⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5766 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u93 Z1060 93),Z2207,Z3833⟩,⟨⟨(R u1 Z389 1),Z6885,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1346 28),Z2428,Z4434⟩,⟨⟨Z583,Z7615,Z583,Z583⟩,(R u1 Z1666 1),(R u57 Z2941 57),(R Z4950 u124 124)⟩,⟨Z790,Z1976,Z3469,(R Z5377 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5441 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z825 1),(R u71 Z2022 71),Z3606⟩,⟨⟨(R u7 Z304 7),(R (R Z5833 u117 117) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),Z2240,Z3878⟩,⟨⟨Z477,(R Z7031 u44 44),Z477,Z477⟩,(R u28 Z1406 28),Z2493,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨Z654,(R u114 Z1758 114),(R u63 (R u57 Z3030 57) 63),Z5214⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u114 (R u84 Z906 84) 114),(R u57 Z2089 57),Z3677⟩,⟨⟨(R u71 Z326 71),Z6733,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u84 Z1209 84),(R (R Z2319 u46 46) u61 61),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨Z514,(R Z7169 u44 44),Z514,Z514⟩,(R u62 Z1518 62),Z2632,(R Z4811 u124 124)⟩,⟨(R u7 Z710 7),Z1871,Z3321,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5713 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1003 84) 116),(R Z2161 u46 46),Z3757⟩,⟨⟨(R u71 Z361 71),(R Z6789 u44 44),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1290 28),(R u126 Z2393 126),(R (R Z4302 u56 56) u120 120)⟩,⟨⟨(R u28 Z549 28),Z7300,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1612 28),Z2825,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩,⟨(R u71 Z748 71),(R Z1945 u46 46),Z3422,Z5342⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1102,Z2219,Z3840⟩,⟨⟨(R u65 Z421 65),Z6889,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1378,Z2440,(R Z4548 u124 124)⟩,⟨⟨(R Z595 u92 92),Z7781,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u65 Z1694 65),(R u121 Z2955 121),(R Z4989 u124 124)⟩,⟨Z799,(R u7 Z1986 7),Z3500,(R Z5385 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5462 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z845 65),(R u36 Z2035 36),Z3619⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1165 71),Z2275,Z3883⟩,⟨⟨Z482,Z7060,Z482,Z482⟩,(R u28 (R Z1415 u20 20) 28),(R Z2506 u128 128),Z4735⟩,⟨(R Z677 u46 46),Z1791,(R u121 Z3060 121),Z5236⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5613 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z940 u20 20),(R u121 Z2112 121),Z3710⟩,⟨⟨(R u71 Z330 71),(R Z6744 u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,(R Z2344 u125 125),Z4070⟩,⟨⟨Z519,Z7220,Z519,Z519⟩,(R u63 Z1560 63),Z2731,(R Z4833 u115 115)⟩,⟨(R u7 Z719 7),Z1897,Z3326,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5730 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),Z2180,Z3762⟩,⟨⟨(R u71 Z365 71),Z6813,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1302 28),Z2402,(R Z4308 u124 124)⟩,⟨⟨(R u28 Z558 28),Z7473,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1640,(R u63 Z2843 63),Z4924⟩,⟨Z769,Z1951,Z3428,(R Z5348 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5793 u56 56) u120 120),Z267,Z267⟩,(R Z1127 u94 94),Z2223,Z3860⟩,⟨⟨Z436,Z6894,Z436,Z436⟩,Z1387,(R Z2451 u127 127),(R (R Z4610 u56 56) u120 120)⟩,⟨⟨Z599,(R Z7827 u44 44),Z599,Z599⟩,(R u65 Z1701 65),(R u121 Z2962 121),(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨Z803,(R u7 Z1993 7),Z3506,(R Z5392 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18943 ok18943)
