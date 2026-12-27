import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s17892 : Store4 := (node (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 130857387475110) (lf 7822239234749645635624)) (node (lf 14027202705) (lf 1035945575865442438) (lf 974903) (lf 1026937275353432148)) (node (lf 120407194820755) (lf 132506252353741) (lf 3424633) (lf 8634112170965712289876)) (node (lf 100617059377319) (lf 1558297154224275482) (lf 7896125281440327368728) (lf 12752126112))) (node (node (lf 1237127) (lf 3691307031) (lf 15973834954) (lf 12483723436)) (node (lf 117110136348821) (lf 99740291233317385788735498) (lf 3195173) (lf 1080983769416859738)) (node (lf 10805829787) (lf 14497259716) (lf 12080873607) (lf 1080990362460094566)) (node (lf 128104447402121) (lf 123710025162959) (lf 1026904285978066968) (lf 127556100898858))) (node (node (lf 9887797105876965343236) (lf 104466155389082) (lf 131407411994799) (lf 116559776251988)) (node (lf 7896026205551489900678) (lf 1679437) (lf 3359067) (lf 8486466144289054965814)) (node (lf 123705863938193) (lf 1777753) (lf 116557561659476) (lf 936853185225162760)) (node (lf 129205167038635) (lf 15101321377) (lf 126455918067814) (lf 972886383914582086))) (node (node (lf 1433735) (lf 117111747289283) (lf 16175194289) (lf 119859251150938)) (node (lf 119307817394325) (lf 14966989007) (lf 3457383) (lf 123157785542752)) (node (lf 1315073083908046852) (lf 66526426865689) (lf 102266662223896) (lf 972881982512627724)) (node (lf 11879702695) (lf 15571132612) (lf 102266125484072) (lf 1044949475913236548)))) (node (node (node (lf 1335435) (lf 1499317) (lf 132506789388457) (lf 8412535045109425029160)) (node (lf 1220755) (lf 4765294601) (lf 210014640652382) (lf 116560313122900)) (node (lf 8043492070650799079562) (lf 1008921229322190992) (lf 3187075) (lf 1053958869091172436)) (node (lf 6715398561535624495238) (lf 14899962010) (lf 8265096191712208519192) (lf 130854635700334))) (node (node (lf 92919001391241) (lf 12282290327) (lf 130857655943338) (lf 126455918198886)) (node (lf 954862087519248530) (lf 120410282221763) (lf 3408183) (lf 1053965470187470944)) (node (lf 10671579287) (lf 1761367) (lf 100067638829110) (lf 855765302187819016)) (node (lf 792726454291169416) (lf 1008928926708973774) (lf 819747501627588648) (lf 122058542809182))) (node (node (lf 112711552966797) (lf 105015844126878) (lf 1080995317645164718) (lf 102266796671030)) (node (lf 1677910025) (lf 114912724082885) (lf 3490139) (lf 1035927977907241014)) (node (lf 1008894837821505680) (lf 48934106603545) (lf 125353654681700) (lf 7305793433487435923464)) (node (lf 8633913991695749628042) (lf 15101206689) (lf 102266796474422) (lf 972891881472720976))) (node (node (lf 1695919) (lf 116561924366530) (lf 16174948529) (lf 12483723384)) (node (lf 7969714099905612644488) (lf 16040714443) (lf 3457387) (lf 954875279242330188)) (node (lf 125906229436579) (lf 8120901657) (lf 1008905282778824728) (lf 720658413683654676)) (node (lf 12819226795) (lf 1892455) (lf 918833291304992808) (lf 1071984267817238596)))) (node (node (node (lf 1597603) (lf 1532087) (lf 131957033566376) (lf 102265856655400)) (node (lf 86321931657363) (lf 5973352517) (lf 1974497) (lf 1035945574119817302)) (node (lf 88521223397517) (lf 5839167571) (lf 3383707) (lf 8486511197877514797142)) (node (lf 8486322024707295297670) (lf 1826911) (lf 8265105198911463276568) (lf 127555161341990))) (node (node (lf 352267) (lf 991287) (lf 7584211047) (lf 102266796605494)) (node (lf 100615985504407) (lf 129206509461699) (lf 3391821) (lf 1080989266974998628)) (node (lf 14966579351) (lf 122610110881991) (lf 125356406300772) (lf 855766401699463176)) (node (lf 1044931881915941000) (lf 1004422578034032798) (lf 12483657884) (lf 127557845778520))) (node (node (lf 1187975) (lf 13624713411) (lf 24696987758) (lf 981884786405228598)) (node (lf 5972893705) (lf 114362968260804) (lf 3514795) (lf 963882482926272588)) (node (lf 2886000675) (lf 8120901719) (lf 98966516727832) (lf 7674737322161552801800)) (node (lf 97318390243469) (lf 7181492323) (lf 117660227698774) (lf 999917877283504216))) (node (node (lf 10805715085) (lf 1630279) (lf 811091) (lf 1008918478797406284)) (node (lf 972865490711117960) (lf 8781650092566125297862) (lf 3441009) (lf 8043744303011894837332)) (node (lf 125906229502117) (lf 123709622493337) (lf 1080962876816883736) (lf 855768601662275606)) (node (lf 16040583343) (lf 131407277777095) (lf 1008905283852566568) (lf 1044953874094030918)))) (node (node (node (lf 73735) (lf 1532051) (lf 1630363545428901930) (lf 1026913082071089192)) (node (lf 117110136283283) (lf 1477229061658427460) (lf 3211529) (lf 1008926175378800730)) (node (lf 87971467575444) (lf 1531272257522515988) (lf 3506559) (lf 8486511200076538052698)) (node (lf 92919941079177) (lf 6376087639) (lf 981868289704280088) (lf 972881984257458214))) (node (node (lf 1400971) (lf 991257) (lf 132507192090799) (lf 126456320852070)) (node (lf 118209782210711) (lf 8634004080183119200394) (lf 3424597) (lf 131953475911792)) (node (lf 123705863954589) (lf 122060287959190) (lf 102266796302390) (lf 972865489569775624)) (node (lf 102816082665643) (lf 123710025179345) (lf 116560313417812) (lf 972885284402954308))) (node (node (lf 1302667) (lf 5704884293) (lf 16175194345) (lf 1053942380443287606)) (node (lf 88520954929289) (lf 114362968211596) (lf 3457381) (lf 1008922877246570580)) (node (lf 11476983971) (lf 66526963769429) (lf 756688308335345688) (lf 1044949471886704648)) (node (lf 95119165653132) (lf 195719848542244) (lf 125354795532388) (lf 7674737355146901635140))) (node (node (lf 11879456905) (lf 127008023044291) (lf 8121147479) (lf 112162266611788)) (node (lf 120407194837147) (lf 62128917192781) (lf 3424627) (lf 8265123246295321624660)) (node (lf 1026919682631049378) (lf 123159866687640) (lf 8043600154838469885976) (lf 909831588400414742)) (node (lf 132503030849705) (lf 130857454854342) (lf 1080962877890625576) (lf 1044953874765119568))))) (node (node (node (node (lf 1335431) (lf 797232803100295312) (lf 132506789404901) (lf 7896026211044618059816)) (node (lf 7674638256168252833928) (lf 8486466157489704943750) (lf 7986798679) (lf 1035944474608189524)) (node (lf 120409073901723) (lf 123709085556881) (lf 3449251) (lf 8855473099850629562452)) (node (lf 127005338443943) (lf 1558295504352788506) (lf 8265060162915189489688) (lf 107764891516996))) (node (node (lf 1368199) (lf 1396180759362191382) (lf 15973834922) (lf 119858848432218)) (node (lf 810733705035423890) (lf 113813212455107) (lf 3162407) (lf 119858848006234)) (node (lf 10805829783) (lf 14497259668) (lf 98967321894952) (lf 1080992561483350122)) (node (lf 97318121808009) (lf 123710025162911) (lf 1053925883742339096) (lf 1044957170749915178))) (node (node (lf 95118293082253) (lf 105015911309471) (lf 1080995317913796814) (lf 981902378054402134)) (node (lf 7896026205551422750854) (lf 1495239061920104516) (lf 3391835) (lf 963870383869182006)) (node (lf 123705863905425) (lf 53332287348821) (lf 117657073287254) (lf 972881982244192264)) (node (lf 6862972516324592599178) (lf 15101272273) (lf 128654941323370) (lf 999907981678854214))) (node (node (lf 1695879) (lf 125907840311491) (lf 132507191877809) (lf 123157786034272)) (node (lf 119307280490633) (lf 16040730831) (lf 3359083) (lf 125356808798308)) (node (lf 95119098552483) (lf 8120967257) (lf 918833290231250968) (lf 1044942875085275148)) (node (lf 12819243183) (lf 15571132580) (lf 94569275260968) (lf 8191327254005001420868)))) (node (node (node (lf 1597579) (lf 1532085) (lf 131957033582820) (lf 8486322021404397453352)) (node (lf 10403111059) (lf 5973352519) (lf 25636552814) (lf 981902378591273046)) (node (lf 8043618172539944263818) (lf 1080978823360118928) (lf 3219847) (lf 1080980466855444564)) (node (lf 8486285992611741450374) (lf 122060489179290) (lf 8634031073187070640152) (lf 127557845647448))) (node (node (lf 83572548509830) (lf 104465886920854) (lf 1957999) (lf 128654941454442)) (node (lf 1237015) (lf 129206375243971) (lf 3211591) (lf 1080987067951743072)) (node (lf 12819095707) (lf 52232775721031) (lf 112162266767436) (lf 7674512142180183867400)) (node (lf 1044931881915957412) (lf 1008928926708973726) (lf 92369446699048) (lf 127556637818950))) (node (node (lf 918820095555379338) (lf 105015575691422) (lf 1076488969238724782) (lf 918834391621926966)) (node (lf 5972893719) (lf 114912724082829) (lf 3408225) (lf 1053942376416755766)) (node (lf 1008894837821472912) (lf 6510288983) (lf 126453166309478) (lf 7674728314962298044424)) (node (lf 97318390292645) (lf 1013431976446263456) (lf 1053942378832674870) (lf 999913479236993104))) (node (node (lf 7600842271574581133446) (lf 125358017388738) (lf 1085498367650955440) (lf 954875283268862028)) (node (lf 972865490711134356) (lf 14966972615) (lf 3506539) (lf 981896877006602316)) (node (lf 99517413531813) (lf 123709622509781) (lf 1026919681288339480) (lf 7305586274501646270484)) (node (lf 16040452267) (lf 61029808136231) (lf 954862088324022312) (lf 7969930297422576746566)))) (node (node (node (lf 873787397950750854) (lf 1499299) (lf 1925227) (lf 918826691014000680)) (node (lf 117108257235091) (lf 5436383241) (lf 1966304) (lf 1053959972629332054)) (node (lf 86322065875085) (lf 6107603027) (lf 3408255) (lf 1008923972329013334)) (node (lf 1384489) (lf 53332690034775) (lf 8855401009271242670104) (lf 882809991709884454))) (node (node (lf 614411) (lf 8120623129) (lf 7449960551) (lf 1026920782142144566)) (node (lf 118208171548823) (lf 129207314800843) (lf 3457357) (lf 125356406145124)) (node (lf 14966841503) (lf 122610110881943) (lf 128654941151338) (lf 7674521149379438624776)) (node (lf 1400875) (lf 1585320401457315920) (lf 100067639001142) (lf 127558248431710))) (node (node (lf 1302673) (lf 13624729795) (lf 202317723713616) (lf 1008906384169500726)) (node (lf 88520954929301) (lf 936861435992506508) (lf 3375461) (lf 112162669264972)) (node (lf 11208532131) (lf 5973401625) (lf 102265051611160) (lf 7969885227341442498568)) (node (lf 792728653582860428) (lf 1876069) (lf 125356809093220) (lf 127557845893208))) (node (node (lf 11879456909) (lf 6912925767) (lf 203417570787410) (lf 1026932877306921036)) (node (lf 1269787) (lf 1712209) (lf 3457393) (lf 8265105231896812109908)) (node (lf 810742502202319010) (lf 123159866687700) (lf 98966248030232) (lf 104464343285782)) (node (lf 8781505959783715651750) (lf 131407277777063) (lf 1026919682362081320) (lf 8781623065464292442182)))) (node (node (node (lf 319495) (lf 837769598329962642) (lf 1630361895557480490) (lf 1035920281325846568)) (node (lf 99516339658901) (lf 1477229061658411016) (lf 3227913) (lf 1026940573888315482)) (node (lf 87971467575436) (lf 1531270608053633044) (lf 98966248153112) (lf 1008926171352268890)) (node (lf 128104447402149) (lf 123710025195735) (lf 8855446045267516456984) (lf 999903582021730342))) (node (node (lf 1663115) (lf 12819325099) (lf 132507192058063) (lf 128655344107626)) (node (lf 6715326495144419672198) (lf 8634058124478226456714) (lf 3473749) (lf 102266796179510)) (node (lf 123705863954585) (lf 118761685827734) (lf 102266796335158) (lf 127555161096200)) (node (lf 129204361732267) (lf 15101321433) (lf 119858848301146) (lf 127556503715908))) (node (node (lf 1433739) (lf 6778626117) (lf 132507192074449) (lf 1080963978207559734)) (node (lf 119307817394327) (lf 5302214727) (lf 3506533) (lf 1035944475010842708)) (node (lf 1368227) (lf 53332287332377) (lf 954857689203769368) (lf 8191327221019652587528)) (node (lf 96768634421388) (lf 1603336999258325028) (lf 128653330415722) (lf 7969885260326791331908))) (node (node (lf 14026940553) (lf 963883583311200390) (lf 8121147447) (lf 963886880570130516)) (node (lf 102814874558611) (lf 7584096337) (lf 3252619) (lf 8486484175180238897236)) (node (lf 1368103) (lf 123159866671256) (lf 8412535036313332006936) (lf 972881983183716374)) (node (lf 97318390276241) (lf 130857454854310) (lf 98967321772072) (lf 1071984269562069086))))) (node (node (node (node (lf 1597575) (lf 1080961229026328720) (lf 128108608659625) (lf 8043600163634562908200)) (node (lf 10134659219) (lf 5436399685) (lf 206716307161176) (lf 1053958873117704276)) (node (lf 120409073868947) (lf 132505178579089) (lf 3473785) (lf 1035944470581657684)) (node (lf 127005875314855) (lf 122610245001371) (lf 8855355973274968883224) (lf 118760007794776))) (node (node (lf 1630343) (lf 12819292327) (lf 130857655943338) (lf 123157383315552)) (node (lf 954848893111279762) (lf 120410416455883) (lf 3211559) (lf 1026943872423198816)) (node (lf 12819112095) (lf 14295793812) (lf 98967321927720) (lf 5534689829625983565832)) (node (lf 128104447385737) (lf 122610245099727) (lf 1080947481506611224) (lf 107764891648068))) (node (node (lf 112710479126669) (lf 105015844192430) (lf 1080995317913796782) (lf 119858311135322)) (node (lf 1253401) (lf 1495237412451287052) (lf 3440987) (lf 981884782378696758)) (node (lf 725166411895472272) (lf 5973401685) (lf 1008926172627337306) (lf 999903580008464392)) (node (lf 8633859947400709554314) (lf 123709622460577) (lf 131953476206704) (lf 1071965575716913222))) (node (node (lf 1433759) (lf 125908377182403) (lf 16175145169) (lf 128655344173162)) (node (lf 119307817394313) (lf 13893198023) (lf 3391851) (lf 126456320426086)) (node (lf 125905424130211) (lf 6510288921) (lf 954862087250280472) (lf 8191327223218675843084)) (node (lf 16040468655) (lf 15369535652) (lf 819754099502661672) (lf 1044953873959813188)))) (node (node (node (lf 1335443) (lf 1482915) (lf 128108541542568) (lf 8633895973994342301736)) (node (lf 1269907) (lf 5436399625) (lf 25636552798) (lf 1008923976355545174)) (node (lf 8043618171440365453450) (lf 1080987069898670224) (lf 3416479) (lf 8486484176279750525014)) (node (lf 8486322021408760414342) (lf 14698496154) (lf 954846691940007960) (lf 1071975469308297304))) (node (node (lf 92368641532038) (lf 450601) (lf 62129856929895) (lf 131953476337776)) (node (lf 100615582834835) (lf 129207314784459) (lf 3490121) (lf 123157382889568)) (node (lf 14966579355) (lf 52232775720983) (lf 116560313278548) (lf 7969660047360073564168)) (node (lf 1044928033423917192) (lf 1008928926708908190) (lf 12081004700) (lf 127557308907600))) (node (node (lf 918828891648401546) (lf 5033746499) (lf 1974385) (lf 954863188640956470)) (node (lf 1677893641) (lf 112713566560397) (lf 3440993) (lf 1080963974181027894)) (node (lf 1008894837687255184) (lf 66526963769431) (lf 128652189565034) (lf 7969876220142187741192)) (node (lf 97318390292621) (lf 6913040483) (lf 100066028093494) (lf 127557309022288))) (node (node (lf 1140957193) (lf 125358554259650) (lf 974947) (lf 963882482523619404)) (node (lf 972861642219094152) (lf 16040714439) (lf 3375473) (lf 1026932873280389196)) (node (lf 125905692598437) (lf 119311441764505) (lf 1035926880543096856) (lf 7674521155976508391444)) (node (lf 12819226791) (lf 13208400242012121219142) (lf 963869287578779688) (lf 1044949476047454278)))) (node (node (node (lf 872488965) (lf 1499283) (lf 61030076604459) (lf 963862687287787560)) (node (lf 99516339626131) (lf 5973254153) (lf 3482023) (lf 1080981570393604182)) (node (lf 88521223348365) (lf 6107619411) (lf 3441023) (lf 1035945570093285462)) (node (lf 2751782921) (lf 6510338139) (lf 963853891194765336) (lf 891817190964641830))) (node (node (lf 1155211) (lf 335897) (lf 132507192090855) (lf 116560716202068)) (node (lf 118209782161559) (lf 129207314768067) (lf 3375445) (lf 126455917772902)) (node (lf 8191210140627843104918) (lf 122609976533143) (lf 12080701560) (lf 7969669054559328321544)) (node (lf 10994736874783047434250) (lf 193520556818520) (lf 12483723420) (lf 891820491110137924))) (node (node (lf 1433745) (lf 111063963566275) (lf 202317723713616) (lf 1026920782679015478)) (node (lf 84122774184073) (lf 114362968260748) (lf 3391845) (lf 963886880972783700)) (node (lf 11476967587) (lf 66526426882073) (lf 810740302104297496) (lf 1044943974328483848)) (node (lf 96768634470564) (lf 55531981545509) (lf 128655343976554) (lf 1071975471321563224))) (node (node (lf 14026940557) (lf 98531217821735768159698950) (lf 991351) (lf 1035940076561678412)) (node (lf 87421711769747) (lf 6510223437) (lf 3482023) (lf 8412679184486756958292)) (node (lf 1026915284316102818) (lf 1008925627905638552) (lf 837769596450029592) (lf 972865490509299734)) (node (lf 97318524526761) (lf 128108608413863) (lf 1035926881616838696) (lf 1044957172897398858)))) (node (node (node (lf 581639) (lf 12148056213) (lf 13355938164155175485482) (lf 1053934679835361320)) (node (lf 117108525703317) (lf 1663051) (lf 3244301) (lf 1035947773143072858)) (node (lf 86321998758028) (lf 1531272257522401300) (lf 98966248185880) (lf 1080983765390327898)) (node (lf 97318121824393) (lf 123710025195727) (lf 1008889887468552216) (lf 882809991978319914))) (node (node (lf 1155085) (lf 12819325083) (lf 132507192058031) (lf 12483657848)) (node (lf 7895918115861830975622) (lf 8634058123378647646346) (lf 3490133) (lf 7896161326730020814902)) (node (lf 88521223381137) (lf 999917878962077846) (lf 12483354744) (lf 882809989696618504)) (node (lf 102815948431523) (lf 123710025179297) (lf 123157383184480) (lf 1071964476205285444))) (node (node (lf 1695883) (lf 6778691653) (lf 132507192074417) (lf 100067638706230)) (node (lf 119307280507017) (lf 14027448523) (lf 3359079) (lf 116560715776084)) (node (lf 1400995) (lf 8120901717) (lf 94568201519128) (lf 1044953869933281288)) (node (lf 3154468903) (lf 195719848296484) (lf 98967590600744) (lf 1044943978355015748))) (node (node (lf 11879587985) (lf 1035941177349128326) (lf 974951) (lf 981901279079645268)) (node (lf 120407060603027) (lf 123709085573325) (lf 3375481) (lf 1008922872817385556)) (node (lf 88859811084653856798556166) (lf 52232909840411) (lf 819738703118647320) (lf 999903580947988502)) (node (lf 132503030833321) (lf 127558852591782) (lf 837769597523771432) (lf 132503030833321))))) (node (node (node (node (lf 1204363) (lf 1080961229026295952) (lf 132506789404841) (lf 8264961092519480180776)) (node (lf 10403094675) (lf 5973270597) (lf 7986864223) (lf 1080980470881976404)) (node (lf 6862900449933387776138) (lf 1080987069898670284) (lf 3506553) (lf 8855491114249139077204)) (node (lf 127005875298467) (lf 14899962058) (lf 7896161310237346398232) (lf 15570813088))) (node (node (lf 79790579942186610048679940) (lf 12819292311) (lf 15772237994) (lf 125356406571108)) (node (lf 954862087250813074) (lf 129206509478091) (lf 3195179) (lf 1035951071677956192)) (node (lf 14966595743) (lf 118761551593620) (lf 11543863416) (lf 720657313366704136)) (node (lf 128104984289417) (lf 122610245099679) (lf 94569275555880) (lf 118760007925848))) (node (node (lf 112711552868493) (lf 105015844192414) (lf 1080995317913600174) (lf 123156846018656)) (node (lf 1677910037) (lf 1495239061920055308) (lf 3473755) (lf 1026920778652483638)) (node (lf 1008894837821505688) (lf 66526426882133) (lf 123154631426144) (lf 1071961174046523400)) (node (lf 8633913990596238000266) (lf 15101272225) (lf 12080873592) (lf 127556906369098))) (node (node (lf 1695903) (lf 125908377247941) (lf 16175145137) (lf 131953879056496)) (node (lf 720660063086346376) (lf 14966972619) (lf 3441003) (lf 128655343681642)) (node (lf 125905692565667) (lf 66526963769369) (lf 963869286505037848) (lf 1044953870201716748)) (node (lf 11745452199) (lf 127558718357668) (lf 102266662354984) (lf 8781650085962545086532)))) (node (node (node (lf 1597587) (lf 1482899) (lf 131957033582760) (lf 819747499211669544)) (node (lf 1220629) (lf 5973270537) (lf 25636487262) (lf 1026938374865059926)) (node (lf 8043618172539877081226) (lf 1080987069898653840) (lf 3359103) (lf 981902374564741206)) (node (lf 8486322024707362447494) (lf 122060489179290) (lf 8043744270026546003992) (lf 882809991575666724))) (node (node (lf 106507) (lf 450585) (lf 7584211051) (lf 12081004664)) (node (lf 118207768879251) (lf 120410416439491) (lf 3195211) (lf 1035953270701211748)) (node (lf 12819095703) (lf 103367511432038939215151174) (lf 117659824906326) (lf 720658412878348296)) (node (lf 1044931881915957384) (lf 1008928926440472734) (lf 100067102130230) (lf 999917876343980120))) (node (node (lf 1187979) (lf 13356277955) (lf 202317723713616) (lf 963870387895713846)) (node (lf 5972893717) (lf 114912724033677) (lf 3490145) (lf 954875283671515212)) (node (lf 2885984291) (lf 53332287348761) (lf 131950724448368) (lf 1044942874816839688)) (node (lf 95119232770189) (lf 7181475939) (lf 116560716070996) (lf 1071971073275052112))) (node (node (lf 9731940489) (lf 125358554316997) (lf 974931) (lf 981896881033134156)) (node (lf 972865490711134344) (lf 16040845519) (lf 3408241) (lf 1035940072535146572)) (node (lf 125906229469349) (lf 123709622509721) (lf 1053941279052611608) (lf 7969669061156398088212)) (node (lf 16040452263) (lf 13208400242012121219110) (lf 981883686088294440) (lf 8191327255104513048646)))) (node (node (node (lf 2483134469) (lf 1532067) (lf 1630363545429098570) (lf 981877085797302312)) (node (lf 117108525670547) (lf 5973352457) (lf 3514795) (lf 117659824750678)) (node (lf 720662262378037388) (lf 1531272257522516036) (lf 3473791) (lf 1080981566367072342)) (node (lf 97318121824421) (lf 6510338135) (lf 8265123213309972791320) (lf 909831589474156582))) (node (node (lf 1269899) (lf 991273) (lf 132507192090831) (lf 125356809224292)) (node (lf 118209782145171) (lf 8043708269824413548682) (lf 3391829) (lf 128654941028458)) (node (lf 88521357631641) (lf 122060287959238) (lf 12080734328) (lf 104464343171080)) (node (lf 96218878664867) (lf 193520556769360) (lf 112162266906700) (lf 936856487383924804))) (node (node (lf 1695889) (lf 1613893) (lf 24696987728) (lf 1035927981933772854)) (node (lf 119307280507029) (lf 112713499443340) (lf 3424613) (lf 981901279482298452)) (node (lf 1351843) (lf 6510288981) (lf 6715371531134182948888) (lf 7969930263337716285448)) (node (lf 96768634470540) (lf 195719848542276) (lf 131953878859888) (lf 130857454518382))) (node (node (lf 10805715081) (lf 118211393151171) (lf 8121147495) (lf 1080976072835465292)) (node (lf 102815008792731) (lf 7583965261) (lf 3359091) (lf 963886876543598676)) (node (lf 1026919682362613922) (lf 119311374647448) (lf 7896026202248525037592) (lf 891817189890899990)) (node (lf 132503030849709) (lf 131407143297191) (lf 1053941280126353448) (lf 8191327260602071187536)))) (node (node (node (lf 1122439) (lf 12148048020) (lf 131407411765419) (lf 100067639132214)) (node (lf 117110136316053) (lf 58829979623499) (lf 3178789) (lf 1053962171652587610)) (node (lf 87971467526284) (lf 119311307415701) (lf 83572212826136) (lf 1053968764695822438)) (node (lf 128104984289447) (lf 123710025195679) (lf 8634103130781108699160) (lf 972881984525893674))) (node (node (lf 1206973497100812292) (lf 12550758555) (lf 131407411994831) (lf 1008922876307046484)) (node (lf 7896026202252887867526) (lf 8634058124478159274122) (lf 3359063) (lf 8043735279319965663286)) (node (lf 123705863938201) (lf 122060220711062) (lf 12483387512) (lf 891817188951375880)) (node (lf 129204227498147) (lf 15101321425) (lf 125356406440036) (lf 936857586895552582))) (node (node (lf 1302663) (lf 55531042086981) (lf 16175194321) (lf 116560716267604)) (node (lf 88520954912905) (lf 14027448519) (lf 3424615) (lf 119859250659418)) (node (lf 1351717) (lf 5973385241) (lf 819754098428919832) (lf 882809989965053964)) (node (lf 11879702699) (lf 128108474179749) (lf 819749701456150568) (lf 7969930296323065118788))) (node (node (lf 14027071633) (lf 1035945575395639430) (lf 974935) (lf 1008922876843917396)) (node (lf 120409073885339) (lf 132505178595533) (lf 3408249) (lf 1026937271326900308)) (node (lf 100616656707747) (lf 1558297154224275530) (lf 102264782913560) (lf 855775199000576026)) (node (lf 132503030833297) (lf 1071984270166769830) (lf 7527091329569755938856) (lf 132503030833297))))))
set_option maxRecDepth 524288 in
private def p17892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd416a491f85ee113a3cdc03b006e0e2a3bec77d04421e6a2a2c399072e151248ec8050915246e01d8039084d246625e8316922f13fc468491586d60c8a489c3cf07b1244614f841686330c4c18c490f802a0062486c16b03b1242e18682d4921300ec01b838c920f00d401b813f0235241601a8037023514ee24b83188a2b00d401b811c8957137c28a42db8a7e08c429d424d83ce05640c5419783c2054c0cb818a806702d4190833906760bac1d5401d85b6093400e84ab0065240e23e848a8f23049c035473b85da0a020e5c1df039605540e141958e7606543c8449b893613f2480c36b108d23fe1e783da89871254282438189860e021fbc3f7032100fe0be803e91fb00e40f4806a91f7108c41648f9811a091a47bc05700aa111a47ac1290116030a198c33105d60a0246fc2e511bd23ce039804c91e3012408f48ef85f220e2228c451091523b61e683d891d7137426948e9876a239e267851891cb12e428a48e3810e041a470c2ad0841237e129827c91bb0f5c26884e691b701240ed48d9892a115a46bc0750099235616688d384a209a2468c4750909233e25284d507ae11c418b48af809222ba466c171043d231e23a82ad070e231c21048cb84ce0c92464c0b5067d231e215839109112316274841a918703fc460c2ad071922fe13383e4917b10bc20c48bb855a0e1a45cc4cb076522de05a836d067122d607f8388916707a412448b186b20c5c12b88af85b20bcc1db486983ee21a2456c141027201aa455c1c1084522a6050821e8f2f129c27347798ef208843cb48a7879e106a1c1c3130705054615d8151057d22961d28386914702341058106913301e444c433386660e1a450c39b070d0cce05d80c3066603c2085c3870215227e1718448913b0494124489b89be13141bf4899834e00b244bc2ed04f9225609880ba912701a4184489180fa0f24184488f84922236108824a903f04cc40f40a581120292445c427088d222621b806a910f01e42844885810a030a40fc1f1103d0cd6175833491070b841d74335866a0a02440c01102ed21fe127826890fb0044135417582ae05d243dc1f1089120a60ab81728a230bb41d5450d810a02ea285c1f10491140e037802c89f3093c13544f780ea0b3c02644f5849e09b213ac1f10495010603f8308805f00bc020401b83ba006a013c2971051006600c8026807f00bc01f401d803a09d2150c2f9058500ce01982a089bf140c27c44d78a06137a268c50309ad12c628684b0899f134426744c989a2132225ec4d1097912b626884ac89d313d427444e189ea1382259c4f50965136627a84d888e7144423944e38a22138a26ec51109b9128628584a088e713dc23944fb804613ea0e2c039038920460128810856f00ec15b404d806a0132404c023101106260118188857300ec15c42bd80760af20c8c02303210636011818c8317008c0c5418f8046063a0e4c0390391070e01c81c2901f00e440741c78072071a13ec02504f902ee01080ba8183008406040c38042030a025c035009502fe01080be817b008405e4109806e0422083c037020d043601b810c84ff009413f4281804a0a0213dc02504f5208e12988229003008c400487980de142242dc1230042034c42d4877827e124a141c025050521d609383b090e70e341d6487180fe0c2a321c3970c8521be01b812d095d00b600f802c90db07ac225486180ee1422015c01f06de00aa257c08105c201aa1dec3bd0675043e01b8861021d12ae255850b095d21ae01c81df00d50aee01d82ba90d307fc03542bf80760afa433c02303c201aa432c057040d010600a8040893b0c14035417d82fa1272287c1e304911406090811e89f707840c44497892e12f2261c513096f143426144a78a061402252c50d096d126e288850f10a106d6171806a82fb13ec24d415184a20b62018c80509a5006e018801b02a205f40da84a50a16129a431c01b02fb05440be4861801a072242fc03b05ba01aa42ec4330c51142600f802a89471424251410b806e042a42dc0850175208601d882090b3144c272c50d09c913ce01b808b021d114628b8451092b1254279485788ea122c403c8070909215617982d0848f00dc0874245848e0194122483786c60bec41b4497892e141a429c4770909214623a848c909f120c139832e909b084c009484b82ae004a424c4810919211e0508322908b0ecc25b850d0995210e09e809d023121061b6883f813a0c8a27cc4f908e512e628184b8898312d428884c0907b130428884fc907711cc262850309f112fe28884be838b079c0e248398912113c287851109d920de242883587660c3e280850309990c1e1838057061d20ce1a2883186220c5a417c00f04d1205e1298816905b00ec1728253057d20ae248841090530a2c3aa4827803e01dc06f802a904b0174031801290470094172827a90430b9c15f481f85de01aa0a6c077003e03940154147829a014c0a3481d80ca052240dc01f00f2068c016481983ca112240bc03b05ca0ada1f3c16f07cd0eae012824f04f90ea61d580670751205600f807b0059204e00f807b0055204616f827a901f05640e1480d89fe135628684d490170a7c1c1480987ee2002403c4fd100b1444287480382da05c42fc480182b2079c0c847ff87260c541bf47fd846208dc303834d0c05) (ReplayFast.packedGroup 6 0x1984123811d023621dc0534661801a003c0e48069057d15be032806713b914ce095824889d712dc45c44e7801e029a087c4b9021e197a20ec68902a308dc2f5410f8a4226c425c80490922043c0d9829d083a19844f381510d4a278420488c4883b124408781b3053a1a8c0a886b313c2100c356841d0d69054645384eb1382198a087c049053a22bc35b81510ade01a4033810e897326c429084b889c70f7c0ed44c7800a27b2262c395137e12dc2658357076912e60de81b903660a7426289e9098e139c25c868709c61a2225cc29d097214cc45e88028a6722f435c44e78d461a84271c8bd085e11d44d044c7809200ec14e869f0a661a1445786b70626269c4ad856f05ba0c0c4f244c5837206cc14e84c7098a138c20c84e5097213bc34089bd0d0d106620d83cf0831138e34d86a1117a26f427184ec89730c4c024803b053a139c27584b909920e0c079811d011e0c6c12b895b05ba0afc002800f109126f621788dd089e095c179895a8d27120424544c5809220b414e869f0d0a1adc45784750ade03cc1c184c5094e1a4c242823904620d044e8456f8ade046a4abc2310c99194611886509093047408d80a700fe137e09b806a898f06f40dc81b3053a26f426386810cfa0f3c20d84e90a2e137c248867e89bf0e5442489570c99131e2488049053a27c418984c708ea279c35283cf09be106a263c6b3098e1ab24f8c29d0d361a8c34c83cf06b2261420d49bd8d3e26f434249ef88da12124d3c25706ba269c18b49e9809212444f5826313d227b603182be93d701244d248af8d3e22bc34249e98076098c15f801300ae019c07d811d023602440a548b189fe141c25284cf116115ae11c856a93cf0c4c4df84c5096e12e426588b0937b0a7424888ae8adf04fc11c856e915f1adc35489bd06b226fc12b84b7099622ba4f2c0f700d526c64d885b493c712f426d49e193be072403482bf04a20f824efc15507c527760e48011057d276e1b78336934313a44d0480386260d7411b880311a213fc25289d5062d276620283f893af10c442b49d584ae0f9232bc2310cad274e118865293a30cf42b780b50cb1273e1748446939b0c4c26f44c7898e26fa4e5c4e5139313bc227470788fa10c4244441d937e251420e47018e021c1a4e3c081040d1c0621887008e0710bc2198702938b0e541cb86f093870cfc10880ba938313244dfc313125920f6189892d06b220f446849bd8d3e1aa435b831306b2130649684c1062d26ee10c80128e230e6438845f18be208dc35649b9816e0cfa4dbc853136b097446784fe936726cc0dc806b02460cfa4d9c30505b126c60de81b912ae26424d2c3e108ca0b621adc35b0aa1231611b85f082a30c040a844c7879e23142634521934a14824d7c3590639269601d82a9116a0e2407e89a50092076c0ef89ad82ba07224b8c9710d6d030606080ee934b05544d24003800601840e449ab80ca052a290c521071126a613983ec883b0f44219841c934f12f428388d0934b07240308012934710bc42b46938d2611d41a384848833106421786b09343145c245499f8d6626761188654933710141034999846e200a26fc4df09cd17e611b85f8932f048403547978f2e214a4c6c25d11fd1486290803b055226324cac46707c5264e27f84848a4306f408282a90076148400949918b8e263e11885b2931b05740e4806113170234009415982b2079c0e44989810e02a24c3c6b70462196232dc65b04621ae21adc35b0e4926163cb88d0930707ac223434386b20d0c34b49818a6a08c42944971846e17da4b5c47d12e100ce1b680328ec70bcc3b1496992d225aa4a4c23912910e16096838487ef07bc1fb402f80da00ba407c1e7101d25de135832092cb00340bb4863810a003c191826c831b054c0c640c181822214078456184721582396c25f11fd1c963b48735018e1cb2067c0cf0e491d8e1468976804f1d8c3ac80270eb91d8e431896480331d8c3a78015802a0062471c06f0095204609688e2900f11d44038488838b093c408403f82b2071200cc06d007e00621c2c2e7070a0eb24bfc2ab084111160a981908887110c03484448edf07040ea434f8e5a03243b7434986920d3c1aa86fc92fb0c4c18b497b89fe0c4c252831692f3018c02882cf0612124418549778fba0a4c3f649758986113a4b9c05102220b34025497188620fb24b7c431120525b624b848492c7258c14c496b8fba0a543f8496985120a3c3f24863851e0a343fc41dd83ba218a4b3c755050e1d3a4b2c7ed052e1fc2239c47309f90a6e14d8963895a141a4b0c3e50821257e1e683d692bb11d4244495b80920b62397c0cb0e5d1c9e39780c70e4d1da606680c90ed1148e0b883e48a37146c11a852292b3009401183fc81130234044811892af08440e44955904a09f24a9c05700aa112a4a8c2cd129f094415b415b82b606224a6c051009e252e1288012929308d42fd49478236047c0438246928b13a4263494384ba25061e783d6927f02d41c388df067d24f612d83d69277049447e4939882e2164244493786ae24d612e88ce91a7234c1f049338376108a498c2a705a924be16c83c30641237621783cf11ba105a496c39506fd24ae21683d1082d24a602481d6924f0dc419144d189a213c2492c03500720762491c035007205c40ec49218076)) (q (ReplayFast.packedGroup 6 0xd2c37b49858ae608bc32e468b872e0e54345497585ee25d248cc2390ad10d9e1b3856906aa1a321b3c367069a159a457c86306f20c82431c09d06492126105803e9087090401c856c8fff013c02c814b12091cb61b483510b2112e625c833e8d3f046408e8071029518a604e811d10860132313c8af05ad13ae133825105710e4e1c984eb0ffd15b610c89f48abf061420283fa89f70b8c18644e98862113a087c805021d131e1fe83fb05da09ea1dac3151091030e05d833e807f00fc4f9409388ce076a01fc4911076024c15e801105760ba4034803f105a0a7435186ad072a1a7427486b4812700fc41d86a30d5a030c263882d053a0e5427d8093130a171c024892912b607642308467076a054c34e83ff0d6913ee01f862e825f0e641ca8712807f20ec01f82bd04a2004415d82e900d2131c41680c3053a04bc49583250682027434f84e902110afe11c855e825f0af400882bb05d201a4416829d0fce13a42e04109847215b201fc217018620ec24884c7007e0424024891912560ed416c8325130a027443183788213030c41d803f105a0a74049812f07a60f3c08483210682084434f85c111a213fc26a84e507b2105c0af842b03aa07f423384fb07fd04be0978211133904be14e8267025e0c841a088d109fe139415f42c9846e17b215fc9e10b8100fe061883b098e16b415f82110592189c4958341053a1a7c23a83cf098e00fc31442c9905a0a74164846508be0d0434f83f90c5100fe01f82cd076900fe416829d05b20c94089803f0856268420b403f8802132401f81ed04810afe26389d10e5a0afa4e0c2f50765259640684849233099c4f543b5876a24aa084c251059a0afc0eb81d900d2019c0fe8965021123160b283e2914f100c1f0488d86422166128826a907b0b7441ac2e908d51f9e21989e110b2240a097c82d080604bc1f082e904c60afa3cbc83511a11cb601d82a313751aa60fe81da8d3f1e5c4f040c38186270234ec9e110b2043a34dc25d12861a6648c84da8c470c4c188870e8a33192c33c44e9842213261fc8401080e0622061c4911076030c14e869f0d6e20f435440c38922030a162c25104d9030e41d82c5018620b44e882bf05d204bc14e86230c4a26fc1ca883d09921ad428c810f886611f424440c3858a20ec416829d01860aec15e82e904a204bc4698409021e1a8c356867913da0e5412c87e6821f17c41ac883d11a21a744fb84fe8187030c41d89e9021e01240b381d8898b097c46742c5858a20ec14e86230c5e20f431242c590760a7416284e90d46131435644e990760a74061810f009224a40fe834313ce23121a1c2370bdd0b16416829d09d21acc33c86a30d5a0c4c1628341066e0d0a274c4e90d4a19c434c831306ba0b12274c35909d20f3c41e866f04be269a274c83d0d350b1612f83170976136425984e90e5a0b14453815f007a06cc0ec41098212223412049899312136a4fcc3d1086626a231fc3630c7d27de27289e093eb085c009483b916a20ec2e349f38422261a4f8c0b5067127b621986b493cb08c430f49e187a210cc20b49dd827e029a4e8c01104a20f941f0840902e5270e13483e492af255c34449c18d1208444ab49bd8096075a4d9c1fd02da07524d8c0750095269e1eb880d11a1262625e831c907708444c74803919e245a325c2310c95170e19f8337016a0dea2dec1b111c6076a2ddc40307c50d6e11b85e8825f100c1fc410584a60b9415c40c38b76043c082882d0922200c061805300ce170c09782bf001e0944054883b07ca05b41b9802d06b516e61b98026818716e440185bb0922043c082882d053a084410c824b015201540fb814903aa075c0b685030bf6262406185bc93130cdc1a0865111a213fc25b8231137e194a2fdc5fb045a1972328c6510d45200e2dd8491021e261408284c7105a00ec1208217043204244018989025220ec009825107ca0b640b685030b7b0dcc1adc0e70b720d6c2de45bb892216ec2dc483b9076267e097833e90770904094833e8b87048409282408b77041414e82110b8616f44cf83cf0b8e16ec23a8313107626fa4c2c2cb08d2075a082c03b05520e2408282170422260400942c985920c82497c2dd06191486233802681271484263882d037a024c024892b076a256c192892f05ba027404b898513d20de41868053138526162908093098e06f4024892b076a0c9404e892f06f2148404984c7037a012449583b5125e218c249492b80760c841918251012e004a431c049037a00ec26381b9105a218c1da895b05ba0c1403580f71366046a1dac03b04a20c7c00980fb0239024e0498267076a24bc0e788be88331e5c4954093837a14840d9829d0b860ed4248809306821062424c39906fd0ed61da8492812700ec26383210646212412882bf0026015c0338093028922be15f82dd05b1218e01d8321067a09444318012876b08fc0de8521076a22bc1bc81bd076a131c01d89bb0372131c01d825105460c9407080d701c6261411d8134876b131c01d83b5064126160358869008e0c1404148af898e0db410c88ae917b024c00948af814622ba45cc067049522be01d8325076b09444dd430f876a0c3c24244198b8e261420c484986420b241e548038242052408480570cc7003c15f44b980ce02ea087c521136212e408780490ade) (ReplayFast.packedGroup 6 0x137e12b882f048e137c19b85910dd602f4115860f06a608e411883510aed1646389860f0e2608ac05e80c510ae16443ad80150ec917ae05a822a8b2f026c10f40d98282289c0dd815b02da0f8c202844900ce22cc17682ef05c60f940df842b01b220042cb8265042a20922cbc209105e091c2f583370b2e1c4c37583530dbf08e41a885668b2f215c2cb87ae8bd70d042f683c7023217ac10488570b2e1ea22f5c82f06de17aa2f6c37b11920dca06cc05707c610141f280d9105e025c191849306e217b206cc05704ae209413280d90bda1b7c24986eb827e0f2a36fc3410c1f215c36f85130c1e1b7236fc693091611f4364460f894a25f436f40d980ce091c02b80d90bdb14240d445978d460e6434b45958b320e642ca40d9835208ac06a80d90231164609786ea8b1f1bcc1cc86f88ab3163c2cb83990b21056e0ad87ab0bf6026c1d8c557045d056e0a0841f0762056c07e838c82b70ec40a081bb083e056c1f183e5037e00e42158a27081e1eac1f985590bd6099451a80128bd70824053455989262284104809d070e0e443348807046e17ac1a385ec876308541d84555929208d611b8554845f08d4116822f0ab108d62be82350c1d155e11c8231046e155a1d8c15b07ca1eac04783e3028200e40dd81bf081e0fcc1f8843f04ae10ac5138a350026099410480a7092622b451883b100a602c401680ef0682215c344831d096a2014245847f0d2d1eae0ad83e3028200e40dd840f07e610fc51387ab0086277451484928da71b7436f86d3108a1b82515c6d507321b5a514ca3500d622b408c8a1d825604a411547ab837600e40ed820700a21eaa4eec15b1333087c2fd415b82e2056c10a85fa8f5b11d450e47ab823e22b424944df82360f1c249445d80ae019c0a54381827a137a0adc141144e107c0df81bb00721174514815b12b2004a114c11d0452029a093c127023108a608d80e10239056e0a0841f144e072c0e78039037606fc22e843f14520f84127800504c627742158a2b02b608a4112826507020e1c1c8849311420eec0b887ab0d2e1a241a287b08f57201c3d5828b0f590e060b88381067e0cec1c883410762201c0b889990d5a0bec3d643b1945a28c21c0c3810762049c096811a87030e041b987130fa50e0645683cb02360d0407988570d2e0e043514a2b849e0ff24eec9dd060e0efc1c34a2982e20f7c1f983f104aa28a400949dd860e0c2c0298a3088bb05040e78a2702e2107c0df81bb0892015c03382e305de20941768a3907c209940168387048e11744ee8a2b119216e251cc3df04a927760338057014e20660a5811688bb091c4ee89468283289c213803b05d211741f083e304a205b40b88167028210d421c818b10320adc23081d71452010c009806b01fa0e240938088945328d42fd481988c224a20a0c1410925123e402848e88bb109c1748a2903aa117440c4a2982820f7c51488a7092528a621382e9145211642244a37845617ea514c1410872124a4ccc17113321ae222ac2f51451050621382e909222064513816d028210ac0b884550cd128d6010805f14670924115445582da05c44cc823708aa0bdc2f44a31915a01ac0218946945f03e41cf8388945b0e8c4cdc0b9067d11564cc845508ea13b20a0c04912520ab40f2820700a605044a3481983b20f8c0ea804303ca266c40c4a2b82e217ee2f285fa944f07042118a2701fe0e2412081f10266223a514c25906ae1f7a513c1c10846109c1748a29056e094410883e502e205b451385fa94530704213803b0846012449482ab03b20794230816d02ce081c028807d002603ec08d4a278382108c21382e9056e09441f2816d02e208442f248ef8086075a375c71b0e1e1bac38e839708fe23ba2adc35d06d2156a2c3c35106ba0da42c3435386a60d7c51343538dee0d4c2c64a27868a1652512c33b112a0cda20dc8f5023106ce0d9841a8e2b11f438a4573929215ca20dc29d0835092e02a80530495288e127827e94430f3c20b41e383c6092a50fc9b511a126a621689a8939313544e448ff91fe25f24eec9dd0239287623f84810d850e0623f8399062a0e042444a1b86260c5437b430386060bf403542bf84620afa50ac20b0422279450a4a1986a21a32474c261064921464748850942f08c430243ff846218020f6c24b03e207b41ff4a15841618ba4ffc0f313fd25364a682d893c712144068912923b09c41fc48ff93c623fa276c91d09d9282e0a58a0a8c870e54321458f872a0e5c2c74a1385f624dc4e44945928a105a508c31b13c62502507c0ff0719283619c833b05d60eb2161c2f70585282e05381189413015c1d745ff846e17fa42ac29d10a9281e14e825705a1211612c82f506ae21144be4a0589ba13b2501c42f09021222500c2e7057127fe0478118906711e44b6883293fb096441949fb89d227de261885289830c4c14f835704b213024fac119023a01c4026480b8626202a4f9c01104d127b613183e493d70d7c2ce45e5846208dc2f249e793421ab41ab868893430d8c1ae867e8b3b16741ab858c8937126c468490b806a00ec027805d12151fbe3ad87ef051a1fda000c0370002210a389c71306ae0d8c4d043498e260d5c1b1858d06921bda389c9e706ba1c4a4f4c11911ea03aa4f3c6f306a21bf24f0c2630ad91c4e1a287129343))) (q (q (ReplayFast.packedGroup 6 0x177a151c2a905a1063636587e70d91043e15a842081b3004411a800307ca05cc1f0800f000a229c22a81c701b217b415181f3008a140c01a8209031a043c303c23704620d7430040d9802205cc06c81f38412091206cc011001e17b40e38173054601140028503006a08240c680d9021f08bc04d845908ce07cc0358137023204a407340d991a208dc11884fd0c160364087860c85470bfc15182d08bdb05cc0268053048e08744fa4455802208d400183e108aa013402a81c308b2108a22ac0110556065211ac491046a0124001803507ca05c40b381cf028217c42fd80db0026181c19ac0fd066a0e9e500838c866b0e1c1c482b901fa2092198c06b01f30e9c07c8388846b000c1f281cf02820f840b8800f00220124453821b092208d414e88df08ca17c419883910bda0cdc19a43318b220cc435b4335872e19ec22a866c86631a7435a42358922012428182550c8e0e341c3811102260cc419a80e90be215cc1b187250469191e2f886078b22156e34486b70cf2130435144f7886a1082001c003057b082c028c2110bf5000e2488051057a13dc00184030a0600d42ad8027004b0094303455b80a20af400188290b750af600184030b7600d40b382bd04ca256437942bd8006100c2dd81d10086012415e843b0612140c1348203849e009a028c0030b7600d4101826704ca156c026805102ae1b9c0b9455b8406099400185bb006a05c42ad42bd880611ac18482df07f1080e00184030b760af40e88073040610f40f083fa857b000c20189590b7600d415e817102d2082427b846b087a062430383fc857b000c2dd8829000616ec1b9840312b20dec1a08257006a0124021816704d2093c1fc83fd085610f421d818900d60af4096813707220e9c08c808f0c8e1b4a247c48f0969191e0a8895d11ca0c72321c24f12a9181e12786e68bc300d40934195859a1082044c3630e59018e02a80530491000e01a800300c601cc026820304c6018404486e710520f8a044c46700c7022400184f708d6140c30383e302d2018c0ca85e08c0f140c1f1817302a606542ee42cd884e10e40e14089800600d404488d504a20b3402680510bce049c2fd408987be022410485970761179e13286e68113022413180350ab717ec275c0db024f084c2ce40db8046018451a408989d6000c2818035009a014402a805300ae09241d584910bf617c406d82650bce181c09380890ab5049e0268053063e0de44fa81270c570e1c1234607937221322f3c3ad10e603f442640db8be217ec13480110316036c15e83870ab7190c3d440db8bf60e441d785eb0ae6036c403885d0c55146e32383570c8113ae22c842081b7156c1b240038006073c1ef81d101b623540a0883d09d505060a0842281b7000c0e883df039e059c0b880430092140c01a8427092217ec06d85e704ca146c303846b12f21672303c0630c0d146e1bc851b0de5181e303844b00ce20940568a328c0f01840f886070025179e13483730e26093c2f3846b061201a403382490fa5179e01382e30611036e2fd803501b60af413288410a36167215ec269049e170a06dc5fb006a0af423582ef0896036c03082650b3b085400940db857a17ec281803504d2001412780db05c30dec01342bd85c20c2206dc063103e17aa05ec44b08d5018e0f7818a80430ea41c680f9075e0bbc170846a8007012401a80210006235412884eb057a018c173838901fa004c1f1846702ba0752001c491132a000a044c38d02260c8a001c02103aa000c05e826501b6010c01a859d00ca06dc0a58089002516764d681d48ab30bd41db40bd81b600841f1846709220dec0248269049e0044417850303aa09340e4846500ca01a40f4859d0e2602f41d787ef04560e1c2ac8239045d16761bd85e70226029c43982090b39179e10f85e68df30e5c387458f938a163a2cec0bb06790d964f5859d06ca1bf206dc0db132a075206dc02101b601a44d645e78cd2164611b85e681b7164404e832306e2164404e85030042000c1918841049a1be41c380431332036c08c80e7024e1d96058824681b7036c49d822a8df30ea430283ae8dcf083c10680128b23093401080490086140c1348011049e072403281e909220c242c8838d070e044c1d785eb13311b9637384330dc916461d685970bf617b446487130fde1a2c2f840218b22108421189330922094412681bf0042019c41288b30df2117404446f9841e17ec303c0ad0455049e088808b01cd008646a80430a0600d44a88127004222a428d402180be008446a8951013a21041d7838912e6039a093c06b125603e418f81270711181607c81370231164622c83e281eb03d40488137022d056e18a8399109d036630283950c0d007e06c8435028206fc0dd8a2702b6116422f83e107c609940b68171039e225c0c5826500721644379801f004d1bce00980970645164618f811f023a04842998247011628da0adc0d909220504513815b07c20f8c0b68171039e16444f381cb0f61183e08f811d026e091a2c8c269049e20bc1b98229048e04b44cd85fa82b7116406cc141083e06ec0ad816d07c6101422482e305de137c1c380d889bf012416a40d98282289c0dd815b02da0f8c202844900ce22cc17682ef05c60f940c981bf085603640e68899033e137c13288250926025c4a383c70645) (ReplayFast.packedGroup 6 0x7e60018409118a00140fc82630572001c09384c08573004c0538037006a013c02c881883f3001400184090346000407a8003081207e41f04229806e00ec02c88730f3507e6002800103f200d401d82d5006e00ec1c68035000e08a423489e700ba01641d687af0a8a0ae44f8852e8573279429f41f9800a098c0fc4201825e1f420fcc12713ca18ba0d1c26707c10006002800308120f84131800113c208444c0400180b2016c4478000800b000c2048005032f05b41f14005892200120b9c2390a3901be037804c81eb036c4c04005800610240028a1501ea036c0a68467024d053613283e081eb00140018409098202743968981118a065a05ec40907c5022e0a6811e80430844275401f80a60132002c0030812231400288a701ea20bc50a821a800b12440018409118a11540028a150116100c05e801f01b600840b987130345008615c86fd004202d419a833b049e0f820d1c01f00061024002808b080628541f180bd057211540b9802107c2285412b882f04d2093c307820103f2068a100c60f00ca060412381af01be046a0fcc19901be035411585330235068e50a860f011e1ebc2c7831d004e129417984cb076e18920b9c9f1016a0b3450681370235022e0018409142a08040fc804d003e0f8406d882f04d2002c0d180a702e6022a0d1c0030812115450a820103f2007c06d83e104d2002c1f181a3086e05ce0018409003e07e450a84550402036c1f0882f118a1c3c134800b049e05cc1f181a305e20e341c3886f004d0bc61d4846108d20bc221bc06b070202c4077417380a2170c19d82cd016a02e4505401f8006102450a88c507c220bc10d4005800610240b983e111a600141348421084e002c21b84390bda084440081af003e130615f8984803f00a40268309003d1156001840907c20dec1b9834104d2093c22a88c9072218bc428862488ab000c204882f142a231410d419788ce262c31440bd832e1b6402a80bc8807013446b8724846b11d411a4005800a09a20cbc6d9135602f20b9c8d302e503d6204818510fe0ff2049c1330491022e0358501023901461c3838d114a04b4035401f8702046c07b806b0052020a001c00308aa007c0b88092803f000c07a801f04ce269200fc0f5003e229c20182650bf6155404e89590a2a049a00fc0f500a217ec2aa80db013a1244192845501ea119c0018265032e05540288013012e047408f80fd0116130403481f700820adc0eb846b003e21b2260c533031608aa233c515013a1ffa0cbc46709c505560b383e281eb115400185fb01ea229c2dd840302ce25640aa82630422065c29084c103ad14860ac843d07f513062dd816708062564453871b042a1c3a0cbc91b0b39055607a84030bf611542dd8167114e000c134824f04220fe421e846103ad03d6248800308aa15540aa80510bf6036c07a81970a42075c01c824d13be13040f4822b015a1a2400945218bf615540aa8051032e000c22a80db01ea07dc26081d91036148438d44c193be07220cbc00308aa119c0ed83df134903d607a809282ab15542fd84550006065c0eb81db049a0554028849113ce13040e4863d00aa07a423283df005a17ac1b985dc8983000c22a855500a2065c0eb824d0922076c2fd81bb0982007c21084590eb60e3429985ea8983065c22a800303ae093402881bb0aaa12442fd80db03b6055401c88df0df2234c2e1846507be13041c0811f02360244299801304560ad43b244c186e6279c2f88057056600b434585de832f115400181ff03ee130404984911036065c233846907c217ec06d855504d2002c127855b070201ac50e811a8ab715542fd8067049217ac2dc45218aaa17ec01d88df0df2170c1b984690a41130622a8491144e17c423388d3141e156c11b81510bde17dc26085e8887b10d421e81c88e3711a416a41218242091a36cc11f08bb046c04380a6817b117402080bc893b03f4048811c81eb059c0a081bb134a00e40e5826307be004c36c80f505fe1272384c215048d1be617383850702046a097c12f0df21c6a19ac909066a004a382c70508661c2236cc4df08d61b6420f886c8c7b072c0e4805500d207ac31e475b8282234c0e5801f00420e1a31ec30908d5024e04983e28bbb1ee43e482930e8515ce0ec81db03ee072200fc01f084115562aa857288ab115450a863c88ab177410484548bbb1774317455b8ab617c22eec2370bb91cd604e89268e5b0994192427d886a108a0b9c17304f91c964a9846a8e2b091c08d470f8076252a199c33313851bf61c382b9907a0ae236cc2ff10691b4e04d814a8d13098c1f0464781fa0e2215cc9d10571182e0ef81e5084517b6233846111a610821a7c34f019a031c39a45e18252022c05d45df8eb61f8c14987f68b230d8c1ae86d8866709441f2427d84fa1082166c3a9025a091c0458a0c84fb0b3400889c281b301a40e140038006036413e82eb81420c9213ec05101b2000c431827c81b30364105805101b3124406c42a38856108a11ac47f0e29036611a82a3006a036410486e708aa14f2151c5fb01b603642f0427d8b2215ca117c2eb04f906361a0833d0e2505ce210842702aa0b3206cc2350006229c2818011001e0f941f0817301b2119422c810f05460134029807104121154117809b01ce0ccc14e818d045a184222ac2370462)) (q (ReplayFast.packedGroup 6 0x264a173c04903b107fe0308501002503060a480c08243048408f41f784c20c820ccc0610092076446d81f703fe23c408e819905fe137c15382e7054a00344248572801b00340de81208eef01f40ef82068ee325d424240818102219a3b1c3d1135114f60b881da8a730f344d340db901a257a030c06101b614f4118820b0a7114f6030820b0a7917b62f6877681b7084406d4615868e20c213ac1c10482084409982751155100e30a875908061fb2187c397061d1d563bf82210ee11b1e38f87d68597066c16546c38842109c0f5868a8cf307a44d6461984b614a230ac76310aa1d52304c7d70f8e10543d0460386de2172112c35b0cf1066601b89968313014c28641538fca1fc414287f880ef06640a98189103601dc11287808b9b1734118822d0c29173630182370d8516ae2d586c7046e18222d5c231045a18622d4c5a9045a08dc2e645a98b5208c42d54947885e1f52487c7510a75164e10885b4810700a40a1808286d30da41a88592920715c435c4729900206a2063c0c9018e1ca2427c1c103ad1da60b5821e831300b402a818883e7082c0f9432d856a10a2046c56d0489017e3b4808d00be13cc373432b86560cb43bb46278092189a3f5c3cd12791f6e1a080ea891b11f41ca848c8e431c8427f42f985f2115a3ecc8a506da11a445e824f064102e61d180b88f5300d40e945618ac219a23a8c44108411d2e0b180128e93016c124406d80da243a390c4a506311b8640289028aa3154411c85c686af0d5c3704571847215c22fbc56b0d65161e1b1865282bb05740ac86d907f50236046810c866311f419844f3855217da231c08108c511a61b6875a83cf0ba423440238046079a094c12909e505ce0b9853686a7161c1a945df849e0c920e2c823038a0b522c4c00f0bbe02ea147c7210b120a3c14582870e951c863908749052a0a443a847498fb20a5c3a447218e421f6a266c25f06b21ea2253c3631382132c26684d5094e27bc49e4765926e245a35bc2f308ad0b361cb82cc8ccb0c5442746598d6e08c4332865884ff09fc3f84665842219923a9c3cd07d91c8e1ae87648e431d4c3f5471f8e3e1c8421987228e3f10bc218871e928b0aa413182d688c70b8c231433187a210cc1f742b380a20acc198493b8812065a499c42f1392250229dc427084207ac22444ed89da113a273c4310a750c7e18f84e6810b0cec0428a24921b0e444f8482584ae2092083c107021a04b41c344e789ce09b2473c01107c609b2018ca0300622502472c04f00b2052216fc3a107960b7c19e48dd80e2012a093c0b5067609e409346ad93a61ab2464c42703b20ba44a846ef92de1bba0e3c0110386071c0f5897e918b07040ec488985f2113a21cc43911111e4613c83f88edb0dac1904733801e028a395c03b05ce1e4238cc7190eda03343994719818e0324395470d8e1a0e5c38c470984221c223a9c58905261d4a29dc3cd0a75229e14e87e6914b0db41914897885a113a445c257053a0bc218bc347062d21ce04888f0862f0c4412f83168837106c07347ef82660eba3efc1c1084d1dd61568426869f05b428e40cf869e032c06880ce8eaf110c22482e9084d0eae1f883ab07ca102a0dac0810369107e20f86d8836b07940da446388c60c322eec0790bb91d36177844680ef01dc01643bd877a0cfa39cc043023d16262c4874d051a1f7a2c4c28505121d5a1b2c36506ba0da41b185888ac7158c11c8678888b07f43f7418f888a063a397c72f0e7203243ba472f81a21cba222c445036102e605c833890df02d41b9417982f20762436c43507f5217609d83ca875b0eb4114806a8ed3023408347278ed21c9a42ac28d050a1d3a428c0a10a29213604d8514908b00d401c890c82f300240bb81fd02f10dfe14f894506fd08a602e8228907b00ec01c8428884b222c2124835806a00e40eb482982d6165a412c479103117de007838d0bee0e1a40cc9651281204616c82d504ae0a7446e480383821dbc3fbc1d900e701cc02547ef82d607523f1c401104610820bec50301cd00be0be802e8f6320341ed42cb8802102a03ac2cb00ea0b7418547af83f6076a3d5c38d10220e1a3d4c8cf13251e560b883e28ed7099c190476584b2200a3adc0b506751c961ca895c8dfb250c1ae89648df30b2c46b46d983d60722354c2df05011a7e0c281aa84d7002c135468b82ba070a31ec081061518be02980670615183e146876a8bef04b408345ef801e09aa2f6c2210f2917a634f81230231177e029850885070b9412982828bbb067401645c390f206a22dcc085017d167605a80ee8b1f027c10f455b824e151613c83fc895712ac246453f85ee096c29dc44f09a20f5a29ac25d06ba14a64b283dc8833215420c452192c6121228ec40507c5140615a838689d725bc01888ec89c720040d544179396105a24bc1b91429079e01c81e700d511a620f898288ab01d4165804a886f05b41f240618a6a018401182310a52084451a432f86220cba201c2890fc10ece29d848485e3012416b42cd8766239c24642b983fa05ac0d841f9892e27f20d1c09f124d000e0328067088d00060018409000200160b783e28003000c0028001009205b435440018922000c00284090346000207ac03500760b5a000c00101ea000c20481f907c108be4b4875c816f02dc19d822f0671) (ReplayFast.packedGroup 6 0x259a20ac7fb0f4610543fa44c38e2e0e6438e445184c21b9a216c25d1312250a1d9c6f7085e11fc228433986de02d419c43a789aa13944a08a0714410d1e1d38251071908e610884f3004106ce07e801281d308c407485cb02fb08c4074823902fa287441482370c1905f64c380e9846203a42e4834681d30d1c0d9823902fa0dbc074813f12c2026c4ba811f0dd6082c42f43478462187c11885b302fa03a41a381b304720dbc216813f0bf6255c32d835d069e10bc221878c868f12440d9417d868e05f411885c882fb0d1c07481b3047204fc04d89750232047c47a817c868f08c42d9842d12ae08c43278311068e11e40d98239098604fc30f88f1011e0eca261c42d0462193c4ab851908f20d1c4b6442d847208c407481b313a20c9e42089ba81d306cc11c8575064e08c426181b3046208e421680e90b5d130e26185fc8aeb0c9c11882390aea10b4319457584620c9c2ba81b3047217342fec42d0b5d173609f809b0b2e04640af88f50fb6278a261c3d714390c9e1938957133a11d437e4327836608e40d1899d046208e40d985b306e2210404e864f104a0c9a0d9c231143a06cc1188239085b08dc2e488290bf906ce21681b313be17ec356898b09c60d3c32d865710a60bec2618896885b10b411882390366099c43189d083671ab41b1842d0462245c27284d50caa262c1e789411226095c0af81b30b6510b65058231047210b42e488cd143910b64e18a0b0462262c329864d0bf6192c1a7842d13ee195a2bac4790b9a15d4360442d8bf6138c1a7865b085a195a4e1ca0b046208e44e88841013a28744e18a0893a316bc4e885b29417282c1188a290b93082c2e44a29847208c45058a1d105208dc2fec20b0bf9287650a8630941708c42d98a0b0d5a192c4ce825f12ad282e118823910822826327865314070d34500c397093527be1a384c493d70c4445849e982e227b449186e693c3095c4244739827a1ce24d9c36d0641138e2fd834f02da07f44d9840909c503a61b7813f0136047c08c806f01d21bac10581288dd70dbc450839b0df21baa0bcc039006a05e40eb496182e2248c1b78975013612441f1820b10be258401288fc93bf1ab41ac895693bb000424943d7827e0f5a4e8c09f1385272e107820d07ca098c009467b86ba0d4433d49c98a0622640ed47118e2219ec1a6867e938b10bc48f49c392461cb4373496d92da27f24e0c2630dcd26ee09f809d06e227a2466c09b11990e9e1d383888b030d442c048c986f628923bbc8db0eee0b9a410c821007d20fe4ad870f09bd08e615f8231041608e23b1c2f7058d1a6e17d8896885b10b444445c383fa170a0f0c1e1032119e6216891e8b8707540ed88010b85097e1ac825e8c7f26ec17546038746180a31bc23b0cf118d6464842287570bb41d545d58cae1ad228dc5d50a35120e241876283670b9c0d982f08bab0d7431f45d382be17522bac5750ba60d0431b820b0b6220fc1ae86348c6f05ac414820b0b1e0d742e745d38aea174c10585b10c7625d410485970c6e18c40af847b13c5175623a89e28ba715d41a7816b1052082c2c785d50b9e174c37e846f88de1a6a2bac20b041208c411cc2390ae926ee42885e6937310bc3b84183830607d40d446bd84620d741a886bc8f5f011c3d74997932e1b9a4d5c1db134e07624d4c2e711b6269e0fa81c8934b01544d6499b83ea06aa4ccc501023120961a88824932f09e4200499583461af24c9c2791301262e50a8620930b000c3a680c291e70e6c4c141d183a223ca191c5b90645193632983590c991c461ac83470d19040e081838c831f063c0d745fd846217f2360c4770d811c3638683950e21260e07c8647018526061078a2492f311140b581fd09c51b0623c847b0d8125de48a873312ed25d60b7859692e70994106809892df0db40fb881f11490ebe09683ae8deb0d441ae86f492cb015c102496383ca06ba126c1fb005206c20c5c24d03152576132802092b3093c19d495182ca004a0c5c18b03c2075227dc8f709f5249e40f892692970dac05c4949887211aa2b2c2390ac9090e058824304550c16500803e844f089c3d342ff860a0bfc035492b84c6008240ac81501dd159e0298a0886c30c8c1908261103d0d561b0856506aa19ea1b0c34706c2159a086c087021923f61cd83368133026400948bd812e0c92456c15f11b50c0618082c589be0b144ad488784f20cda19cc39b067121ae024811a90d304fc08c812901d5219e21f844100d5217e09f811f0232140c09480e890ab07d40fd806a909723a4373481d80aa20720a2c05700ce0512090c1210239074e10381d290931adc4ad47d9835a221c0d5441b834a106a2f4c5e10bd1018603087d890870184425474b80c21d2a40fc06111790236030808c85670184159472b80c21caa093c061024d156e030855a8873018421c480d80c2217a0dac06103690eb603083ac8fe301844dd433580c20cd21c0c0610701014603080508e1f018438746f380c21bca2f3c0610bcd0c0e03083028dcf018437347c780c228c22b6c0610ad91e8603088428f030184495477f80c221aa34cc06111f915ce03088688a03018445644cd80c2207a257c061095d01ae030806a80270184009438b90461002085c10b07150f5e04d88f084bf097c266846d08de1a641eb44c5898a)))) (q (q (q (ReplayFast.packedGroup 6 0xba412280dd0b9a045e46b8041023d037603780e501ba045c1c2833e826b116c0d285cc8263097423a8528810b0214201410d851e069401240d5802e00ec373810d1302094417582e9048a0d2403dc0d5060e0c2422d807b045d035614780d50049043600b803b0dce09441758375002e00ec373825105d6003c46440df8052050c07740d7868a1bfa060c4e50c7a06ba012c153004a1f8414587dc802f082c00b402585220a1c3f64017804a16c40b587690b1e023c00b819712760d3c491852313d20d5c373825704a2093c40080df084214ec06b842b05c6015c03382ef021a012c31981db110a069c0608131048a02cc19585d0826309140598131063a12ec25a84bd092a201428388d10986247c377413182621d542f6877906fa1bec13986f0826326541cc86be81830dcc06040df82d627a41ab820d134e14f206bc323084103560d387a681671d143e1828d0f95017e3a387bd05261f3a00bc245028a124402f80e9002e1c7c221840b0fad005e01285b102d6163c0a280170922249437384f300be03a42ec8769011e083c106824501aa04c4059871d01be176c3c480d7085e1c2a059c491030607240ea81d9026a04ec18183c901de02cc2ed814f01af097406b414f87661c2a09dc20305a2067c27a8400826b20b438784550b9904c627980e90bb2000c36c81d503ea0a540da89cf05a2176c2e7825701af188c50840d581d21764047834101d2176c21685ce80bf00942d8816b028a005c49286e7092208343b4857912fe017c205853b03c20bbc17e80e301be0f2a02fc0250b6205ac2c78769011e051400b8491124a1b9c4bf842b0ca615e4279805f0f5e0914433813b01ae04c40a780d5026a0e441d183bf071e095c2e78623091e0c6a0a7c585036104c60b589250dce25fc248842b0ca615e427981cd05ae0b5412b84f505e60efc4ed814e81af09143b480d7027605ac49286e70b1e04c406a813507460efc16a81cd0d7a1e9a098c13b018a064c07780b3026221740b081cd059e193412a4161848a1af43b080150e85035e09d83bb01ae04d200bc1450922005a0a7c5cf0c460c6c25d849508a6175a00bc5b1004a05ac2c7824504de079c07480d1002e102c38f84430fd1005e106816b018a0fa41b4878f032607d403981c90ebe1e7400b814f02c2127c25084a30932077403687930bba1cf20f3c0250b6205ac2c7876904de05141068245108a1b9c1d5836903ce09bc12281fb0b02108412982b10b920c2c2e6458183f609bc12288670276176406587828757102c0f080df0f0d079e137824503ce0da60ed88e3136219342e641e783ce10841298401033e0fe20f3c1fb06ae09bc12281e7087e219c12a830b0276180c1d58809035a038c35e878486af1fdc0ea41458b621da4012816b0b1e08341228369028a124c0fe844506ae03a40ac81c9040206a403280e301aa28321abc44502d607f42c7820d0ed209142bc81bb09ee06440d480e30f4e16441ab455388161b1a100c3730e260ea4100438f84aa0b4c1d58809039a06aa068c0cb01a21bfa1b4c5b102d6124c0fe84450b7a076c20388e30e510c8e29d806705de228c1c742b981d21b8a0f5c91b0dcd07860d881e10359051636084f3000e1b9a091c42703d61082068c25904ba1bb2065c25b04ba1ba2052c3e50e1e1b0a04cc5790d85021603b83fc804b082c012850910f201e42d8816b03b5009610582db004a16c40528768804f048c3074025848a0ae42d8816b0ed21244106809901961cdc19081f7004a1cec04283230c1a154c0a288dd10ea076c4488027033e100421580d106d21652068c24501a1154e2d880cb0ed20c84012808506461cbc2a9436988ea03341b485810b730bdc27640cb8b620ae41e3876906d616e412287170aa50326065877b01921d0a068c0cd0197032c0688730819b1f243a1828d0f81031e0638719019a1cc239fc16f07c91cee44687aa8e6f25cc190471d932e06843c845af80aa064215cc5af02d61bf415c84928e2f1dcc0648736857305ac2e1840705711bf6284887900f2076a13bc08504a609dc13c853a8503082c0e3c6e7038e1baa0f9c36506f607cc140872710361e9a2bdc5a1046215ea37bc70f032916be10585b08b0709142e64281860e0dec1b285830f91036614080d90b5d1836205860d0fb11bae32986e68d8313cc11480128cab070c2cf45958afa16543be40cf819e15f2157c133133d014607c82af00a10a560f284430e9a221a101c20305290ef642d83bc8ca70aac213435786ae1b72326c1b107ea06a2286c50d067d18ce319833e880709bc201463381ae0cda307c20f0175080e101826c89cb009c43f8294845f139411745cd8b9a166e2cd828905261efa2e6c7b70e7a0a343da4297929e14ea14ac5cd052e0a541488758852f1d3c14b87e088a32144228460d83c206c22fec84704dd17363f287f905261d722cdc73f050a1d022c2c3f30351160e2c2859b05ee160a2d7c8230b5d172e411873b08410abe157806a8b0b0bd417d85848b93069c0ce83fc8af300ec15586e68aef15dc1cc85788b671c3c21345af8e7610a20f3c1e705561fda0f5c1eb0385167e3ab84228b17234c21342218f3208843bd45758e76095229ac5a30b16167c23a85348a7b082c4f4853d03aa269402540cd819a032430744e592d2) (ReplayFast.packedGroup 6 0x5c0508005010b0d4c1bb82450fa5006e0028017003e101403a801b0dce013c02e88511212142413d837704da0a3c185891b0c4e05f429340758136165c09f841a8037083c1228005002e02fc00d824f07ea0fc4175835306ee08843f1824502fa1b2c4a386cc8037083c00280bf00161014122801f002e006c3b4821f034a066c165802702fa23dc03a884b06a60ddc11080ce80eb013408f83c707920252015c01702fa087c0af8769041e02fc0058245003e091c08c89f50792212c2cd80c706a614d42c685a111fe1662013c20f017e002c21f8441050214044cc811f0e4e235c026858300a609442fe8247070e0d041c8849b0ab9006e1078005017e1014122801701420d4c1bb801b08020684013817d0f821d0c064828d0512168c2bd89330b49009e4bf826f0b06095403a82dd0c5e21c415a87148037001400b80a106ee0d4c10780bf048a0fcc110801b02fa23dc2be85090191006e1f9821d002e02840058405041e083400283e9003e064c21f84410a02006c51782b500d609542d9826f0f5e070a00dc413048a083c05f80a106ee0d4c110821d0016083400d82810556137c37e83bf0e5e15dc3e8401b848a0ddc1a9826f04aa107c3cc801b0f3d0016105801f002e00c405d80d5002e007c0188027041e1e4413c89930a8a07bc4c28085000a00aa042c00b05020aac1e184de8057264c13c89010786100c04283bb00561bf40378189067d00c648488a107361b9c12989db1305009e00f80170176009c00f8405002e240401886e70a2a20f4047817d0a9a150428f854906be10b2018c027003e101400b8901041e0834122800b04f2264c200871d05960d040bd821f077a03444bf89a902fa02ac19f871707220ee42be85a30b4a16842cd8030815725fc0be82450156178444a811b01ba095416781230166121c15c86410d7624d4254822281bb094437c85cc81a309bc2c183b90c5e1432013c405003e005c1f880d5004e23cc1cd89da804f009c05dc09b06de21a2013c00b041e240451280d1004e0eec19f4027841e178401380bb0236019400180490d161baa06ac2db0dcd034613782450016095417482bb088214041e183bb067e178408d88790b99007e105801e819703fc15a838c811701a445c40578082142406a4045807600e412286090a99007e00b80d1002e124c00f804500ae05f412280cb049e0fe437287d680df01bc04540cb82fa091417583e70dc604ec065879101ba1c12065c71306e604d43dc405780ae10844bc825307f10116249801f048a005c203811100ae05f4065814304a2093c23282d5008a04b40d285970a11050e24980cb002e044400f805702fa1024203824505d61b8c09d870504ba119416882530f6a173431c83eb03421e4a09dc7bd026b097436e40cb802e124c088801f00ae05f42048407048a032c127826f115211940d2812d8dca048e3e287cf051a1d1a065c17d048a0bac37180cb0f7a18e4219863a80af003c008897f032a108c15a80568223101c088405783860154032804d00ad04361e683ed11d60f62060c7030e0101ee08f806f009a074402a818e80af091c09086d30235007e00b801f00f6015c06086e7049e0434091845f05a1048e12784fb05a1015e00b805701a31b9c060c84d0ffd015e00b801f00f6004412782eb0182048c0be824f05da091400080d100ae09e422581e50f49048e27b8195022305ac41485c28183005c00f824f05d601ec12280c102fa110c13c805780ae0802060c01f049e1cfc00b80c11052007c03d86c28183044400b801f049e0bac00883f705da0dec3ec80c10b12218410e81f28223007c1f8840a80f700ec12986e6803f091400b801f00f6124c22c845f05aa137c168803504ae114437381230d1204d42cb815f0222146c3e9411182fa0d04096838d022209143c3412d85721904096897d0c8904d643c82e0825b12ec26c898d0c75048e008800f024605ac41f846311b5043607a82f1038d01ee00b803b0dce004420f801f09261114155817d04a20bac122807b12ea190415c845901bb09743dd407b802e00ec373825105d6124c122837b06ca1ee43e0828508b2117c3e64057870e0e3417783ae8083015402b8448803f01041228017003e25d44148597041a124c0ca817d00f617f409a80dc80f7005c00f804109260914414820d032a05f404d897508b20374137826b108218a423088f500f606bc07381ef032210ec1c040dd85d603443dd40958bfa043203dc06f01ca047a012c25503d5007e00f816b041a124c222843d0b85007e00b801f048a025403d8847000209bc1178813004901ee423845b08120d94137828f0a12015c03d4095812a037208bc1e50409037600b801f108e0c1c012800504dd025600b801f108e01041b2830701ba0694284821f009e015447b8095041a1b9c0e185b304a9037612280cc803f005c3ff86e7003e05ac454837a803f0374249800f0022005c1bd837901420bac00f86f713ea0cfc4a9812d009a052c08f40dd8926010427b843b01b9007e01380bb003e047a06ec01702fa101c122837b014222a41fe85e900ee045c063855c81ab03540f7896281ab11244b2818e8083005c06a8597013600ec373825105d203740868309008200a407840dd802e00ec373825105d60dcc00b80d5013620a401d86e704a2)) (q (ReplayFast.packedGroup 6 0x46623a825b06c614a2088c11104120462050c3990141048e23c89ee8233164c08840e78cd6039c33641178e422342088c111022b00142d44111822203a2089c2310c9d03b6274828512d503ae21587e281cf097403c40dd84e21002028c00b00a102de00780b681b30b2c20840cb8f3607fa053c47f059901ee03d867681430c541bf407b8d56097c343407986ba20ca00dc01b0b7601e41a780a107ca01ec4ae807b003601e403b834f06b615541f2825707c605441ae80dd11a202d427f850713921294267831d011e03b41b785590be101e603b807b0036029c03c8145028502f64ae8320814f006c03d8077014e01e42aa40a780f6006c03c8077017a25c41ad85bb0196029c1f240cb88ea26e431640bd80f6006c03c85bb00ee0f94053825706b6037446881530c5a032431240798b76101406581850abe06b403c8116803701ec03b801b017a05cc0a140bd81ce006c39a89dc80370f9403b801b0276006c03d8077014f19ec0a989e6803701dc06c85550ac6042405e8477090a141424a801b0cb219e42b8401b80ee03642aa80bd092605bc00d80e7144e095c03b80d90aaa02f40848477090a13fc2528505092a12c441780a702320f041e38337029503660a7812313e620bc073816f04ae01ec03b8001027e054c07883e3090a103c27f84b1094a12dc10889ab007a03ac06c811481d7241c09f870f02c20e7c1c683bb073a044c42a822701d5048e0738001092601ec073800102de289c48d89f3105e095c03b8123027e03c408c8485011e1c3c27f84fd084214ec25284bf05de07fc18e813482df01dc4c5416b842218820b0c70f070d054e1b780b512b209a20a7c9dd01cd03663b180d88297199c0a580d8823320bc08f811911aa108429d806705de18aa0a5c91f018e0b0a088c1110b59051611b8524828725741f240a38066028a073c07701ce16d209dc35d0ac904d636a8a2b0db6199436b412387ca0dbc00d875a81e311e423b869081830d7406040e7842201ea06ec15110660b22067c26506410336078886f01cd032e202869e814b004c13c833e814724541b58733016e028a046c6430eb501ee03b80a500f608c4046800102fa179415f864b0cb60f941a7832704ae161c06585d4811b01ec0528077011a0f92065c0cd0d59023641789f302fa289c10d407b80f605f4052407b80f601dc1f28257011a161c2f2864b0d5a02f406540cd8192214a065c65b0a3a032442985d4811b0f9412b807b014a01dc23d8233011a032c4e985e50c9602f424280c90cb5032e057884106c615a2046c47b07ca095c03d80a500ee000406e848509fe14142588495019901ee052817d0246029403b891b07ca179415f851d064e02341f289f30a3a032c03d408d92ae095c046835d019d04b607d89f4822b1a8433b8687022a1962065c91b07ca023428e882f13e61954034870f121d023607f80cb011a1e82091c0010149045640589ff06310326282849509fe12c406440dd80ee2682068c66b12fa19ba057c3631431029603b85fb022a034407480bd0a3a048c06e810b0f5e0d0407483e50a3a006c1318267123601dc31a80a50376004c15f89e7015e0cf41d183a100d503761f2811504ce0374091c0e90a3a02f41f2811504ce034412b8077019e042e15688e10fbe14ec1778067021501b60e08634805f00bc036411581a201dc0748111900616d206ec0770cf5036636788310da1035625882a081a301dc2d640cf8cae255c328897b10a5033607486ad0cb6192c064c2a11112031e14e80c680ef01dc491820907ca179c06689c10191033600286068193082403b892307ca179c0748333084210ac42b40c78856108205fc877023d01de10583e5041201dc07440bb86ba25f2059c91b01d102ae11b83fe814b06fc31a40a1807200d4027805b03a5026611686c8802b1d7400a8766802300444fa409586060b52042c533113a046a03dc65500d20a5a03bc91b0dce0944361407588b225fa037c00b04da03d202fc4230072043c00940058412001202bc419112d01361e683ee808b0bbc29d4031889e0bcc1d3402b885625fa013c4f906410096424825712bd007e21589388037237c2888420802f24bc16b4005803e1244002401180560482002c20b01aa0044002801b0886005c0be8245003e1c7c2a9863f02de25d410f8027048a05f42bf8641004a0d7c1bb87d4804f05bc10f89ab022a1e22012c17d048a19042bf835f0faa1e241de8827078a093c02f401b800a007c00b8031003620a404d8597027e01d404c807a8037005c002891b0dce009c02282b502d60a0410e816f0062083406c840b004a006c2fe832d00de072c40781ae804f005c454820f0062001448d86e7041a091401383e5014a0d4c1bb85cb04a2108429d86fd05c60332013c005041a009c002840a8063005c48d801f006201142cb821f002e007c018800512361b9c107820d004e102c1f289ed049e0a5c13b83bb0971011610e816b041e048414089f5005701340298246804f07843ec85af0a11006e02b80058416091400f80170036001409f8786800b006c00b80050dce246c02e805b02fa111c0224005800a006c04a80270bbe0212013c095043e05bc3b4801b003e001400b83f907fa07bc03b802700061d344e783870055009e10f83fd00ee009c1fc40958036) (ReplayFast.packedGroup 6 0x13f4402850509c207f400183d3035605ec0bf83250bde1c3c210842b009a1c34244407582c60c942f7870f0242073c2134047890a13fc26a88ed0c3219d2021c003015e124c0fe88d109fe13540218659122625040af825701c606c2021c1c7092607f4001804311820ab445d814b020e04042b388831291010e0e3849303fa000c02181ab02fe0742021c3a9015e234427f84d5038e124c0fe800302be058c0e5881f064a095c1ed83cd0e1a1eca013c7230449000e001802707a620aa013c209000615540018027028a0f4c0218075008e10340a889e704ba11d4468881909fe25c4252843511c202ec1a1407588d2103413c8020808f000c00e404380060b242f880af140100c644080208057089416485f1072e129a013c00307a6104200ec2250be2097c0a84003803a12441e9840b003a000c00280230ae2009c015856506ba287a015c17306d607dc0104027800a008c0b983d30ac60bdc12d802b02221c8c49985650cb2252c1b5876d004e084443e85ef0e1e0cdc47e875107421f1a015c0050ac6096c17b83d302be058c1ee84d909aa1414277844f0856234439189c50682159432c89770f021082011c18506de17ac10880b90e92049a00ec0050046279c00e89190eca159200ec211092600ac00e81fd0336075400283d302f2056403a80208057000c00e849307a600140bc81fd0046279c018802b03a900c61098215042200c4232883e805717ac01086370056215a018c005033606942f582150111008e00e8003000a008c0b9891906c6124c20381fd021223441e684770a0a138401881db10f206a40bd833107de1964215803392fe0082018c00502e6057c4f1865903960082011c9b300660984203890b00410076002801d035a001400e89e70062000c023840703fa11d424284ff094a024c0ed81d50086025c03180f9127e0e9434c80230bd5018e03180d0812f00144f38475090a13fc26a87eb0269024e00289e7090a13fc26a815f0c320f74031c25d0cd5011e00180b507a6102c0c282110bd60854109804703ea143c04980590149011e1e9840b030a000c05a8213042a17ac1088063008e064401080a504f21334200404787a6102c0c282130422001400e89e70006057c33380470a5600840528279099a0362023c25b0a520f7423684db095a0bdc29f82990856037200ec0310006001442089190ac60d8c12d80ad000a000c19483d3081615c41f4825b094e0bd41b1847511a20e54499852109fe007406a40318006001408881630336069402382110bd6085401880898152073406640478222057c48c81190ac500c605a836d01de239403040038112011c0e983d300620c040018031000a1b7c044804703a615c446889a30a0a196424a86b7027100c60448491000a000c36f81d30112011c4688505092a13fc0b9804907a6102c2b88185006219643f1842b088210fc227850105e6047c04b4089800602240e98047000a05cc48c80eb0aca09740c1840703fa03c408488db090a0f340af87b0830700141e9840b0ae206145098937085613fc3f1848508de1962075c37903ee124c0fe88db02c61bca023c003000a158c002800304b61b7c02380ad880e14e40844047800a000c12d86df07a6102c2b8818505ee11d4499877101d61962001c1dd03a60f4c05681eb06020f4c0ee81d3015a01bc002867b03d60784024840b030a234405884ff008e13540fd88db0306000c1c5809483f700140af81f3922619620f5c0ad0926119416241e1834e069446d40b180ca090c0588085045502b60248735013a119c47888e9026e02fc0fe81991252066c3a5856d015a22cc11541dd83a600140f08407030a07ac39a867b11a213fc26a80e703de250401481fb03ba1962014c18509aa00140f9815f035200a40ee81ef128219620f9c3dd03df097412d866a81cf001439a867b11a2141424a82430cce115c17b80e683d70784203849283cf027439c41e183c2001407882110cf6039c262865e83c3074c1e9840b092202740f081e5800a02bc07886591032095c43141e188b2108442c832483bb246c43387e28107020c32c4031885e00c2041c4750fc610ac24540478fc6110421f830300d62154023808283b30dc40fb8213124d074e002859281c70c84071832483a30854009826112fe0aac2ba41cd903a22720e5c65304c20aac0e782d6838f02bc088815f01e2121427f84d5037d009607885650ae204241aa84c5090a158c27f850509aa125401241c38d561a544f58686829f1a1c012868280f703c438884850a0a125427f84a5029e01ec262866d0cea0c441e68472837f23b42e041af800a04440af85c509d617020d6c5650ac6097c48c419180721ea209cc91b000a137c153819f027206420cfc04908ba23c204bc1f7120a23c404b86f30e9606560df82e68323140442a81bb1251047e16c831f023d01160228420831f01243bb82e711b623c408d81bb037e271c0438207129a0b520c4c8bd0e95039607180e511e105f632380ca82df07dc379416191a2141424a84e109fe135423a83cd12be13a4218828507d9054e33182468007000c0da89cf09bd01ee03d82f90cd5053e346867f062e19c2063c725018e24b20a5c2ad0fbd017e21c805e828708c42ff40bb84ba02ea08ac115131d04ee47686e109a504d6353825f0d05))) (q (q (ReplayFast.packedGroup 6 0xc347873500f61ac4035847f030a10042158051090a141424a844f04260bcc41f4085800616fa03dc6f501ad01ae00186b10d5e1a3c001806b0d65010e17d834b014d00760b5807b02da0d3c021801b003a020c48185630d2e08d421882f7089e20e427883910732135c35189f90c8e196410980ca803b05ac03d816d0086006c1a780830d2e0214481856305ee007432c408582d605b440185608087124c03d816b069e05b404189030aa2010c21888bf06a60ddc04284430fe609cc34b89a30cb1021609c83c9033d020e08486b480f7000c2fb407586e2033c493406f86e21daa035c35113ad018e4b88225053e1a8a028c0030d650136384811a80870a0c3548042808f0dc405e4045846e17ca021ca2305a1000e1048211000619a2019c9331116105a00bc017060d00c61088560805f0aac178402d86de25543ad402b842219a2014c1fd00c5009e0c284070ab5006600c869a804b208c0e282d6804327c43ad88df0089007644b8019940a120a001c209131608240014015805a1672001c003002a15540b980190042007400c8015021212442b880250aca0d744db402588ee1db412b843102c2257c27384d3051613743a9401d803200540b9855500060074010c1850ab5007600a891906c6042442984ff003a24dc2b2401d802a042448c836310a613fc26a87eb0ac6141424a8477079a05cc2aa8021003a15c40fe88db02be278c01283da804300542a84019802a000c2aa8019030a00843ec40258cb2095c0e581888043005436f8555003206140af88d108ea13f44f188050105006600c8491002a1b7c08483cd0ae2214c27f850509aa138424a80ed12bd006600a855500060d9c00c8185092615540fe886d0356174c32c4019802a0d9c2aa800302120f3442984ff09aa0de449e8563004a159400c825d03fa0f6c4568020804b2464084836710a613fc26a83cd127a158c1bc8505092a05cc2aa801d0ae207f4010816f02c6236a010c1470f15007617d8456803300942a8401580060f4c00a8019028a007405a802106de009c0a8835d04ba1f9413682790675009e2ad818700c1008600c85f1003a0d8c010876502a100862f88145116e0e4410984a712de089200ec01d092200640a2801500060b2423c85f1069a0e5c242880709fe10ac26a802102a200ac01989711282095c431821107f2057411c882307521052010c479090a13f425f891d065d007600c82c908f2051400a800309260d4424284ff094a0074044837103ee131c0c38360803b0d4423c8225024618640a8815f0e6a044200cc01500060f4c0c28019003a05e42ad401d800600540c2801903fa06ac0af886d092202bc46884ff09aa07ca00cc015030a000c00c85450bd608441fd81f1004201641244019802a061400183d30926074c39a801907fa208c27a82f08033005424981d3120e1cd433d818500060fec1fe82ed01ce234442a802909fd005600e849107a6005400c8145006200bc4208075004e0542017c01d002a0dbc05b801907a605140188003014605441ae825d0fca239c0464019803a124400e8015016a0dbc06f800307a6164c420813f120e0b7c4f883a300d60604026833b0bd6057c13888df09ea21ec34c842905e2006423b810d0182011a00cc6750e461a0a00ac01d092203c400e802f002a0b24037873506a20544242825d01b5005600e802f120e04fc062800303261cd433d8043009223c408d809111a213fc28284d509c21254028815f11b60134042801501ca0064473870f107e025417e853b01ee26aa00ac193120e03143f2801511ce067438780b10129010e00e802f0e6a19ec07881ef11a213fc26a895f0cea1314341402f81e20074001802f05920d4424284ff094a010c037827300f602260a8825d0c2901ee1b881f704fd01be11b85f4808704440af8046805f03c400e80c500060f4c0c981af0582010c01a803b00de03d416a837104ae0bcc29783510ece1214017829a808706bc021867b11a213fc28284d509c21254028807b010b0f5412e868301da1a1a03dc95f0b810146028825d07b9014647686828087076400ec0430b26210402885f1003a0544024835900f6234427f88b109aa1294238825d07b626bc0af808f033101ee2c980431082014400e814507a600c403ac18f05ce18dc03a40518b26010c1e9849303fa05e402880639252018c0c081e90bd5018e10881fd11b6058c49481c9042a00cc22f883e80a3010c2c9884107a6124c0bc89e703fa000c23a848509fe1294023815f049a025c0d5806302fe01341598051066901d62f582130315017e169852a809b06044cd404387a603c40218009000e00d4026846702f21c4403d8485107e14140e182f311b10136026804307a605e2026c04301e202bc24284ff09aa242c0264043808617c4164834d01e20c3a026c11102be06fa021c0f10006010c3888593009a07f402f88db02be01d44f1865880eb07f449480490e22213c0dd808506e61f4a02fc0430e22000c1e9837304de07bc3f2404d8b26010c38880f1090a13fc282849500f601240e1804d13c2233a026c505092a13fc26a814e8087010c0f28043092607f40f3809d000601344788929026e06ec17f8948809b010c24981e7013a0f4c02683250c0a21f42f7805e809b0f4c026821100e9013607880af090a) (ReplayFast.packedGroup 6 0x8dc013405d80fa24a2020c1c1004a010202dc00303c500ee02d8475007601940248359136a121202dc03b000a020c1ae8003022a00842cb815f0076001409880828077000c23a81150042210401d800511520bac044815f04ae14a201dc003022a008442080491406018201cc0390076016c02e84248123021400180910042027c4c84091914a0082046c0630d65021642080208083108c2cf80410109022600187fc803b246c00e4037806e0c12043c0030285020e00180aa8103000c32b4079800616a2034c0030c95019e0018556803304ac00c405580061942029c3d11221012600186ac803b007402a4047917e006a01bc013104100d621786588067000c28c4027845a009a017c2610ad9004e50a820b00261244114802f0296012410880e90b8d00c60fe803c8027004c0fe82bc80270864154803b1086004c0ea402f82060b5438d807905fd004e0de8012801b10bc00640278006009c32e402982ea165a010c035006100763ef816704320ad400940178626008200ac0030cb500361e7804910220bcc019400b81fe020a004c00312ae001405540018002003449482e702da002c004886b006e0054478808702ce20fc040804704c60bc40248945036a23ec200801c801b0024478886b010e003401b8049002e011c131894505e208fc2b788f8802f000400488f110d6021c006803711b622fc1f1802907ca098c44c8013037a005a014c8db03be002443588f1010e003407f89ac802f091c094805300ce00542b7800509be02240cf83c301dd0036006891b008e0654009400d84c600ba004c9dd0012246c02483c9028224c40dd8500801301240498137027a27a400b895b05aa24841318029023a00340b3816d008e03ec07e808d0cc201a4494800100110036024811d05aa0b9c46d81990efe1ddc152800d135603ec41f40298002024c06980e1027a01244f4801705aa256c13189210122011c173883f036e1cac09b88db0efe0b9419e82a5053a099c09f818d0006196c356865100c20bec1c94017812a00a400180168053024c09f8001121601240148091017d005e049813f0002242c04a82f3027a04dc024809705ce236c45f81df095e203400b82570d5a255c4f383b7099612944be83870ca1025e02483df008e1274313409584c60f940b6803c81270004018800502e21dda046c153128a06ca044c30d09bd021630589bc810709d445a407d88c222aa036c0030baa01b4002861a80f7000c04540798372075a036c003013101ae00185aa806b001401a40658006255a031c00313390186001805f82261a5a02cc40511a5015e44082b680ab289c0e083e500da1dd4401405182e201da027c00304890136219813a808f059c009404580061792021c171007b000c2fd403580060ec2018c003098100b600180e88057096c48f84d107b9009e10586ba804b0704329856c80470d3c3ba88e1055a042c0dd889f09bd008627f84fd096e20140634019847a23e200ac06500a6081a005c06910c9002603e8206800f015444940038412008400c8003002a0094011800b000e00240164003802a000c298802500b2009c0c2855f0422142c2f54027802a001c005800912aa02d400a805d00b6016402783ad067d00660108019002a241c2c940198032005400185310002164a00cc015003200960a28536803300540058019030a009c00a80030a610066012801512360174027803b006a0c3400c852f0a5a01e412b825900bd009e20284c6803300642a54025802a119c2c940198a9a150c2a780190a8d00861048030803b103c344401584120084015801d0b2604fc012836f0672167400a850300a60132012c021005600740b58593000600940008043027e011423f8047083a0d14013822513fa0bdc12c84bb097a12cc28382c3058e121401e86690236289c07f8062804f084409f8049023601ac495802712b6004c1e18815128a04a2023c003004200ac00e80470049008601089dd0b2501161648696808717e435c402b803a1552014c1550025009e0b383e4804b01143594021803a000c0228050803b00842488021005600040158025004200740b580030bee1a94013802906c61abc33988530a0e133c2ac402b82d6008449d8084804b0084012800100a100960b580211276000c2ec402182d60084015816d004a006a015c02b004305ac2498593003a01440108043120500861a7836f027e00840cb404382d6010c2b18051069e020c218847d0b71010e0b5802500a100ae00e8493000615ac358836f0046084c35780610d0210c41ae890d100d00964958436804316740d381a5034207542f580210c6d007600e849102d6007449d802500061a3c50186a4804b05ac00e893b00a100760b5802502da0d3c015801b117e007433d80430cb2268c34a404391a213fc252804300ae1a1a021c8d109fe129400d80430d06015e4ea883080872344282849509c213fc25280431062095c02b8658803b00740b5802502da00ac00d88bf092619ec1a780f1042610dc12b82630026121403584ff09fa042c25284bf00f61a5433d807b13ae1a4203dc8310d06056c33e406b827e21ca021c4830d090096021802500061a3c340807b0d6623440fc86728087010c00e87350109010e00186b10d1e010c3524025810a00740b58493027e23c40488049004a)) (q (ReplayFast.packedGroup 5 0x4e00d820b0126003c1e781790922084410b856d02ee101c0098279055e07b2009c05500b201443d684aa800f082c009800700460064435402d804e00b2003c12500b6013c2488125000e0524038823b03ad001e003805f03e207a423581d5012e082c0af815702ee003c20380090846013400d405f804220d403d8380800f1244092807f0292223c0f48929000d00be0118093010a05e402f804500260ea401f802f05e1017e0228033010a000c3d6801b0126003c1e7806300be006c02a8059062a0a7c44d406381fe025200dc0270036001432c4009801201b202cc009025d01460048a1a808f002429b4045801219a201dc0090cb900d60048610805b002430940298012178a011c0090b8d006e004861c802f00d400a400980060022008c27503821f7c12088170422086415789db0185003e0358005011900260088029001224ec00789e4801303a4008800f0052246c00b8023003600b400a809f001211d412c82f706ba14844fd877104e2020421589d8805b059403a80208047005c014802300de0082011c0290022003c011835d0011008e23a848509fe12944f2802300aa10dc12b897d0011005e007802d002e11ec0248363090a13f4402803b106e0e5446380548077003c00b847b00920d8c2428505092a00b417d80290022113c2158421007601642188080807700a4007801708f601241b184850a0a125401682fb0022006c0b6844f0856108c0b28021123627ec040840507c205341fd8257103e203c064809d0b6d005e007801706c6012200bc02d001e00440148017003605b40b2804905f6246c46887970a0a18c41ca849500aa113c215810f0fe1005e01d800f00920024468801709fa015440288c680770044014800f008e05b430f402d801e0052008c045001f082c002803b00120d7401480b3005a126c1c88079000a019c03b816900a21b9c0be809b00fa003c008403b800a009c01480510c7e169a014c06300d200a4002803b004e0084118808703461c8c3004029800a00ec08a802107ae00a2034c0210132018c051808f022a03a4004823106ba01a408b805511861922051c03b022a04fc4f288f1001201a63918068813f00cc00280868133018c01d80990229018e031800500d5027639688cb025a254202ac0270006027402a8005142d027600186c5045a1a8c0028616801b003450a40998e6a0082020c395013100e601c8a270081026618984aa80bb070402e409780861e540494095868e22ba049c00309c5010e2048043012624944e584090079024e00d8409004e00f41058610811307042c5408381161fba03ec051000602cc14080e8804f) (q (ReplayFast.packedGroup 4 0x4428b870707220e1c14e82f7082d004627084828017006c00484310066004402a800b01220192008c00900220a74507802280231a741c8883a80170f4423e89cd00a5000600080228007008c0018a0f00aa124401780650092006c049800f079e084401d84810081000e0018491042e006c049800f079e0a7401b803f04a60e441c2869d04820844004849700761324240801e800f011c0e0800b002a000c01187df1156090417480f70ae623bc003400b80460044005829d0fbd004628981c105461a4c00c400b808e002c02a84b7076a01840428065070626fc0798049004a0042005c14b00150066108803a80270bdc29f846d09d9002e00988c5001601cc3b7401382be00740078013115610ac0154013806600140164007923610e2001c003000e1244105802e8007001c04880030922001c009808b0496020c00c804b00161f7c15b824b04a2012c43180208033022c11d8013109e231410581fd047a109c1c4809700ad004e02e820b0045001e11d820b000e00c40ea40078416001c11d8491002600640218088803309f4004800f02be0f340f7804907b6008c269800b100a123402a40138416001c01180130012006c00c80550fce0a7c0194019914e283a009c0070416024c0118013141e22d40ab8105026608440bb840703d9) (ReplayFast.packedGroup 2 0x30002262a001c005004e00a40028027006a082c000c001002a0114001800700890006022800b006611340008009001d002e000800f008a001c00d800d0045002600380170025000604b801500020d3c01e4001808a000422680390012006c1e884310066002c03080a100aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17892 : (runProg 6 (evenMask 217) (s17892,get4 s17892 0) p17892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h52 h54 h63 h64 h66 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s17892 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1227,(R (R Z2665 u113 113) u123 123),Z5092⟩,⟨(R u71 Z370 71),(R Z1816 u100 100),(R u63 (R u57 Z3031 57) 63),(R Z5376 u26 26)⟩,⟨Z638,Z2070,Z3860,Z5779⟩,⟨Z948,(R (R Z2318 u46 46) u61 61),Z4850,(R (R (R Z7435 u16 16) u24 24) u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u28 Z1349 28),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩,⟨Z485,Z1897,Z3489,(R Z5394 u26 26)⟩,⟨(R u71 Z733 71),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R Z4058 u14 14) u26 26),(R Z5866 u124 124)⟩,⟨Z1006,Z2432,(R Z4892 u124 124),(R (R Z7658 u31 31) u52 52)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z1497 u94 94) u125 125),Z2864,(R (R Z5275 u22 22) u124 124)⟩,⟨Z544,Z1924,Z3733,Z5476⟩,⟨Z799,Z2242,(R Z4584 u124 124),(R Z6851 u31 31)⟩,⟨Z1058,(R u128 Z2490 128),(R (R Z4947 u14 14) u26 26),(R Z7778 u31 31)⟩⟩,⟨⟨(R u71 Z328 71),Z1743,(R u128 Z2913 128),(R (R Z5332 u26 26) u29 29)⟩,⟨Z585,(R u71 Z2012 71),Z3789,(R (R Z5570 u29 29) u124 124)⟩,⟨(R (R Z885 u22 22) u26 26),Z2258,(R (R Z4785 u26 26) u29 29),(R Z7005 u31 31)⟩,⟨(R u71 Z1161 71),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R Z5059 u22 22) u29 29),(R Z7810 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u89 Z1265 89) 121),Z2705,Z5096⟩,⟨(R u89 (R u65 Z421 65) 89),(R u36 Z1822 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5380 u26 26) u124 124)⟩,⟨Z647,(R Z2078 u100 100),Z3866,(R Z5784 u124 124)⟩,⟨Z964,(R (R (R Z2344 u105 105) u110 110) u125 125),Z4861,(R (R Z7460 u16 16) u31 31)⟩⟩,⟨⟨Z184,(R u89 Z1381 89),(R (R Z2771 u113 113) u125 125),(R (R Z5203 u22 22) u26 26)⟩,⟨(R Z491 u66 66),Z1902,Z3574,(R Z5399 u26 26)⟩,⟨(R u71 Z742 71),Z2189,(R Z4254 u26 26),(R Z6739 u31 31)⟩,⟨(R Z1017 u92 92),(R Z2448 u127 127),(R Z4906 u14 14),(R (R Z7702 u24 24) u31 31)⟩⟩,⟨⟨Z293,(R (R Z1603 u96 96) u127 127),(R Z2876 u127 127),(R (R Z5313 u26 26) u29 29)⟩,⟨(R u28 Z554 28),Z1951,Z3739,(R Z5501 u124 124)⟩,⟨(R Z808 u96 96),Z2246,(R Z4688 u124 124),Z6856⟩,⟨Z1075,(R u128 Z2500 128),(R (R Z4952 u14 14) u29 29),(R Z7787 u31 31)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1760 u66 66) u100 100),(R u128 Z2924 128),(R (R (R Z5338 u26 26) u29 29) u124 124)⟩,⟨Z594,(R u71 Z2019 71),Z3806,(R Z5715 u124 124)⟩,⟨Z899,(R u36 Z2262 36),(R Z4792 u26 26),(R Z7038 u16 16)⟩,⟨(R u71 Z1169 71),Z2613,(R Z5077 u26 26),(R Z7817 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u89 Z1274 89) 121),(R (R Z2718 u100 100) u124 124),(R (R Z5113 u29 29) u124 124)⟩,⟨Z467,(R u36 Z1829 36),(R u128 (R u126 Z3304 126) 128),(R Z5385 u26 26)⟩,⟨Z680,(R u57 Z2086 57),Z3881,Z5797⟩,⟨Z969,Z2401,Z4869,(R (R Z7586 u24 24) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u32 (R u28 Z1401 28) 32),(R u63 Z2830 63),(R (R Z5208 u22 22) u29 29)⟩,⟨Z525,Z1909,Z3672,(R Z5405 u26 26)⟩,⟨(R u71 Z749 71),Z2220,(R Z4292 u26 26),(R Z6755 u31 31)⟩,⟨(R Z1022 u92 92),(R Z2453 u127 127),(R (R (R Z4923 u14 14) u22 22) u29 29),(R (R Z7728 u24 24) u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1692 65),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z5319 u26 26)⟩,⟨(R u28 Z566 28),(R (R Z1971 u110 110) u118 118),Z3763,(R Z5533 u29 29)⟩,⟨(R u1 Z823 1),(R u36 Z2250 36),(R (R Z4735 u14 14) u26 26),Z6864⟩,⟨Z1114,(R u57 Z2518 57),(R (R Z4970 u14 14) u29 29),(R Z7791 u31 31)⟩⟩,⟨⟨(R u71 Z362 71),Z1765,(R u57 Z2945 57),(R Z5366 u26 26)⟩,⟨(R Z598 u92 92),Z2024,Z3828,Z5753⟩,⟨Z908,Z2281,(R Z4796 u26 26),(R Z7179 u31 31)⟩,⟨(R u71 Z1175 71),Z2645,(R Z5081 u26 26),(R Z7828 u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u89 Z1280 89) 121),(R (R Z2743 u54 54) u61 61),(R Z5181 u124 124)⟩,⟨Z476,(R (R u36 Z1839 36) u52 52),Z3352,(R Z5390 u26 26)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2159 u46 46) u58 58),Z3885,Z5818⟩,⟨Z999,(R u63 Z2413 63),(R Z4881 u124 124),(R Z7601 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u32 (R u28 Z1413 28) 32),Z2855,(R (R Z5230 u22 22) u29 29)⟩,⟨Z538,Z1920,Z3710,(R (R Z5415 u26 26) u124 124)⟩,⟨Z788,(R (R Z2238 u105 105) u123 123),(R Z4314 u29 29),(R Z6789 u16 16)⟩,⟨Z1051,Z2485,(R (R Z4942 u14 14) u26 26),(R Z7772 u31 31)⟩⟩,⟨⟨(R u71 Z324 71),(R u36 Z1723 36),(R u128 Z2909 128),(R Z5323 u26 26)⟩,⟨Z577,(R (R Z1976 u110 110) u118 118),Z3780,(R Z5544 u29 29)⟩,⟨(R u65 Z849 65),Z2254,(R Z4766 u124 124),(R Z6876 u52 52)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5045 u14 14) u124 124),Z7798⟩⟩,⟨⟨(R u71 Z366 71),Z1805,(R u57 Z3021 57),(R (R Z5371 u26 26) u124 124)⟩,⟨Z629,Z2044,Z3837,Z5761⟩,⟨(R Z915 u66 66),(R (R Z2293 u100 100) u124 124),Z4805,(R Z7259 u31 31)⟩,⟨Z1215,(R (R Z2660 u113 113) u123 123),(R Z5085 u26 26),(R Z7844 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1229 u96 96),Z2693,Z5093⟩,⟨Z386,Z1817,(R u57 Z3032 57),(R Z5377 u26 26)⟩,⟨Z641,Z2071,Z3861,Z5780⟩,⟨Z950,(R (R Z2320 u46 46) u61 61),Z4852,(R (R Z7453 u16 16) u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1367 u25 25) u31 31),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z5200 u22 22) u26 26)⟩,⟨(R Z487 u66 66),Z1898,Z3498,(R (R Z5395 u26 26) u124 124)⟩,⟨(R u71 Z736 71),(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z4126 u26 26),(R Z5869 u124 124)⟩,⟨Z1008,Z2434,(R Z4899 u124 124),(R Z7685 u52 52)⟩⟩,⟨⟨Z287,Z1591,(R Z2872 u127 127),(R Z5277 u22 22)⟩,⟨Z545,(R (R Z1945 u46 46) u54 54),Z3735,(R Z5479 u124 124)⟩,⟨Z802,Z2243,(R Z4616 u124 124),(R Z6852 u31 31)⟩,⟨Z1070,(R u128 Z2497 128),(R (R Z4948 u14 14) u26 26),(R Z7779 u31 31)⟩⟩,⟨⟨(R u71 Z329 71),Z1744,Z2914,(R (R Z5333 u26 26) u29 29)⟩,⟨Z587,(R u71 Z2013 71),Z3801,(R (R Z5575 u29 29) u124 124)⟩,⟨Z891,(R u36 Z2259 36),(R Z4788 u26 26),(R Z7014 u52 52)⟩,⟨(R u71 Z1163 71),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R Z5071 u22 22) u124 124),Z7812⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u89 Z1268 89) 121),(R (R Z2713 u100 100) u124 124),Z5097⟩,⟨(R u65 Z424 65),(R u36 Z1823 36),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5382 u26 26)⟩,⟨Z649,(R Z2079 u100 100),Z3868,(R Z5786 u124 124)⟩,⟨Z966,(R (R Z2345 u110 110) u125 125),Z4864,(R (R Z7484 u16 16) u52 52)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z1392 u92 92) u123 123),Z2825,(R (R Z5204 u22 22) u26 26)⟩,⟨Z493,Z1903,Z3644,(R Z5400 u26 26)⟩,⟨(R u71 Z745 71),Z2194,(R Z4272 u26 26),Z6743⟩,⟨(R Z1018 u92 92),(R Z2450 u127 127),(R (R Z4919 u14 14) u124 124),(R (R Z7716 u24 24) u52 52)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1604 u96 96) u127 127),(R Z2877 u127 127),(R Z5316 u26 26)⟩,⟨(R u28 Z556 28),Z1954,Z3759,(R Z5504 u124 124)⟩,⟨(R Z809 u96 96),(R u36 Z2247 36),(R Z4704 u124 124),Z6858⟩,⟨Z1103,(R Z2502 u110 110),(R Z4962 u14 14),(R Z7788 u31 31)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z1761 u66 66) u100 100),(R Z2927 u118 118),(R Z5363 u26 26)⟩,⟨(R Z595 u92 92),(R u71 Z2021 71),Z3808,(R Z5730 u124 124)⟩,⟨Z901,Z2269,(R Z4793 u26 26),Z7046⟩,⟨(R u71 Z1171 71),Z2632,(R Z5078 u26 26),Z7823⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u121 (R u89 Z1276 89) 121),Z2719,(R Z5146 u124 124)⟩,⟨Z470,(R u36 Z1831 36),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z5386 u26 26)⟩,⟨Z683,(R u57 Z2089 57),Z3882,(R Z5800 u124 124)⟩,⟨Z970,Z2402,Z4873,(R Z7597 u31 31)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u28 Z1404 28),(R u63 Z2836 63),(R Z5216 u22 22)⟩,⟨Z526,Z1911,Z3675,(R (R Z5406 u26 26) u124 124)⟩,⟨(R u71 Z751 71),Z2222,(R Z4298 u26 26),Z6759⟩,⟨Z1023,(R (R Z2475 u46 46) u64 64),(R (R Z4937 u14 14) u26 26),(R (R Z7730 u24 24) u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1698 65),(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z5320 u26 26)⟩,⟨Z573,(R Z1973 u118 118),Z3775,(R (R Z5540 u29 29) u124 124)⟩,⟨(R u65 Z840 65),(R u36 Z2251 36),(R (R Z4737 u14 14) u29 29),Z6865⟩,⟨(R Z1123 u94 94),Z2560,(R (R Z4973 u14 14) u29 29),(R (R Z7792 u31 31) u52 52)⟩⟩,⟨⟨(R u71 Z363 71),(R u36 Z1773 36),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z5367 u26 26)⟩,⟨Z599,Z2030,Z3829,Z5754⟩,⟨(R Z911 u66 66),(R (R Z2289 u100 100) u124 124),(R (R Z4797 u26 26) u124 124),(R (R Z7193 u16 16) u31 31)⟩,⟨Z1177,Z2646,(R Z5082 u26 26),Z7829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u89 Z1282 89),(R (R Z2744 u54 54) u61 61),(R Z5185 u124 124)⟩,⟨Z478,(R (R u36 Z1844 36) u52 52),Z3353,(R Z5391 u26 26)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2161 u46 46) u58 58),(R Z3986 u26 26),(R Z5821 u124 124)⟩,⟨Z1000,Z2428,Z4886,(R Z7602 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u89 Z1484 89),Z2857,(R (R Z5231 u22 22) u29 29)⟩,⟨Z540,Z1921,Z3712,(R (R Z5429 u29 29) u124 124)⟩,⟨Z791,(R (R Z2239 u105 105) u123 123),(R Z4316 u29 29),(R (R Z6837 u24 24) u52 52)⟩,⟨Z1053,(R u128 Z2486 128),(R (R Z4944 u14 14) u26 26),(R (R Z7774 u31 31) u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R u36 Z1724 36),Z2910,(R Z5324 u26 26)⟩,⟨Z579,(R u7 Z1990 7),Z3782,(R Z5546 u29 29)⟩,⟨(R u89 (R u65 Z851 65) 89),Z2255,(R Z4774 u22 22),Z6878⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2585 u54 54) u58 58),(R (R Z5052 u14 14) u124 124),Z7799⟩⟩,⟨⟨(R u71 Z367 71),(R Z1813 u100 100),(R u57 Z3022 57),(R Z5373 u26 26)⟩,⟨Z631,(R u36 Z2047 36),Z3854,Z5763⟩,⟨Z917,(R (R Z2294 u100 100) u124 124),Z4807,(R Z7261 u31 31)⟩,⟨Z1220,(R (R Z2661 u113 113) u123 123),(R (R Z5086 u26 26) u124 124),(R Z7852 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1232 u96 96),Z2696,Z5094⟩,⟨(R u65 Z415 65),(R u36 Z1819 36),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5378 u26 26)⟩,⟨Z644,Z2072,Z3862,(R Z5781 u124 124)⟩,⟨Z952,Z2336,Z4856,(R (R Z7457 u16 16) u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u89 Z1378 89),(R (R Z2769 u118 118) u125 125),(R (R Z5201 u22 22) u26 26)⟩,⟨(R Z488 u66 66),Z1899,Z3500,(R Z5397 u26 26)⟩,⟨(R u71 Z739 71),(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z4128 u26 26),Z6731⟩,⟨Z1012,Z2438,(R Z4901 u124 124),(R (R Z7697 u24 24) u31 31)⟩⟩,⟨⟨Z288,(R (R Z1601 u96 96) u127 127),(R Z2873 u127 127),(R (R Z5290 u22 22) u124 124)⟩,⟨Z546,(R (R Z1949 u46 46) u54 54),Z3737,(R Z5486 u124 124)⟩,⟨(R Z805 u96 96),(R u36 Z2244 36),Z4624,(R Z6853 u31 31)⟩,⟨Z1072,Z2498,(R (R Z4949 u14 14) u26 26),(R Z7781 u31 31)⟩⟩,⟨⟨(R u71 Z330 71),Z1746,(R u128 Z2921 128),(R (R Z5336 u26 26) u29 29)⟩,⟨Z590,(R u71 Z2016 71),Z3803,(R (R Z5579 u29 29) u124 124)⟩,⟨Z894,(R u36 Z2260 36),(R Z4789 u26 26),Z7031⟩,⟨(R u71 Z1165 71),(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z5073 u26 26),(R Z7813 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u89 Z1270 89) 121),(R (R Z2716 u100 100) u124 124),Z5098⟩,⟨(R u89 (R u65 Z430 65) 89),(R u36 Z1825 36),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z5383 u26 26)⟩,⟨Z650,(R Z2081 u100 100),Z3875,Z5791⟩,⟨Z967,(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z4866 u124 124),(R Z7485 u16 16)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u32 (R u28 Z1399 28) 32),Z2826,(R (R Z5205 u22 22) u26 26)⟩,⟨Z522,Z1905,Z3658,(R (R Z5401 u26 26) u124 124)⟩,⟨(R u71 Z746 71),Z2196,(R Z4276 u26 26),Z6744⟩,⟨(R Z1020 u92 92),(R Z2451 u127 127),(R (R (R Z4921 u14 14) u22 22) u26 26),(R (R Z7725 u24 24) u52 52)⟩⟩,⟨⟨(R Z296 u66 66),(R u1 Z1672 1),Z2878,(R Z5317 u26 26)⟩,⟨(R u28 Z560 28),Z1957,Z3760,(R Z5506 u124 124)⟩,⟨(R Z810 u96 96),Z2248,(R Z4716 u124 124),Z6859⟩,⟨Z1105,(R u57 Z2509 57),(R (R Z4964 u14 14) u124 124),(R (R Z7789 u31 31) u52 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1762 u66 66) u100 100),(R u57 Z2939 57),(R Z5364 u26 26)⟩,⟨(R Z596 u92 92),(R u71 Z2022 71),Z3826,(R Z5741 u124 124)⟩,⟨Z903,Z2272,(R Z4794 u26 26),Z7048⟩,⟨(R u71 Z1172 71),(R Z2634 u52 52),(R Z5079 u26 26),(R Z7825 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 (R u89 Z1277 89) 121),Z2735,(R Z5163 u124 124)⟩,⟨Z472,(R u36 Z1833 36),Z3335,(R Z5387 u26 26)⟩,⟨Z689,(R u57 Z2095 57),Z3883,(R Z5809 u124 124)⟩,⟨(R u28 Z978 28),(R u63 Z2404 63),(R Z4874 u124 124),(R Z7598 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u32 (R u28 Z1411 28) 32),Z2852,(R (R Z5225 u22 22) u29 29)⟩,⟨Z529,Z1914,Z3707,(R (R Z5410 u26 26) u124 124)⟩,⟨Z754,Z2233,(R (R Z4306 u26 26) u124 124),Z6760⟩,⟨(R Z1046 u22 22),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z4938 u14 14) u26 26) u29 29),(R Z7769 u31 31)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1706 u105 105) u113 113),(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z5321 u26 26)⟩,⟨Z574,(R (R Z1974 u110 110) u118 118),Z3776,(R Z5542 u29 29)⟩,⟨(R u65 Z843 65),Z2252,(R Z4752 u26 26),(R Z6867 u52 52)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2570,(R (R Z4975 u14 14) u29 29),(R Z7793 u31 31)⟩⟩,⟨⟨(R u71 Z364 71),Z1791,(R u63 (R u57 Z3019 57) 63),(R Z5368 u26 26)⟩,⟨Z626,(R u36 Z2041 36),Z3830,Z5755⟩,⟨(R Z913 u66 66),(R Z2291 u124 124),(R Z4799 u29 29),(R Z7198 u16 16)⟩,⟨Z1209,Z2649,(R Z5083 u26 26),(R Z7840 u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u89 Z1322 89),(R Z2745 u61 61),(R Z5188 u124 124)⟩,⟨Z479,Z1871,Z3375,(R Z5392 u26 26)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2162 u46 46) u58 58),(R Z3988 u26 26),(R Z5835 u124 124)⟩,⟨Z1002,Z2429,(R Z4887 u124 124),(R Z7652 u31 31)⟩⟩,⟨⟨Z247,(R u89 Z1485 89),Z2858,(R (R (R Z5233 u22 22) u29 29) u124 124)⟩,⟨Z541,Z1922,Z3713,Z5464⟩,⟨Z795,(R Z2240 u123 123),(R (R Z4414 u29 29) u124 124),(R Z6848 u31 31)⟩,⟨Z1054,Z2487,(R (R Z4945 u14 14) u26 26),(R Z7775 u31 31)⟩⟩,⟨⟨(R u71 Z326 71),(R u36 Z1726 36),Z2911,(R (R Z5325 u26 26) u124 124)⟩,⟨Z581,(R u71 Z2007 71),Z3784,(R (R Z5549 u29 29) u124 124)⟩,⟨(R u89 (R u65 Z854 65) 89),(R u36 Z2256 36),(R (R Z4782 u22 22) u124 124),(R Z6879 u52 52)⟩,⟨(R u7 Z1141 7),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5057 u22 22) u26 26),(R Z7801 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1814 u100 100),(R u63 (R u57 Z3029 57) 63),(R Z5374 u26 26)⟩,⟨Z632,Z2058,Z3858,(R Z5772 u124 124)⟩,⟨Z940,Z2310,(R Z4811 u124 124),(R Z7262 u31 31)⟩,⟨Z1221,(R (R Z2663 u113 113) u123 123),(R Z5088 u29 29),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1233 u96 96),Z2699,Z5095⟩,⟨(R u65 Z418 65),(R u36 Z1820 36),(R u63 Z3228 63),(R Z5379 u26 26)⟩,⟨Z646,(R Z2077 u100 100),Z3863,Z5783⟩,⟨Z958,(R (R (R Z2342 u105 105) u110 110) u125 125),Z4859,(R (R (R Z7459 u16 16) u31 31) u52 52)⟩⟩,⟨⟨Z162,(R u89 Z1379 89),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z5202 u22 22) u26 26)⟩,⟨(R Z490 u66 66),Z1900,Z3519,(R Z5398 u26 26)⟩,⟨(R u71 Z740 71),(R (R Z2188 u110 110) u122 122),(R (R Z4248 u22 22) u124 124),(R Z6733 u16 16)⟩,⟨Z1015,Z2440,(R (R Z4904 u14 14) u22 22),(R (R Z7701 u24 24) u31 31)⟩⟩,⟨⟨Z289,(R (R Z1602 u96 96) u127 127),(R Z2875 u127 127),(R (R Z5296 u22 22) u124 124)⟩,⟨(R u28 Z549 28),(R (R Z1950 u46 46) u54 54),Z3738,(R Z5497 u124 124)⟩,⟨(R Z807 u96 96),Z2245,(R Z4668 u124 124),(R Z6855 u31 31)⟩,⟨Z1074,(R u128 Z2499 128),(R (R (R Z4950 u14 14) u26 26) u124 124),(R (R Z7785 u31 31) u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z1755,(R u128 Z2922 128),(R (R Z5337 u26 26) u29 29)⟩,⟨(R Z593 u92 92),(R u71 Z2018 71),Z3805,(R (R Z5582 u29 29) u124 124)⟩,⟨Z897,Z2261,(R Z4790 u26 26),(R Z7032 u52 52)⟩,⟨(R u71 Z1167 71),(R (R Z2612 u118 118) u122 122),(R (R Z5074 u26 26) u29 29),Z7816⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u89 Z1271 89) 121),(R (R Z2717 u100 100) u124 124),(R Z5100 u124 124)⟩,⟨Z440,(R u36 Z1827 36),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z5384 u26 26)⟩,⟨Z651,(R Z2082 u100 100),Z3880,(R Z5794 u124 124)⟩,⟨Z968,(R (R Z2347 u105 105) u125 125),Z4868,(R Z7531 u31 31)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u32 (R u28 Z1400 28) 32),(R u63 Z2827 63),(R (R (R Z5206 u22 22) u26 26) u124 124)⟩,⟨Z523,Z1908,Z3663,(R Z5403 u26 26)⟩,⟨(R u71 Z748 71),Z2210,(R Z4280 u26 26),(R Z6749 u16 16)⟩,⟨(R Z1021 u92 92),(R Z2452 u127 127),(R (R Z4922 u14 14) u22 22),(R Z7727 u24 24)⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1689 65),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5318 u26 26)⟩,⟨(R u28 Z562 28),Z1963,Z3762,(R Z5532 u29 29)⟩,⟨(R u1 Z817 1),Z2249,(R Z4724 u124 124),(R Z6861 u52 52)⟩,⟨Z1108,(R u57 Z2512 57),(R (R Z4969 u14 14) u29 29),(R Z7790 u31 31)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1764 u66 66) u100 100),(R u57 Z2940 57),(R Z5365 u26 26)⟩,⟨(R Z597 u92 92),(R u71 Z2023 71),Z3827,(R Z5745 u124 124)⟩,⟨Z905,Z2275,(R Z4795 u26 26),Z7049⟩,⟨(R u71 Z1174 71),(R Z2635 u52 52),(R Z5080 u26 26),Z7827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 (R u89 Z1279 89) 121),(R (R Z2740 u54 54) u61 61),(R Z5170 u124 124)⟩,⟨Z473,(R u36 Z1836 36),Z3337,(R (R Z5388 u26 26) u124 124)⟩,⟨(R Z699 u94 94),(R (R Z2157 u46 46) u58 58),Z3884,(R Z5814 u124 124)⟩,⟨Z997,(R u63 Z2407 63),Z4876,(R Z7599 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u32 (R u28 Z1412 28) 32),Z2854,(R (R Z5229 u22 22) u29 29)⟩,⟨Z535,Z1919,Z3708,(R (R Z5413 u26 26) u124 124)⟩,⟨Z785,(R (R Z2236 u105 105) u123 123),(R (R Z4308 u26 26) u124 124),(R (R Z6784 u16 16) u31 31)⟩,⟨Z1050,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4941 u14 14) u26 26),(R Z7771 u31 31)⟩⟩,⟨⟨(R u71 Z322 71),Z1712,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z5322 u26 26)⟩,⟨Z576,(R (R Z1975 u110 110) u118 118),Z3778,(R Z5543 u29 29)⟩,⟨(R u89 (R u65 Z845 65) 89),(R u36 Z2253 36),Z4753,Z6874⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4976 u14 14) u29 29),(R (R Z7796 u31 31) u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z1802,(R u57 Z3020 57),(R Z5370 u26 26)⟩,⟨Z628,(R u36 Z2042 36),Z3833,(R Z5759 u124 124)⟩,⟨(R Z914 u66 66),(R (R Z2292 u100 100) u124 124),Z4804,(R Z7258 u31 31)⟩,⟨Z1212,Z2658,(R Z5084 u26 26),Z7843⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2761,(R (R Z5193 u22 22) u26 26)⟩,⟨Z482,Z1879,Z3488,(R Z5393 u26 26)⟩,⟨(R (R Z704 u94 94) u110 110),Z2177,(R Z4044 u124 124),(R Z5864 u124 124)⟩,⟨Z1003,Z2431,Z4890,(R Z7656 u31 31)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R u89 Z1490 89),Z2863,(R Z5270 u22 22)⟩,⟨Z543,Z1923,Z3716,Z5465⟩,⟨Z797,(R (R Z2241 u105 105) u123 123),(R (R Z4416 u29 29) u124 124),(R Z6849 u31 31)⟩,⟨Z1056,(R u128 Z2488 128),(R (R Z4946 u14 14) u26 26),(R Z7777 u31 31)⟩⟩,⟨⟨(R u71 Z327 71),Z1729,(R u128 Z2912 128),(R (R Z5330 u26 26) u29 29)⟩,⟨Z583,(R u71 Z2010 71),Z3787,(R (R Z5564 u29 29) u124 124)⟩,⟨Z864,(R u36 Z2257 36),(R Z4784 u26 26),(R Z7001 u31 31)⟩,⟨(R u71 Z1158 71),Z2602,(R Z5058 u22 22),Z7808⟩⟩,⟨⟨(R u71 Z369 71),(R Z1815 u100 100),(R u63 (R u57 Z3030 57) 63),(R Z5375 u26 26)⟩,⟨Z635,Z2059,Z3859,(R Z5777 u124 124)⟩,⟨Z945,(R (R Z2316 u46 46) u61 61),(R (R Z4824 u29 29) u124 124),(R Z7323 u31 31)⟩,⟨Z1224,(R Z2664 u123 123),Z5091,Z1224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17892 ok17892)
