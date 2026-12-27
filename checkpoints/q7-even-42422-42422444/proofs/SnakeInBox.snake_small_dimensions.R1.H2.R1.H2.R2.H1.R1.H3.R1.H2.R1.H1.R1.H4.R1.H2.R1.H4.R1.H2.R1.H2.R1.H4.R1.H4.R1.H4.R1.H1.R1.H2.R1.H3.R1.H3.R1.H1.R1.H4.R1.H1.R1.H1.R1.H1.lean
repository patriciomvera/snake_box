import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32700 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 9371864818334892130348) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 8191264170624869285896) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612367) (lf 7969903260431649685546) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 614411) (lf 1116994971229945914) (lf 614411) (lf 614411)) (node (lf 3288670245) (lf 9371954894725486215220) (lf 3288670245) (lf 3288670245)) (node (lf 129206509461699) (lf 76973196771340) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 7969930299621600002122) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 9371900838335818137628) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 7674701301061115166742) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 679987)) (node (node (lf 32437673615379) (lf 954875276826345512) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120623145) (lf 9372062999808240975958) (lf 8120623145) (lf 8120623145)) (node (lf 1549304248956297302) (lf 855771897110446112) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3260681))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8634103141776224976940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 7674512144379207122956) (lf 14295801989) (lf 14295801989)) (node (lf 53332622901280) (lf 7453376415266868084784) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 918828892453707908) (lf 1053968763756265483) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532266470469812234) (lf 8633913996089433210934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082885) (lf 7453250299084138692628) (lf 114912724082885) (lf 114912724082885)) (lf 66527500738601)) (node (node (lf 10182981046450943836164) (lf 8855473069064303984668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131953275027600) (lf 8855464088253328293964) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569875) (lf 7969930271034297679894) (lf 14698569875) (lf 14698569875)) (lf 8523800631)) (node (node (lf 18143888236557) (lf 1026938369496236072) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 9150621011627589025888) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843417) (lf 6494001601647080685604) (lf 1843417) (lf 1843417)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 9150404814656219037748) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101703) (lf 6493974566855176880140) (lf 14430101703) (lf 14430101703)) (node (lf 7181492323) (lf 972874283917967408) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 1116978477548240924) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 8265105215404137693238) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 7969930269934786052116) (lf 6375989319) (lf 6375989319)) (lf 129207784521898)) (node (node (lf 10256632915856606773254) (lf 819754091852234792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 29140413874196) (lf 8855446078252865290324) (lf 29140413874196) (lf 29140413874196)) (node (lf 1761367) (lf 7453250302382673575962) (lf 1761367) (lf 1761367)) (lf 8121032793)) (node (node (lf 2214846487) (lf 1053967664244621352) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705591) (lf 9372063010803357253738) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489179290) (lf 8191327236412815376420) (lf 122060489179290) (lf 122060489179290)) (lf 3277089))) (node (node (node (lf 581639) (lf 1035926879402246196) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 8486457135990288580660) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882010476680) (lf 792710507613519884) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57181383442468) (lf 936853183077679166) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 5436088337) (lf 9150395794262824747036) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 9371972910223507357750) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 7453232285785140805654) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 14563942551) (lf 963870381587218472) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 9150566962934502342742) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8191327230915257237530) (lf 135804653068487) (lf 135804653068487)) (lf 140204243140798)) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 401441) (lf 7453232278088559411208) (lf 401441) (lf 401441)) (node (lf 105784551419033653416149022) (lf 972868785957175334) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 972852293282758664) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918371161194702) (lf 8191327239711350259754) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 42334217805837) (lf 1035944469373550603) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766629) (lf 9150611980239078457396) (lf 7046766629) (lf 7046766629)) (node (lf 1053955576194228418) (lf 6125012668180596998164) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 127008761233574) (lf 972888577569128522) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 12013707411) (lf 8486484144393913319452) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 9372062984415078187066) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 855766399954960406) (lf 5704933443) (lf 5704933443)) (lf 2023603)) (node (node (lf 85232590957989897410068490) (lf 1080976068271767592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991273) (lf 9150612001129799385178) (lf 991273) (lf 991273)) (node (lf 14564384981) (lf 891800694129475616) (lf 14564384981) (lf 14564384981)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8855473077860397006892) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 666609718046916620) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 891809490625151024) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 647185) (lf 1117024658043895920) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 8265060179407863906358) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 792714905257377812) (lf 936861435992506508) (lf 936861435992506508)) (lf 13282196222757368004648)) (node (node (lf 14295408787) (lf 9372062967922403770396) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 9150621000632472748108) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 972859989864153110) (lf 46734814781461) (lf 46734814781461)) (lf 17114800375)) (node (node (lf 17594132414476) (lf 1117010363385823272) (lf 17594132414476) (lf 17594132414476)) (node (lf 1532061) (lf 9372063005305799114848) (lf 1532061) (lf 1532061)) (node (lf 52232909905947) (lf 765702103586127908) (lf 52232909905947) (lf 52232909905947)) (lf 3227927))) (node (node (node (lf 11074084997) (lf 126450682626059) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 8264979113515059462196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 7453205258689818394636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 7453367415764194721854) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 9371909859828724056118) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448519) (lf 81371243282452) (lf 14027448519) (lf 14027448519)) (lf 69826572574823)) (node (node (lf 84023517546408279781031942) (lf 963869282075574312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517749035156) (lf 8855464092651374805076) (lf 99517749035156) (lf 99517749035156)) (node (lf 48934106488855) (lf 8191147086930162090010) (lf 48934106488855) (lf 48934106488855)) (lf 16712122584)) (node (node (lf 4228112411) (lf 1053968763756265512) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 7674476113383164837896) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 792724800862027814) (lf 53332690034775) (lf 53332690034775)) (lf 3309861))) (node (node (node (lf 1630343) (lf 1116991671687872523) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 8043744285419708792884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118761216049288) (lf 7453367388276404027404) (lf 118761216049288) (lf 118761216049288)) (node (lf 15369781444) (lf 972881980499361854) (lf 15369781444) (lf 15369781444))) (node (node (lf 11879456909) (lf 8486322014807327686684) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9150666024534118629430) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 7969759134248457289750) (lf 132505178595533) (lf 132505178595533)) (lf 62129789599792)) (node (node (lf 14563844233) (lf 1035927976698888232) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 9150593984532266614870) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 7453232291282698944544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 2214846493) (lf 7527091331768779194412) (lf 2214846493) (lf 2214846493)) (node (lf 5033730115) (lf 7453277314084833198088) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 8191147095726255112234) (lf 123710025195735) (lf 123710025195735)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8265105209906579554348) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 6051198665889813790732) (lf 15369543875) (lf 15369543875)) (node (lf 9371954918370892693662) (lf 7231979457584931782704) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 81000834017453136196747268) (lf 1008923973335646294) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57727649128457) (lf 9371999930721760002100) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7453178241490100633620) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 999917871512141912) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 9150593952646429409308) (lf 14161207443) (lf 14161207443)) (node (lf 62125695639569) (lf 9371900864724097204300) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430150867) (lf 7969885235038023893014) (lf 14430150867) (lf 14430150867)) (lf 135255098540210)) (node (node (lf 120409073868947) (lf 1008922871206674472) (lf 120409073868947) (lf 120409073868947)) (node (lf 32439015923739) (lf 9150666044325327929434) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 909815092638990368) (lf 16711885015) (lf 16711885015)) (lf 3211535))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 9372062976718496792620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 675616916899020812) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 909823888732012592) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385055) (lf 837755296490520604) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 9371864823832450269238) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695823) (lf 855765300040679444) (lf 1695823) (lf 1695823)) (lf 61030076604459)) (node (node (lf 14295474325) (lf 954857684640038952) (lf 14295474325) (lf 14295474325)) (node (lf 12148170899) (lf 9372062994310682837068) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 7010483408616565243930) (lf 46734747664404) (lf 46734747664404)) (lf 17114783975)) (node (node (lf 88521223397517) (lf 1080983764853276712) (lf 88521223397517) (lf 88521223397517)) (node (lf 102266662387868) (lf 9150639028225121796196) (lf 102266662387868) (lf 102266662387868)) (node (lf 51683154018330) (lf 7969786163542802956324) (lf 51683154018330) (lf 51683154018330)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 8412634130898297126964) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335815) (lf 7453232280287582666764) (lf 14564335815) (lf 14564335815)) (node (lf 15504007331) (lf 891817187206545470) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 6862999529118679597084) (lf 1140957193) (lf 1140957193)) (node (lf 11611234469) (lf 9150566945342316298294) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 7969687076654419230742) (lf 14966972615) (lf 14966972615)) (lf 110621361578709332567834670)) (node (node (lf 14429708439) (lf 1035926877187244072) (lf 14429708439) (lf 14429708439)) (node (lf 4228309031) (lf 9150621005030519259220) (lf 4228309031) (lf 4228309031)) (node (lf 122610110882003) (lf 8191210137324945391642) (lf 122610110882003) (lf 122610110882003)) (lf 69826975227999)) (node (node (lf 6375858207) (lf 1080992560946429992) (lf 6375858207) (lf 6375858207)) (node (lf 1144019321196298414) (lf 8191029983444245594120) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690001999) (lf 7453367402570055188518) (lf 53332690001999) (lf 53332690001999)) (lf 3260711))) (node (node (node (lf 9740061023700435124228) (lf 1008906381149601846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 9150548929844295155764) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 7969903243938975268876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369535652) (lf 909835983359918150) (lf 15369535652) (lf 15369535652))) (node (node (lf 14026940553) (lf 8486421093999130017820) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 9150539925943575281722) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 7453277321781414592534) (lf 16174948557) (lf 16174948557)) (lf 16174940336)) (node (node (lf 118757994446996) (lf 1144014369366392872) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107986125593821334) (lf 9371972927815693402198) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 7969786161343779700768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 6509830173) (lf 8486322023603420708908) (lf 6509830173) (lf 6509830173)) (node (lf 13356277955) (lf 7453340364479616499720) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 7453340383171314171946) (lf 123710025162959) (lf 123710025162959)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8634085127377715462188) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 7010429357724455305228) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018337) (lf 8191210149419573297200) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 774704907479523460) (lf 1035947767908483083) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831877675) (lf 7822257256844736544822) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 7305631310497920057364) (lf 44535388872717) (lf 44535388872717)) (lf 62129454243881)) (node (node (lf 1220629) (lf 8855464061865049227292) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 9150593979034708475980) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 7969903249436533407766) (lf 14698602707) (lf 14698602707)) (lf 8121147479)) (node (node (lf 981886983818403986) (lf 1080980466318344232) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 32438948806682) (lf 8855464099248444571744) (lf 32438948806682) (lf 32438948806682)) (node (lf 16711885013) (lf 936836690805915680) (lf 16711885013) (lf 16711885013)) (lf 3326223))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 7231817308207136849932) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709555343520) (lf 936845486496284720) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1187975) (lf 1026906483658653724) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 8486457137089800208438) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449747535) (lf 7674755343157132083220) (lf 7449747535) (lf 7449747535)) (lf 129207851638955)) (node (node (lf 117110136283269) (lf 1026915279751708712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 9150548947436481200212) (lf 1482805) (lf 1482805)) (node (lf 118761551708308) (lf 7969714100451206758426) (lf 118761551708308) (lf 118761551708308)) (lf 16577781943)) (node (node (lf 10537312397) (lf 1053965465221333032) (lf 10537312397) (lf 10537312397)) (node (lf 4228341791) (lf 9150666050922397696102) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 7674755351953225105444) (lf 122610245001371) (lf 122610245001371)) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 963869285364187188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 9371864822732938641460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027366537) (lf 7305703363693911605260) (lf 14027366537) (lf 14027366537)) (node (lf 1876069) (lf 909831585313407038) (lf 1876069) (lf 1876069))) (node (node (lf 2214731785) (lf 8264952078723155656732) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 9150593966940080570422) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 7969714098252183502870) (lf 62128917192783) (lf 62128917192783)) (lf 110621361574202983892762670)) (node (node (lf 10805764245) (lf 1144013269854748712) (lf 10805764245) (lf 10805764245)) (node (lf 7986405399) (lf 9372026969911710318676) (lf 7986405399) (lf 7986405399)) (node (lf 119311441649815) (lf 7969903251635556663322) (lf 119311441649815) (lf 119311441649815)) (lf 69826907979838)) (node (node (lf 14966595743) (lf 1144050653250650152) (lf 14966595743) (lf 14966595743)) (node (lf 9371806279240076607646) (lf 6493992579054663139336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909938767) (lf 8191264187117543702566) (lf 52232909938767) (lf 52232909938767)) (lf 3195179))) (node (node (node (lf 1187977) (lf 1116992772206690358) (lf 1187977) (lf 1187977)) (node (lf 57727649128487) (lf 9150566944242804670516) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 7969930265536739541004) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273252903) (lf 8191327255104513048646) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7674638256168252833928) (lf 8486457122796149047324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 9150593969139103825978) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 792716004769005590) (lf 16175079633) (lf 16175079633)) (lf 974931)) (node (node (lf 1269787) (lf 1026922976333217832) (lf 1269787) (lf 1269787)) (node (lf 3691421737) (lf 8855491115348650704982) (lf 3691421737) (lf 3691421737)) (node (lf 66526426882133) (lf 7453340377673756033056) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 15100813471) (lf 9371783753541599313964) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 7453376393276635529224) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 7453376411968333201450) (lf 140202833862815) (lf 140202833862815)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 7896161321232462676012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 909801898499457032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 909820590197129258) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 8486529193584326639668) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 7453160227091591118868) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805189808295) (lf 936859780147445834) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570256915) (lf 8412679153700431380508) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 9371981919621785370682) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7969849206241004863510) (lf 1728595) (lf 1728595)) (lf 64877763379250)) (node (node (lf 85231410240267290920763402) (lf 963882476215304232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434217) (lf 8486511200076538052698) (lf 434217) (lf 434217)) (node (lf 123709622509781) (lf 7453367399271520305184) (lf 123709622509781) (lf 123709622509781)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 7969660049559096819724) (lf 15369543813) (lf 15369543813)) (node (lf 53332622835744) (lf 7674737344151785357360) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 139275) (lf 1117019160485757030) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 9150422830154240180278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 765693307493105684) (lf 114912724082829) (lf 114912724082829)) (lf 66528037642281)) (node (node (lf 10182981059645083369476) (lf 9150620974244193681436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131953275011216) (lf 9150611993433217990732) (lf 131953275011216) (lf 131953275011216)) (node (lf 8043744303020015894674) (lf 936831192845123606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679)) (node (node (lf 15944730714125) (lf 1035945568885194792) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 9150639026026098540640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 7453232293481722200100) (lf 16711950553) (lf 16711950553)) (lf 3293461))) (node (node (node (lf 4630814725) (lf 1116978477548142599) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 9371765743541136310324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503843527) (lf 7010483400919983849484) (lf 15503843527) (lf 15503843527)) (node (lf 6913024067) (lf 999895881279586352) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 6641602571436743295004) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 8486466144289054965814) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 936830093333495828) (lf 7449731143) (lf 7449731143)) (lf 129207784521898)) (node (node (lf 10256777031044682629126) (lf 837768490630152232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170917) (lf 9150593983432754987092) (lf 12148170917) (lf 12148170917)) (node (lf 48934106587159) (lf 765696606027989018) (lf 48934106587159) (lf 48934106587159)) (lf 66528373178456)) (node (node (lf 4228128799) (lf 1080989262411497512) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 9372063014101892137072) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410617757850) (lf 972867686445547556) (lf 120410617757850) (lf 120410617757850)) (lf 3178789))) (node (node (node (lf 1122439) (lf 1035926877187244043) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 8634031088580233429044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362498449544) (lf 7453340366678639755276) (lf 114362498449544) (lf 114362498449544)) (node (lf 55531914428452) (lf 936853183480332350) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 5436219409) (lf 9371756723147742019612) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8855473083357955145782) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 7010528442413815775254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129454063665)) (node (node (lf 14563860617) (lf 981884780365135912) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 8412724221582542372950) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 972862188887408666) (lf 122609976533143) (lf 122609976533143)) (lf 17114579134)) (node (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 4161142816) (lf 8191102041038283653128) (lf 4161142816) (lf 4161142816)) (node (lf 105785658228184424664121374) (lf 972868786359828518) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178801)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 5534689831825006821388) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 972870984980430890) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 80999653353768227677749252) (lf 1080980466318344199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 8855473082258443518004) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398221003) (lf 7010456383720266088468) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1108012517094375590) (lf 972891875701358672) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161191059) (lf 9150566931048665137180) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 8486457149184428113996) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 7453367393773962166294) (lf 6107619411) (lf 6107619411)) (lf 1859795)) (node (node (lf 120407060603027) (lf 1117004865827602472) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 9371972930014716657754) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 7674755349754201849888) (lf 15101272279) (lf 15101272279)) (lf 3244301))) (node (node (node (lf 1597603) (lf 3342697) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 9150620983040286703660) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 6493929530858903093260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025113761) (lf 7674755358550294872112) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253963) (lf 1144050653854679160) (lf 253963) (lf 253963)) (node (lf 129204361715875) (lf 8412634131997808754742) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968260748) (lf 7453340371076686266388) (lf 114362968260748) (lf 114362968260748)) (lf 13282196226605860044840)) (node (node (lf 117110136283283) (lf 810742494416699432) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 9371981929517390020684) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 972859990266806294) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 15944663597068) (lf 1144031961552699432) (lf 15944663597068) (lf 15944663597068)) (node (lf 1482925) (lf 8855473108646722584676) (lf 1482925) (lf 1482925)) (node (lf 52232909840411) (lf 7010555471708161441828) (lf 52232909840411) (lf 52232909840411)) (lf 3277079))) (node (node (node (lf 13221568645) (lf 131948911853579) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 9150422829054728552500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382981) (lf 7010501415318493364236) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 7453376422963449479230) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 8633850931400998748188) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 8265123229802647207990) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966989007) (lf 5903651740395191353366) (lf 14966989007) (lf 14966989007)) (lf 62129856897103)) (node (node (lf 12282159251) (lf 981883680853491752) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9150611997831264501844) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 792718203792261146) (lf 52232641372183) (lf 52232641372183)) (lf 16712122584)) (node (node (lf 6375596059) (lf 1080990361923141672) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 7453151213295266594824) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034767) (lf 792724801264680998) (lf 53332690034767) (lf 53332690034767)) (lf 3162407))) (node (node (node (lf 1122313) (lf 1144013270459334708) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8265105214304626065460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 7453376395475658784780) (lf 1663051) (lf 1663051)) (node (lf 15369781412) (lf 104460987465790) (lf 15369781412) (lf 15369781412))) (node (node (lf 14026940557) (lf 8633895967397272535068) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 9372062982216054931510) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 765694407004733462) (lf 15101206735) (lf 15101206735)) (lf 62129386946608)) (node (node (lf 14563942537) (lf 1053942375476805672) (lf 14563942537) (lf 14563942537)) (node (lf 855784546461073558) (lf 8486529212276024311894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 7453250305681208459296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)) (node (node (lf 6509830175) (lf 7822239236948668891180) (lf 6509830175) (lf 6509830175)) (node (lf 5033746499) (lf 8191147077034557440008) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 792726999885283370) (lf 123710025195727) (lf 123710025195727)) (lf 3326257)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8634040091381441675308) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 6124985642184786214924) (lf 117111747289283) (lf 117111747289283)) (node (lf 9371950412022486253726) (lf 7453340386469849055280) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112709673787525) (lf 1035945568885194763) (lf 112709673787525) (lf 112709673787525)) (node (lf 7046766601) (lf 9150666023434607001652) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921925) (lf 6125039689778361270292) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 999917871914795096) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 9371954881531346681884) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 9150548943038434689100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 891795196571336726) (lf 14698586323) (lf 14698586323)) (lf 2023543)) (node (node (lf 837756402579759250) (lf 1026937269984591912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820293674) (lf 9372026973210245202010) (lf 34088820293674) (lf 34088820293674)) (node (lf 1777879) (lf 909815093041643552) (lf 1777879) (lf 1777879)) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 6863008549512073887796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 675616917301673996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123709958062240) (lf 909823889134665776) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 647199) (lf 918820090991149084) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 7896161326730020814902) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 7453376399873705295892) (lf 5436465227) (lf 5436465227)) (lf 60480320979018)) (node (node (lf 12147925125) (lf 963864884028997672) (lf 12147925125) (lf 12147925125)) (node (lf 12550856883) (lf 8412679184486756958292) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 7231844337501482516506) (lf 48384216432660) (lf 48384216432660)) (lf 17114783959)) (node (node (lf 10805813403) (lf 1117012562409111592) (lf 10805813403) (lf 10805813403)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 792723701350400036) (lf 50033282596890) (lf 50033282596890)) (lf 3195163))) (node (node (node (lf 11074183301) (lf 819754097288069172) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 8486421107193269551156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382921) (lf 6494019602851450667020) (lf 14027382921) (lf 14027382921)) (node (lf 15772442819) (lf 7674755366246876266558) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731789) (lf 7527082315773431414812) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 9371927874227233570870) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480378728646) (lf 8191048005539336503318) (lf 999913480378728646) (lf 999913480378728646)) (lf 110620845065368920025317422)) (node (node (lf 14429905047) (lf 1053941275965161512) (lf 14429905047) (lf 14429905047)) (node (lf 4228309015) (lf 8855491114249139077204) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748119) (lf 855768598575562778) (lf 119311441748119) (lf 119311441748119)) (lf 69826438225983)) (node (node (lf 10805829787) (lf 1117021358502264872) (lf 10805829787) (lf 10805829787)) (node (lf 1144019321196298398) (lf 7453178234893030866952) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825498701911) (lf 7453376409769309945894) (lf 69825498701911) (lf 69825498701911)) (lf 3309863))) (node (node (node (lf 1188972292462395396) (lf 1035927976698888199) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241189) (lf 9371909858729212428340) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 8191264172823892541452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 909835983762571334) (lf 1892455) (lf 1892455))) (node (node (lf 11879587985) (lf 8633995046589074866204) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 8855401027962940342330) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 7674638250666331865110) (lf 14027432081) (lf 14027432081)) (lf 16174940336)) (node (node (lf 118757323341960) (lf 954865381221548072) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220062870) (lf 8855473100950141190230) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 8191147090228696973344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 6509830161) (lf 9150404810258172526636) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 7969849198544423469064) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 7674701312056231444522) (lf 140202833862871) (lf 140202833862871)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 7231790286609372577804) (lf 15369609413) (lf 15369609413)) (node (lf 53332689952801) (lf 855780693203468336) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918820095555379332) (lf 1117012563415990362) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90067113590792198824411146) (lf 8043618185729653817398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633099844) (lf 7453205263087864905748) (lf 43985633099844) (lf 43985633099844)) (lf 66527500754985)) (node (node (lf 46731190509587) (lf 9150611967044938924060) (lf 46731190509587) (lf 46731190509587)) (node (lf 131953275027628) (lf 9371954907919625748556) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134467) (lf 8191264178321450680342) (lf 14430134467) (lf 14430134467)) (lf 8121147447)) (node (node (lf 981886983952621714) (lf 1117009263874179112) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325099) (lf 9150612004428334268512) (lf 12819325099) (lf 12819325099)) (node (lf 1777877) (lf 972865487422292000) (lf 1777877) (lf 1777877)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8264961099116549947444) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 7305604284502109274124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 936845486898937904) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 1035913683047612444) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 8855392018564662329398) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8191264177221939052564) (lf 5302214727) (lf 5302214727)) (lf 15772434634)) (node (node (lf 7822230220957683957892) (lf 1035922479140667432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 9150566961834990714964) (lf 3557187621) (lf 3557187621)) (node (lf 972894631594852500) (lf 7453223280784909303834) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577650871)) (node (node (lf 720662262378037388) (lf 1080987063388209192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523341883) (lf 9372026979807314968678) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7969903257133114802212) (lf 120410684874907) (lf 120410684874907)) (lf 3178785))) (node (node (node (lf 73735) (lf 981883683873701940) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 7896161325630509187124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 7453277316283856453644) (lf 14564237449) (lf 14564237449)) (node (lf 57731139264581) (lf 909831585716060222) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 11879686285) (lf 8486529194683838267446) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 720658410730946582) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 10134659209) (lf 837769590141796392) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 9372062998708729348180) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 909811794104107034) (lf 122609976631495) (lf 122609976631495)) (lf 69826371108926)) (node (node (lf 10671579287) (lf 7822230229749414133804) (lf 10671579287) (lf 10671579287)) (node (lf 516145) (lf 7453223270889304653832) (lf 516145) (lf 516145)) (node (lf 69825364451415) (lf 909818391173873702) (lf 69825364451415) (lf 69825364451415)) (lf 3244331))) (node (node (node (lf 106507) (lf 1116992771199516683) (lf 106507) (lf 106507)) (node (lf 2751782921) (lf 9371927873127721943092) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 936825695689637900) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 972886378143219782) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 8634031075386093895708) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150611983537613340730) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 792716005171658774) (lf 15101206673) (lf 15101206673)) (lf 974899)) (node (node (lf 32437673631771) (lf 1080966172666970152) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623157) (lf 9150639020528540401750) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 7674701306558673305632) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 10805813393) (lf 8486421102795223040044) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 8191246156226359771144) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 7969885246033140170794) (lf 122610245099727) (lf 122610245099727)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 909801898902110216) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 909820590599782442) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 42334217707533) (lf 963886877550231636) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128485) (lf 8634103146174271488052) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314768067) (lf 7674521155976508391444) (lf 129207314768067) (lf 129207314768067)) (node (lf 135255434215622) (lf 936859780550099018) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 10134659219) (lf 8634040082585348653084) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 9150639005135377612858) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 8191210135125922136086) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 85232590831888008332066826) (lf 1008918473160097832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991285) (lf 8855446081551400173658) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 7453376406470775062560) (lf 14564384981) (lf 14564384981)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 9150611975841031946284) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377247941) (lf 8191020978444014092300) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332220182560) (lf 7969885249331675054128) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 253969) (lf 1117019159478976523) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 7822338321638029361206) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 7453277320681902964756) (lf 114912724033677) (lf 114912724033677)) (lf 13282196226605860044900)) (node (node (lf 10537312403) (lf 9150638988642703196188) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 9371972922318135263308) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 936831193247776790) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 18143888187405) (lf 1053959967663112232) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532085) (lf 9150666047623862812768) (lf 1532085) (lf 1532085)) (node (lf 2040025) (lf 747687705076613156) (lf 2040025) (lf 2040025)) (lf 3162391))) (node (node (node (lf 9463472261) (lf 1116978478555529244) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 7822257255745224917044) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 7231844329804901122060) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 999895881682239536) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 7527046286976412385308) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 8855401025763917086774) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449862223) (lf 936830093736149012) (lf 7449862223) (lf 7449862223)) (lf 62129856929895)) (node (node (lf 10256777044238822162438) (lf 918833285130780712) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 8486529211176512684116) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 7453277323980437848090) (lf 52232775721031) (lf 52232775721031)) (lf 16712122584)) (node (node (lf 6375612447) (lf 1117018059967332392) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 5460866824533992112136) (lf 105015911309487) (lf 105015911309487)) (node (lf 999919527894007962) (lf 7453250308979743342630) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))) (node (node (node (lf 1237127) (lf 1116991671687872519) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 9150539922645040398388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 7674701295563557027852) (lf 118760544960648) (lf 118760544960648)) (node (lf 57181383196708) (lf 8191327250706466537534) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 9731940489) (lf 7527091322972686172188) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 9150620988537844842550) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078755344) (lf 7453250300183650320406) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129789796432)) (node (node (lf 10805747849) (lf 1008906378532012072) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 8486511197877514797142) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 6493992592248802672672) (lf 135804653068439) (lf 135804653068439)) (lf 140204243140798)) (node (node (lf 14966841503) (lf 9371756731943835041836) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 747672311913824264) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 7453277332776530870314) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 9150539918246993887276) (lf 6644129827) (lf 6644129827)) (node (lf 55531042021381) (lf 5682263784414951669772) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161194654) (lf 972870985383084074) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 81000833945388945089052676) (lf 1080980466318344203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 9150620987438333214772) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173263995074) (lf 7231817312605183361044) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 135255433986214) (lf 972891876104011856) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 10403111059) (lf 8412724189696705167388) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 8634031101774372962380) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151123) (lf 7453376400973216923670) (lf 5839151123) (lf 5839151123)) (lf 1859763)) (node (node (lf 120409073885339) (lf 963886874261880872) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 9150621008329054142554) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 7969903254934091546656) (lf 136904298930391) (lf 136904298930391)) (lf 3293453))) (node (node (node (lf 873787397950718084) (lf 3162479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 9150638997438796218412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 7969903263730184568880) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385035) (lf 810733698323644444) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 8633995060882726027318) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713499443340) (lf 7674701299961603538964) (lf 112713499443340) (lf 112713499443340)) (lf 13282196226605860028456)) (node (node (lf 10537312389) (lf 819749693805658152) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 9150639015030982262860) (lf 12282405043) (lf 12282405043)) (node (lf 48384216547396) (lf 82470754910230) (lf 48384216547396) (lf 48384216547396)) (lf 16712130775)) (node (node (lf 17594132365324) (lf 1008926169741606952) (lf 17594132365324) (lf 17594132365324)) (node (lf 1482909) (lf 9150621013826612281444) (lf 1482909) (lf 1482909)) (node (lf 51683154083914) (lf 7231916400593078714404) (lf 51683154083914) (lf 51683154083914)) (lf 3293463))) (node (node (node (lf 10000375941) (lf 136347495235591) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 7822338320538517733428) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564253893) (lf 738667311682322444) (lf 14564253893) (lf 14564253893)) (node (lf 15772475619) (lf 7969885257028256448574) (lf 15772475619) (lf 15772475619))) (node (node (lf 927837191354318982) (lf 9150359765465805717532) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7010456384819777716246) (lf 13893198023) (lf 13893198023)) (lf 69826438324327)) (node (node (lf 14429642899) (lf 1008905279020367912) (lf 14429642899) (lf 14429642899)) (node (lf 3691405351) (lf 9371972926716181774420) (lf 3691405351) (lf 3691405351)) (node (lf 4353854988144777773126) (lf 7453340374375221149722) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 2040024)) (node (node (lf 4228112407) (lf 1117019159478976552) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 7453160220494521352200) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 7453340380972290916390) (lf 69825498701915) (lf 69825498701915)) (lf 3211559))) (node (node (node (lf 9740061023700435124228) (lf 954863185621057590) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 8486466143189543338036) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 891789699013197836) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909249589412) (lf 107759522349124) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10805715081) (lf 9150404801462079504412) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 9150503897146556252218) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 7010555464011580047382) (lf 16174948559) (lf 16174948559)) (lf 1974480)) (node (node (lf 87970997764232) (lf 1080963973643681832) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107989974220161190) (lf 8634103164865969160278) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 7453277327278972731424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)) (node (node (lf 2214830097) (lf 8264961094718503436332) (lf 2214830097) (lf 2214830097)) (node (lf 6644359235) (lf 792708308187611144) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862875) (lf 792727000287936554) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 9150548925446248644652) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 6272559594774731063308) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 7674701315354766327856) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 1117010364392734806) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 9372062981116543303732) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7010483405318030360596) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 118754638626904) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 8486529180390187106332) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 9150566957436944203852) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 891795196973989910) (lf 14295916739) (lf 14295916739)) (lf 8523817079)) (node (node (lf 981871590655615122) (lf 1035944469373550632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34088820293658) (lf 9372063002007264231514) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101272277) (lf 7969930276531855818784) (lf 15101272277) (lf 15101272277)) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 7527091336166825705524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 6125012663782550487052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709957996704) (lf 7969930285327948841008) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 647215) (lf 954848888546983964) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 8043735279319965663286) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465223) (lf 7674737328758622568468) (lf 5436465223) (lf 5436465223)) (lf 60480320978986)) (node (node (lf 14295408773) (lf 981879282806915112) (lf 14295408773) (lf 14295408773)) (node (lf 12282388643) (lf 8486466160781729382484) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7305631313796454940698) (lf 117112149942421) (lf 117112149942421)) (lf 17114783927)) (node (node (lf 88521223348365) (lf 1026943867054456872) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 9372063007504822370404) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 7453340379872779288612) (lf 122610245066955) (lf 122610245066955)) (lf 3244315))) (node (node (node (lf 13221666949) (lf 837768495797583924) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 8633995059783214399540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253833) (lf 7453250294686092181516) (lf 14564253833) (lf 14564253833)) (node (lf 15772442787) (lf 7969903271426765963326) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473613) (lf 7822230220953321111580) (lf 3288473613) (lf 3288473613)) (node (lf 11611234445) (lf 8412724203990356328502) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 7010483406417541988374) (lf 1712209) (lf 1712209)) (lf 110621361578709332567638062)) (node (node (lf 118209782145171) (lf 1080962874132037672) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 9150639019429028773972) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 891797395594592282) (lf 122610110881991) (lf 122610110881991)) (lf 69826908110942)) (node (node (lf 10805829783) (lf 1117024657037197352) (lf 10805829783) (lf 10805829783)) (node (lf 1144019321196232862) (lf 7453205256490795139080) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690001951) (lf 7674755353052736733222) (lf 53332690001951) (lf 53332690001951)) (lf 3326247))) (node (node (node (lf 1188972292932182022) (lf 1035927976698888203) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3288670247) (lf 8265123228703135580212) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385788735498) (lf 909804097522712588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029942616135) (lf 936857581124190278) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 9150503880653881835548) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 9150548933142830039098) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 7969786155846221561878) (lf 132506252353741) (lf 132506252353741)) (lf 16174940336)) (node (node (lf 118757994446984) (lf 963872580610506792) (lf 118757994446984) (lf 118757994446984)) (node (lf 9076653868811560468630) (lf 9150621006130030886998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 792721502327144480) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 10625756950164884652048) (lf 9371765739143089799212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 7969849217236121141290) (lf 123710025162911) (lf 123710025162911)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 9371954890327439704108) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 7305577262904345001996) (lf 13758931077) (lf 13758931077)) (node (lf 53332287299617) (lf 855780693606121520) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828891648401540) (lf 1035951066443415563) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884478223274941366282) (lf 8264979114614571089974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099788) (lf 7453223277486374420500) (lf 43985633099788) (lf 43985633099788)) (lf 66528037642341)) (node (node (lf 46732801187861) (lf 9371972895929856196636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 8486529206778466173004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 909809595080851478) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 1286173) (lf 1144030862041055272) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 9371972933313251541088) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 972865487824945184) (lf 16711885013) (lf 16711885013)) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8412535051706494795828) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036163) (lf 7453178237092054122508) (lf 14430036163) (lf 14430036163)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 1053928081825529884) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 9150539923744552026166) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 909808495569223700) (lf 6375989323) (lf 6375989323)) (lf 15772434602)) (node (node (lf 1237015) (lf 1116987273641295912) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 8412724220483030745172) (lf 3557187605) (lf 3557187605)) (node (lf 117112082825364) (lf 7453232287984164061210) (lf 117112082825364) (lf 117112082825364)) (lf 9372063017957162926262)) (node (node (lf 1302559) (lf 1117015860944044072) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 9372063008604333998182) (lf 8523341879) (lf 8523341879)) (node (lf 122060489244874) (lf 8191264186018032074788) (lf 122060489244874) (lf 122060489244874)) (lf 3211553))) (node (node (node (lf 188423) (lf 1008905281637974068) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 8265096207105371308084) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335753) (lf 7969786150348663422988) (lf 14564335753) (lf 14564335753)) (node (lf 57731139018789) (lf 7969930293024530235454) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957257) (lf 8486313007608072929308) (lf 5435957257) (lf 5435957257)) (node (lf 11611185293) (lf 8855464076158700388406) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 7453223278585886048278) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913489)) (node (node (lf 14563860629) (lf 918834384642424872) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 8486484176279750525014) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 909811794506760218) (lf 122609976631447) (lf 122609976631447)) (lf 17114775774)) (node (node (lf 12819095707) (lf 8264952087519248678956) (lf 12819095707) (lf 12819095707)) (node (lf 516129) (lf 738665112659066888) (lf 516129) (lf 516129)) (node (lf 69825364418639) (lf 909818391576526886) (lf 69825364418639) (lf 69825364418639)) (lf 3260715))) (node (node (node (lf 221195) (lf 1144014369970962486) (lf 221195) (lf 221195)) (node (lf 7046766631) (lf 8634085131775761973300) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 8191327223218675843084) (lf 129206375243971) (lf 129206375243971)) (node (lf 4353927054535982596134) (lf 972886378545872966) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1543675923) (lf 8855392004271011168284) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 9371972912422530613306) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 7305766419586253045782) (lf 16174948497) (lf 16174948497)) (lf 811091)) (node (node (lf 32437539397651) (lf 1116994970222805032) (lf 32437539397651) (lf 32437539397651)) (node (lf 450601) (lf 9150666042126304673878) (lf 450601) (lf 450601)) (node (lf 66526963769429) (lf 7969849211738563002400) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 15100813469) (lf 8633995055385167888428) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 7674755336560062316552) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612375) (lf 891806191687614506) (lf 140202699612375) (lf 140202699612375)) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8486457131592242069548) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 8191327221019652587528) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699579551) (lf 7969930282029413957674) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 42333143932933) (lf 1008922873824018516) (lf 42333143932933) (lf 42333143932933)) (node (lf 2751766537) (lf 8855464075059188760628) (lf 2751766537) (lf 2751766537)) (node (lf 981897982156300482) (lf 7969669061156398088212) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135255434215590) (lf 8191327257303536304202) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10403094675) (lf 9150548916650155622428) (lf 10403094675) (lf 10403094675)) (node (lf 26941055115281) (lf 9150666026733141884986) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 855766399552307222) (lf 6107603027) (lf 6107603027)) (lf 2023635)) (node (node (lf 85232590957989897477251082) (lf 1035940071326973992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120606761) (lf 9150593986731289870426) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 7969885240535582031904) (lf 136903762043093) (lf 136903762043093)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 9371972904725949218860) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289221) (lf 666609717644263436) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 891809490222497840) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385041) (lf 1144040757645852683) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 8043699250522946633782) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260804) (lf 7674638249566820237332) (lf 114362968260804) (lf 114362968260804)) (lf 13282160193960349040680)) (node (node (lf 12147925139) (lf 9150666010240467468316) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 8855473095452583051340) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 8191327228716233981974) (lf 48933972369477) (lf 48933972369477)) (lf 7986667575)) (node (node (lf 17594132414484) (lf 1080981565829988392) (lf 17594132414484) (lf 17594132414484)) (node (lf 1532077) (lf 9372026976508780085344) (lf 1532077) (lf 1532077)) (node (lf 1794139) (lf 7453250307880231714852) (lf 1794139) (lf 1794139)) (lf 3211543))) (node (node (node (lf 10000343173) (lf 100064618266664) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 8043618184630142189620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 7305631306099873546252) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 96764406071344) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 9150548930943806783542) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027448523) (lf 972858890352525332) (lf 14027448523) (lf 14027448523)) (lf 69826572574827)) (node (node (lf 10256777044239291965446) (lf 954862082686615592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148056213) (lf 8634103163766457532500) (lf 12148056213) (lf 12148056213)) (node (lf 52232775720983) (lf 7969786158045244817434) (lf 52232775720983) (lf 52232775720983)) (lf 2040054)) (node (node (lf 2080595991) (lf 1144039658134208552) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 7453115184498247565320) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 7453277330577507614758) (lf 1826911) (lf 1826911)) (lf 3227941))) (node (node (node (lf 1368199) (lf 1116991672695062580) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 9371900851529957670964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118761216065672) (lf 7969849200743446724620) (lf 118761216065672) (lf 118761216065672)) (node (lf 125909316706469) (lf 972881980096708670) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715085) (lf 8264961085922410414108) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 9150639002936354357302) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 7674611229068567592982) (lf 14027448525) (lf 14027448525)) (lf 62129789796400)) (node (node (lf 14563942549) (lf 1026920777309929512) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 8855446079352376918102) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 7453223284083444187168) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 1318945) (lf 6863008545114027376684) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 7453250292487068925960) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 7969786166841337839658) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244337)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 9371900847131911159852) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 5903624713299868942348) (lf 14295802051) (lf 14295802051)) (node (lf 9371954918371161129118) (lf 93465871188010) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 9150639001836842729524) (lf 7046832169) (lf 7046832169)) (node (lf 1053962173398212802) (lf 7305604288900155785236) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1108012517094375590) (lf 114356592115792) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013723795) (lf 8634085118581622439964) (lf 12013723795) (lf 12013723795)) (node (lf 7583703081) (lf 9150539935839179931724) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 7674737329858134196246) (lf 6107586627) (lf 6107586627)) (lf 1728691)) (node (node (lf 120409073901723) (lf 981901273039798312) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272279) (lf 8191264183819008819232) (lf 15101272279) (lf 15101272279)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151012419) (lf 7969669056758351577100) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709958062288) (lf 8191264192615101841456) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 253959) (lf 819740897712603164) (lf 253959) (lf 253959)) (node (lf 129205167022243) (lf 9150503894947532996662) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968211596) (lf 7969849205141493235732) (lf 114362968211596) (lf 114362968211596)) (lf 1925227)) (node (node (lf 12147990677) (lf 837764092583575592) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 9150666036628746534988) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547348) (lf 6125039693076896153626) (lf 48384216547348) (lf 48384216547348)) (lf 16712130743)) (node (node (lf 88521223397525) (lf 1026940568519524392) (lf 88521223397525) (lf 88521223397525)) (node (lf 1417373) (lf 9371981942711529554020) (lf 1417373) (lf 1417373)) (node (lf 51683154083866) (lf 7674638258362913259556) (lf 51683154083866) (lf 51683154083866)) (lf 3326231))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8265060178308352278580) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 6494001588452941152268) (lf 13356277897) (lf 13356277897)) (node (lf 15504007363) (lf 891817186803892286) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 8634058111277509328950) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 7453178242589612261398) (lf 14966972619) (lf 14966972619)) (lf 69826438324303)) (node (node (lf 12282224791) (lf 1026919677798285352) (lf 12282224791) (lf 12282224791)) (node (lf 3691405335) (lf 8855473099850629562452) (lf 3691405335) (lf 3691405335)) (node (lf 4353854988144777773078) (lf 7969849208440028119066) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 2089087)) (node (node (lf 6375596055) (lf 1144040757645852712) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 7969669054559328321544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034719) (lf 8191210143922015158310) (lf 53332690034719) (lf 53332690034719)) (lf 3227943))) (node (node (node (lf 1188959098322862084) (lf 963870384875814966) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2751782949) (lf 8634040095779488186420) (lf 2751782949) (lf 2751782949)) (node (lf 58829979639883) (lf 7674755338759085572108) (lf 58829979639883) (lf 58829979639883)) (node (lf 125909249589412) (lf 7969903275824812474438) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879456905) (lf 9150422815860589019164) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 8855392020763685584954) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 7305703369191469744150) (lf 15101206733) (lf 15101206733)) (lf 1974448)) (node (node (lf 972865490509791368) (lf 1116992771199516712) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107989974220161174) (lf 9150611998930776129622) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 7674638256163890004000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 53328528777233) (lf 8412535047308448284716) (lf 53328528777233) (lf 53328528777233)) (node (lf 3615931174303144902723) (lf 792708308590264328) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 123710025195679) (lf 7305766430581369323562) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 6493920523659648335884) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7969849220534656024624) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 1144031961552699403) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747504683) (lf 7527109351664846848054) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 7231844334202947633172) (lf 42336231399437) (lf 42336231399437)) (lf 66528037642343)) (node (node (lf 7748434236364146507923) (lf 8634103132980131954716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8634085144969901506636) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 7674755344256643710998) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 981886983952629915) (lf 1053958868151468072) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34088820228122) (lf 8486529217773582450784) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101272277) (lf 936836690403262496) (lf 15101272277) (lf 15101272277)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 7822239241346715402292) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 7010456379322219577356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1013431976446263456) (lf 8191291214212866113584) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81605370723245044590002182) (lf 1008892084880736284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944578930204834) (lf 8265096208204882935862) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6376005711) (lf 891794097059708948) (lf 6376005711) (lf 6376005711)) (lf 58830449360938)) (node (node (lf 14295670933) (lf 1008900880973791272) (lf 14295670933) (lf 14295670933)) (node (lf 12282388627) (lf 8855401042256591503444) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 7453205266386399789082) (lf 118761551708356) (lf 118761551708356)) (lf 16577781975)) (node (node (lf 10805813389) (lf 1035951066443415592) (lf 10805813389) (lf 10805813389)) (node (lf 4228341807) (lf 9150639029324633423974) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 7453367401470543560740) (lf 122610245066907) (lf 122610245066907)) (lf 3277083))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 9150503893848021368884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335813) (lf 765688909446594572) (lf 14564335813) (lf 14564335813)) (node (lf 8634112179769926238370) (lf 8191264200311683235902) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957261) (lf 8043591149838238384156) (lf 5435957261) (lf 5435957261)) (node (lf 11879686309) (lf 8486511180285328752694) (lf 11879686309) (lf 11879686309)) (node (lf 53331750412365) (lf 7453205264187376533526) (lf 53331750412365) (lf 53331750412365)) (lf 110621361578709332299202606)) (node (node (lf 7896026205551422750854) (lf 1116991671687872552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7986405415) (lf 9150666041026793046100) (lf 7986405415) (lf 7986405415)) (node (lf 122610110881943) (lf 7674755346455666966554) (lf 122610110881943) (lf 122610110881943)) (lf 69826908110910)) (node (node (lf 12819112095) (lf 1144046255204073512) (lf 12819112095) (lf 12819112095)) (node (lf 1144019320927797406) (lf 6125057697579801018376) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701855) (lf 7969903258232626429990) (lf 69825498701855) (lf 69825498701855)) (lf 3162411))) (node (node (node (lf 1122437) (lf 1116992771199516679) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 8634058110177997701172) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 909804097925365772) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029942616103) (lf 936857581526843462) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 9371864809538799108124) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 9150566947541339553850) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 8191147084731138834454) (lf 132505178579089) (lf 132505178579089)) (lf 974947)) (node (node (lf 118757994430600) (lf 1008908577555300392) (lf 118757994430600) (lf 118757994430600)) (node (lf 450613) (lf 9371981935014948159574) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 792721502729797664) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 10805829789) (lf 9150422824656682041388) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 8191237149027105013768) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 7453367404769078444074) (lf 140202833862863) (lf 140202833862863)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3293535) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 7453151215494289850380) (lf 15369674949) (lf 15369674949)) (node (lf 53332622901328) (lf 7453367408067613327408) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 918828892453732493) (lf 1117015861950873696) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267570048622602) (lf 8412553067204515938358) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336164282380) (lf 7453232284685629177876) (lf 42336164282380) (lf 42336164282380)) (lf 62129454227497)) (node (node (lf 10182836931262867980292) (lf 8634112140179386712092) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328720) (lf 8634103159368411021388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 909809595483504662) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 18143888236565) (lf 1008923970718318632) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 8855473106447699329120) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 87968313049120) (lf 16711950553) (lf 16711950553)) (lf 3227925))) (node (node (node (lf 2483200005) (lf 810733703893778460) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 8633895980591412068404) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 6125039685380314759180) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 972874283515314224) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695889) (lf 1080949679992406044) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 9371900852629469298742) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 909808495971876884) (lf 7449731147) (lf 7449731147)) (lf 15772237994)) (node (node (lf 47830836371475) (lf 1144008871808172072) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557072917) (lf 8486511196778003169364) (lf 3557072917) (lf 3557072917)) (node (lf 118761551593620) (lf 6494019610548032061466) (lf 118761551593620) (lf 118761551593620)) (lf 2039929)) (node (node (lf 2214846491) (lf 1035953265466703912) (lf 2214846491) (lf 2214846491)) (node (lf 8523341855) (lf 9150666053121420951658) (lf 8523341855) (lf 8523341855)) (node (lf 122060489244826) (lf 909817291662245924) (lf 122060489244826) (lf 122060489244826)) (lf 3244321))) (node (node (node (lf 319495) (lf 1026919680147488820) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 8412670159695316156468) (lf 127005875298467) (lf 127005875298467)) (node (lf 118761216065732) (lf 792710507210866700) (lf 118761216065732) (lf 118761216065732)) (node (lf 57181383442500) (lf 8191291221909447508030) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 3288604689) (lf 8633886960198017777692) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 9150611981338590085174) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7969732112650693017622) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856913457)) (node (node (lf 10805764233) (lf 954863182198259752) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 8855419057754612645974) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 7969930273233320935450) (lf 118211661586583) (lf 118211661586583)) (lf 17114775742)) (node (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 4228259873) (lf 6494001586253917896712) (lf 4228259873) (lf 4228259873)) (node (lf 69825364418591) (lf 8191327237512327004198) (lf 69825364418591) (lf 69825364418591)) (lf 3309867))) (node (node (node (lf 352267) (lf 1035930175722176523) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 9150593965840568942644) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 972854492306014220) (lf 129207314784459) (lf 129207314784459)) (node (lf 4353900032388126785574) (lf 108859033976902) (lf 4353900032388126785574) (lf 4353900032388126785574))) (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 8855473085556978401338) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 7453340372176197894166) (lf 132506252353681) (lf 132506252353681)) (lf 811059)) (node (node (lf 50031738724379) (lf 1144016568389681192) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 9372026971011221946454) (lf 991287) (lf 991287)) (node (lf 1549304248486510676) (lf 8191210140623480274976) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3227913)) (node (node (lf 123705863938193) (lf 9150503889449974857772) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 7969903241739952013320) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 7674755355251759988778) (lf 122610245099679) (lf 122610245099679)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p32700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e1ed83dd1ad92a6e8178acf0b822b4c1dd8a9b07461c34360502f86a20d4c6704acf8b822b3a403c7f3100d40b641d87b0a05703f40a0502983be4042813c107005940960ea80cca047052c08b5021841e091a80fc4450add407617c8320a0370fac7af4f779eee0a8a3c7c05f0f1d40663ca80b69f6f017c7db50178b4218e280ac0f720271324066501181ee3d8626580cc811f3d84047500f89f218e2806c0ef01991e8641987a0a00b016c05b805b0f2620e43d490050281402e37084e0a01313e437a5007925e0eec49f50058696098a269c44309a5400e3fa877aa003016c04087771ea53ffe075809e9ffb03ac04c4ffb87d63f427a0cf41016d3fe61758f0e9fef1fdc401c83d10053fd617b80cc8f1f0d4412d407180b602dc3c7883b0ef601c40028f10862f0c5c0664ff38ea6179a7a1c0b71e86050a7f8c0e91fd93fbe4e589d10d9a275a7f6c06705f203327f1c1c900fa3f8a7f5c61509bd3fa602780a09fcf0d447874fe586b63c727f1c10106b63db27f0c2a30022060a7efc4f301993f76038877f0fb51dc606d84bb0ee13d4e259805b1ea53f6e05b878f107620242704fd988a205d2037c05b000e01ba3ccc799016d3f5e3a983c29fab014404c4fd380b6050a7e8c6b108e93f3e30d8eb68ee30a4402d87709f9b1e3c05b4fcb80b601d27e4c07510421e0a788cf1104a93eee7dd80b69f8f0eec4ad4fc580b609c401a806c9e133c2403a4fc380b601ba7e0c05b006e01ba7dfc61b09c53ef605d80c70ea61b5c7a7c6db06413c7602d8f4f10421f4c1298011000a3c727a7c05b0f061eb47a74f419e8209627ddc7950fdf20cc3f74fb985760c627dbc101038e01fc1c7835b03063e947dacf450f693c9600b80b71e4a1daa7d9c8210fbd1ffe3f987fe9ec33d8405b4fb18f2202da75bc0b709c63adc3c74faf81d20c627d6c0531f57083c1214fa981760c627d3c77f0f153e96080814085370e3c14d4fa38a1617242d74f0380ce3c0a7d0c07f05353e7e17c83189f3b3d143df4f9b90661f727ccc29d1f2f022c7cac7df10421e327c9c0e905b20c627c8c0e905b23da27c7c21705fa0ae27c6c2f904c53c0e17c8f029f173d143ed47978f2e02da7c4c37713c13e1e38f8f858ba61d627c1c32b07820e5279cc0e71e713e06252809c9eff0cfc1184f7d81ca28a27bdc0bb1e0d3de614e8f77816e3c943ec4f7590761f5a7b9c20b0cf6096a7b8c8390f9d3dbe3df877f90721dfa7b5c05f04ee3daa7b6c05d016e3d0c0a44f4d8fb23d341894f6b806601b23c4c83d0f113c2e78583129ed3013c04c4f6780fe017c1058f55053a1f347b2c83d0fb13d067a087ce9ec7017c7aa4f618f1e20ec3c34f3b80a20272514c04501311de63638a288eef1ffc05b87790f311da63e587d30ed21ddc3bd87fd1e751fe63c980b68ee302dc3c787930ed21dc43bd87f91e773cec0384f5f816e10d43c98f5d90721fe27adc7cb1ea93d663e988210ff93d5e26786129eab082c12a4f5387d610d27a8c3eb0a9610ea7a7c06d000605027a6c83d0fc93d2e0eb83d49e93131c0664f479e8602da79fcf3f016d3d1641c87a89e871ea47a0c8390f253cfe3ca8f3d9d9605023f4c7770fd13cee00384349e7306d478347a590761e923b6c05d0ed93cde02e803501b23cd60368f09816e3c243bd4f3390661eda798c1dd07a93cbe17f83d49e333c643e54f2d838e0502795c83b0f953ca641e87b29dff02ec77f47f590761fd2793c0b70f663c9641e87909e470bec1ea47bb8f7607d23b6c101016e1e3c3c887930ed21db43b887bb0f661ea40fa81850b92050a790c7710efe01d278fc7ab10661f4278ec14100da3c6e3d28f1990761dea78bc83d0f393c563bb87d29e270c041b84f118fa602dc3bb8796849b0bfc15a4245848a007412640af816202bc787c20b04a53c36086819a9e1702dc3f18f0990761e3a783c04d01313c1603383011e07083c1314f0180ce0c0410782649dff02f41ea4efd8e2a1d5a77dc01f0056090a77cc4d5094d3bde268861287a7134431743d187a6031c1e84749883214da2c3c5870e913bd610c821b0e213bce0a983709de305fc0d34eef8e2a1d62776c1e507aa032c3084eeb842600b2774c7210eb13b9e28885891dcb04c429c4ee389aa1bb227bc4f70de53b8639587469dbf03cc18c4edd85fe0ac276dc2fd05653b6623f84a685a3084416882b09daf158c2ad81168ae30fe42b84ed5899a0fe42474b2196423b54348869d16513b565978693164d2c865918b210d2e2c72769c3131da31f2c41d87e29d9f13440f185630c153b363fd8ecb90661eaa764c0c50059084e10982150e213b1e267848e9d8b042c2914ec38e0a1c2c2b64ec183b2182a75fc72b0e95205e41d88169d7b02e406082029d77167c3a64eb9818e080a75bc83b10113ad60938237005915c626684868ad715c4383856a9d63112c2b5460d87e63ac2304c60d01921822759c1d90c56132c3074eb189423abe26384869d5b090411d802c8aa315742a881709d5711b42d64ea9842e0ac2753c4eb09f60332752c11503292d0638587070d092cde59b8b410af22d9a59bc57b0afa2cda751c5150a2e00b2750c23d12a93a7e18586ea9d3b0cac1da83929d37172428585ac9d330dfc1c489650af625824b6c37f071225b274bc30b0589) (ReplayFast.packedGroup 6 0x94c0ce8f7d02be0d546418fd105ba33727fcc34b1f2b0e2c1e747d78b9616b22a1c209006a3f72106c20d0a851e4601d820901163e5414e454387c235a21bcc2bb033a3df2106c79118a20afc06a820d1ff2059464f81a301fe00e4045878b0f3e3d140af8ce106b31eac1bc811e841b314406a82bf05c6083464f81a30072022c3c687e90fad0d3e67083770f55083662880d5057e0b8c0b28be1006205640b3806d19c2375c3bd81c702023fcc3d28f75069e0d640a1829d0a86083438147b18f6220b27fcc28d17c10fde1fb83f50e2102de1a5815f19c201740e380b70f553fce0368f1b0f551e463c88be1051a1e445f08fe11fcf368c7f1c1b7009e039c16e80989fc3036c1718035057a08247eec29d1f2e1f6a3c9c7330be61d723c8c793036e1e427e9c74f0daa37727e8c2e3057a2b3e01f8fcc8f23059464f804501ce0b8c7be809b0576057c670879101c637542528dd100822b3c7e6c209067e0a747e4c2310f8e1f6a7dfc1a306e53ef67b887d89f770aec121437381fe3d9a1b5c36b0e120dca7d2c2e50152038c6ff845908a637dc7018df907ce19e412c8f999eb210d27cbc77f00d901d602d80749f1b019c8024f73898a3ef22ecc1d10bb11db60e5876c811f01ec0474f1180be3c427a0c05f1e811dc604087709ed712ec800476980c21da279bc1c11e6d3ad60998eb49ecf0bb481d4f5580be40c214dc07f05353d4625b8fbe9e7b02047e84f2d81023fea787c4c51fe5384e1788fe2945301847b9483d897a3d4241dc1c1205520e60349014906f07047e9483585d63d9a036c05b00d901ce02d8072830701f40c1425380be094a048c07b01210a8603f82a0853b01fc14e418580fa06120c4c07d031110de0308436886b018421a408b80f6022a239c08108e510ce03084328877018421d443980c210e20c3c07d030d095e02f825684b7017c12d425580be095212cc05f04b1052602e8148828701740a1414580ba05120a3c05d028d050602e814088e30204238408d80f60232419c4db09350a8e03f82a288eb020423a429f80fe0a7a3b7c8390edd209e41c88268f8f20e43e3479f90721e7a416c83b1f991d9e41d8766905720ec4164801907620023f9c7f3106d20a63f9882a90471fcc41148158fe62052408c7f3102120864108834903b208441447c990421f22409c83310391f1641988128f8320cc3e0476b907a1daa3bac83d0f89005e3ba80168ee71dcc00b476f8ede005a3b5c76b002d1d9e3b380168fb3017c7fc47ab8202017479647a9837e3f223cac0671f19161e396858684c7019c131426b80ce09aa133c06704cd0996033826484d3019c134415780ca055a3c9c28f1bb502de3d588330f2a02da3c8c1c700ba371c171807f0f2206743ec829d000a1ea441c8793016d1f663ec883d0fca1f5e18987d71bb51e4607282e300fe28a43c8829d04122b3e16e8da28f2301743ec883d0f2202de3d880b68faf1b7c6ee47b19bba12e4261903e8f5304040e3805d0f3e1ea408f83771f491e7679e87b11b9a1e748238e128f97130472984531c951e766f8820b1a9a01f470982e502b232ac3ce8c6301aa0afc01c81a31f311e766a68159195603fc6f8820b00fa384c172805f01ce057c5f880db04ee00cc7b5877b0efa20ec41e87670f961f5c3ce80171eaa3c3c14e86430e4a0d3415d82bd1b6a013c3efc099033a1f3e09085090e051ec679e8acf0f621f3c7ee8fbb1f2e410403e82e7071e082c15187df04ee3f9a3efc2e717aa1f7c5e34f9780fa0b9c6e28be11ad231441c780db034200c415f8f969fbb40cc0ac82e700fe3f846488d3d17a630f4019820b01b609dc15f8fdd05393f8603f815905ce07241c78fe104160a8c3ed8839209d41365e581a3178d3f8603f8c51193e0afc07f81a3053e1edc0c147b1959e1ec43e7cd451b8e379403e838f05e2082c3e74fc980fa03fc0cf81828f631ec481947d38ca600b23d8c2e7159e1ec47f0805f20a62f4c06d8277209a3f243e95053841601fc173838f0f9f0a8c3ed88390f9d414606d8f2180b63c843ed47b180fe0b9c5678f3d0f62082c0ac904f10721f6c151838f17a632448258f192099413e17387cf8f9e413602f835115a63c3a825c0db1ed53f7602f8fdc8f63039c03f82e7159e3cf45f08d3d00b6036c0e4838f02b2327c146803301fe01b43bd883b0f621f5c0c1819d1ed12b3e79e815f159d16462c890498e5a1d123efc0d5057e06843ef5043a08606840cf8c1ea08731240d18c9a8fbf01fc1c782a30fbe20843c6903b0006022a7f3c7db10721f3c02f82e71fcd40ee03f81c9071e40ec0c14fe187be35a23d9c07f0f821ef4419883d0fba1ecc7f04f979f2e0a7a79ed0431b9a384c6a68df11e7a33fa823c3e11af13cf608081c705ca017c1aa82751e1e3cf43e8504585763ce2821c3db1a8a371c6f28cf100fa0e3c178820b05461f6c41c87a91eb541061ef8d6aa07f37542298dd29f770f7c69b4f5b8392017c1ad8fa480eb036c03a444980be01d4224877b0ce620ec7ad4f6980fe0a8c14f820905763da46d145d98bb617647dd83c2a07b01a4224503b8f6e0a8a81cc60f0c223e6e28c85c28f6f3e6c3db47f190421fc2569c27515a540de0e3903586aa3c72819c3db1bc940c617881c9071e3c3c1e187cf10721fb2569c27b17d1)) (q (ReplayFast.packedGroup 6 0x3640df807d05d6017c7e5877b0f7620b2638c10502ad1eee638904b1c561eec7104ca59bca0bac6fb80cf01ba03447158c5b0f763884719867b1ec6387c78a81b50f0632947e8c03300e5387e17588351ec60aec78a80990f0600bc03947bb85d6112c7188e1f0f7600dc7b18fa59e3201ca6fbc2eb1f961dec7958f630f7638c2678c0171b8e3f4400b8cf11ada371c6f28df7015203847d24df79a8a37dc6b6504b898638ca6fbcdc7037e082c03e82eb1c621eec6fb8f1099e3005c6e38cf11fa309f47184fa59c56116470f82eb08a638c481f8e209bef31c471584531c66130c7104cf1802e37946e38d45200a057c6784773807e083619f811e802f005c10683e11ad50836106801704ea1dcc06d8be71fa23e923b9c20d002e09d46a082e50ee62f9c81b8ce520963154018806d0ef61df479587891e2e05840ac8e01194203fc0d1811f0242022c19c833f0a560aec6d38df700ae0ddc12982050485418e12a905d802a10d2825c017041a0b946a082750ee62f9c81b8ce51c0a0564650803320961dec3be8f2b1a8203fc13a807d05ca4174830cfe31b4d417e17286770dbe1b4a82ec7751e2e017c103833f046a09543b581230c7a102433d850907dd416e03e805f005e0134027805100da32846d38df70efa03fc103833f1e2e1dd43b58123081208d27accf5908713f86045811f0f3e1e2a3b9c20d002e09d46a082e51fa21dcc0e3879c8ee701f402f877304b2381433b8e028ee73c543cb87731bfe381422984c31bf13f461aa879d82be339200bc20d04160b947e882bf053a1f6c7b8877f0106005c13a87d907c20d5469b8ccf02b21e740af8bd29fa30f8400b8c3d1a6e083413a8fd117a63f8482d4fd184ea05946488fd120b73f8c69d4f6f8c3a3f2c7b781f4a0b33a242628e86a0ab3d14828c3550f551e461608790841b34f41068dc49fbb18740fa4fb58426091a1a6c3e706993e7630c854703ea3e740a14ed385ca19dc36f8ed304a936de2a5814898e312e471947bb8cee38ca3d0c82d0f751dce25c8e04802f0f8400b45d18ba2172c0a18fb503091d2e1a583ce869b1e843b9424b8d82191c32a824a802f083413a801680eb0fc481e4017841a082c171801701b601d41a6874b189131a60ac904e8f9f082c82a479d81b6412c0368031183d0d3603a801701b6083410582e3069a0564827874b857e00c47ee434d80ea005c06d820d0416017c171807f20a20afc60f904f01fe00cc82581610ef61df43bf8f2b1eea1d9c78b82531ec60a8c3218357069a1e7463787cf0ce60f946388c1f096210bc635844b207a31a42b3855f18ea1d2c295853b0e82266a3cec64301fe0b8c03f879d0f9f1fe43e2c17b0f9d1e7633983e5096210bc25b8c6b18e6158c81e407580ea005c06d820d04160b8c3ce87c5200a335c0f08db7017a3f2c3bd90559e563dd47fcc2531ff20a8a6dbcfe11ace013c82882bb197b06e404c47df8a8219cc81e47b783061edc15147c580ea005c7f08d67009e036c106820b00be0b8c03f8c9b01fe412c019877b0efa3cac7ba8f1704a60a7415182bb20ae06740bd8099105a03ac6c584b91b2501d600b820d0f3a036c10582e300ea3ce415d8f21053901d606d807506f73c543c18fca80eb0dec02780e704160b8c1298f6300ea1dec3be8f751e2e0a7415d8099033a416465f867719790dee7f081d70416017c171807f200a33740b081591b76415464e82bb01fe412c019877b0efa1e043b38f2b1e2e1f141298f6306961c941a686430fbe006c02881571b6e1504295812306f615fa3efc0e70fbd416607f803320af0ddc08f505184160b8c828829ca0ab036c10582e30a860a7464e87db0efe412a81fc3e70cf23e647b14fbd9f7a1f6a01ec0af07a1005e10682e3002e02a407180d5007a31bc5e38c75207e11643ea8c6908a61ffc63590538cf240ce1f38434807b005c07180a9041a0b8c01e8bd51b1640cc41a8f63061a1f543f986d31b2540ce6c8867908a6361201ec20d007a3f8c81950478daa3012819d0330fca2f2a819cfd117b53e26264903c807b05941068fe3007910c68028d16815f1ccc3ae403d82be401466e8fd11905005e106820b05c602bc00b8c4917aa0afc14e8fb30f1a40cc62490431f12326a00bc20b00be0b8c03f9047178e0afc41a829d0ce61f6c7d98f450f1a414c0ac8bcd038e04040a187970a8210c42588bf9207a0f941f88017007a2fd2829cbc7209a3e245e5504782ca057c82782bf208d413e8028c2ca08f082c171829d1f661e348028c83185a410601c81a3011540fe7b1867718ed3e2601c808a815f08340578f8920662f5281dc1b91ef940ce0ad90309f1305943f2c159200a2f32057c20d04161f945ea80e5008a02bc16e82bb057a3df404e8d67075a090c12282151e9b106c33446cb89e21bd216ec2e31e9a0a72057c2dd1efa0eb4185820b00be0b8c03f8835053a1b2c3ed8fb30f2e3dc405786bf1f110b7664d8fd105ba359a365c6cb1b2540c68028cd68fcb1f945e58fd11fc62f6a815c1b701311f963f29015857606dc7be500586aa3fee3ec8f1f0f551f96106820b05c620d414e87db1eca1e7c7b887e504a60c4c7fd835506ee400407f811f008240140af8d1ca00b1b8c33c815f1a16345c2258d0ca003057c6414ffb84160b8c14e87db1ee2) (ReplayFast.packedGroup 6 0x205c3d18c6e902f067471047c7839206fc6bc45d99ca6362c7ad819f1a2e056c65c44e5833a3df404c8bd5009a067c5e540b7818e0bac105807f00be080c05b862b09ca2fc46028c01071e07242628f7689cb031c101862b0ec60bac03f805f02be0dac2728c6318ee31cc616838f205e2a6c26285d91c25139602284ef013502de063820300fe02dc3d187c717e2139460247c78c2a3df402282bb01360a7424887e1094e204422784df097212d473940b7802e31bc16d80b68f4701fc6318c7709cb0e3c0e484b91eed02de5fe8f7d18dd00ee6e28ca5002e34f46e2803b17c202dc62884e5102e35a40df87a301a200c402d807d0f8e03dc6ea8fc30ef61df43c0882d0f121f0404684d703e91f1e6e280171a7a00ec5f080b718a21f1c2724817802e371401d80b718a2139469e881717c1327e31e8662902f03cc3e3c7a305f603440188fc30efa1e247dc808a8f470344018805b00fa06740d081a31ad2327c07981d70406059c0ac8dd719c2071c0808fc30ef61dfc3d281430a8e37643158ddd1baa12e417787f889cb00ec5f080b718a203440188dc51a7a373427282970ef63f0a272cd3d1b8a00ec5f080b718a20344018801709ca3f0a316c5a7031113960d08d6901e606746e681c9071e0bb4068805b00fa1dec3c28f75105a204414f82bb011218b418f86db09ca37546ee84c51bb2076411a44e5896e13946ec861503b2080a316c0f3018e377425c84c51baa376411ac62b040502de01d8be1002e02dc11a82fb050e35b211ac7a3016e00ec5f08fe3050e368a05bc01701d200ec5f08d3d1b8a02dc6b480d9046a0d646e682fb0c5a00d40198da3193e06e47c8462d81b206fc02d807d00da1dec3c0877f0f4a40b43e081f50c5a338408088370f56060c0c285c906960e2c6ec87b983ca0f3a316c06503c203342588ca50ff10d6614b877b00da000c0028f66852f0e3c176902d1eea1ec400882a2846b03a40ce819f193e0134106c2db013102de00b80e900762f846e28d3d0c5a0a5c6e682fb1fc6368c01a820d014e02dc0da8c9f1f723f3205bc0350412016c039877b016e3dd464f904505390836036877d1e2e08d40da8c9f01fe083214bcbe106b206d464f80ff00661ec414b87b48f630e3c0e481828c5b005c074803b17c2371469e819d1f22368c01a83591b9a0bec0eb82030c2a08d405380a5015203746ea88390c5618b46e98dd91bae1514039877b1eea205c8338f68846b075c01a820900b601b405b8c9f02b21ec467040b78efa1dd478b877b00fa03fc19f8767046208d409182bb081202da3d8c06d1fe61dec1a58f75079e0e2c65282a286b32f847c88da3006a03a4176838f1ed20a863ed82978efe01ca05bc09900a2374201dcd3d002e03bc01d82a106b235a41ee8dcd05f602dc14b8da286b331440778dc502ca327c07f803903461ec46e682fb03ae0c6419082bb0db6057c67081c706b21e2c3da882f0116060c05380a907163f4c1ea435981fe1e7c7a283588f63068c01c80ff05da0e3c0e48fbf0306081410487b50f72368c3cf8fb30092047c14f83391f750a8601d801705421ef405b8da285430a843d1cd6907ba37321a7c2d9013a13c419142a180763f9c05bc2891bb500ee00b8dc51a7a02dc6b483dd1b9a0a84628803b1b460bec077829785ae0c6201dc0d30342082401d82c10f22022c14b878b193e3d143e3815b069e08c2150c0171a7a371405b8d6907ba37340df80630f7a368c10487b1014e02a40708dd515a6376415087a302b605a46708dd70202151c0a187a71eca0a7415d903a8f471ef46d18209008a03bc69e8c9f01fe00fc19f87731f9a1e8c15d87c9013a08d42528d451ba10a860ce819f1efa327c15d815b02d233841508dd695a70bec0f290108f631ef46d18ca50f610a5e10480ff007e0cfc3b9879b0f4640b43e487a9052e08c23dec2fb1f251ec683282fb037e03bc03182090f7a327c0ad816919c2375c08087b11f3a12c456947bd841201140df80ef01fe00fc19f87731f9a1e6c3d18f1705761e9481687c90f7a02740c2823503ea376c74d865d0286374467084a502c6375430e8dd6a0cb0bec0df80ef00c601f40ce819f1efa3e4464f82bb1b46056c0b4820919c2375c0808ca520c90a8608081bf0a8e18640a187a70f5e3d9441182a120cf05fc2f0506580ba0a743ed8f651e8a3ec40a184b10a8e2b4e56980cca09706e4710c2db1ef9387e2c285110e911ec60df807d00ba04043b690190f6e3764765838b03ca1d2c3d5437987ce10ca05bc01701de018c6e28d3d06f20bec0eb80b718a2057c0b28ce1193e1ec406b8dd51bcb0c8427680cc8f63068c01c8ca5038e017417d80ef00fa0c6415d808b0f621e1a6a2c65d1bb502de17d80ef02ca327c05b80a71a8a35b67c98da29a8b00fc678d0151f9902de05b8ca585de377205bcd3d02be338408081c700ba018c0eb80cd096201f480c80b70f2e3ccc1e78fb3071632947b443799b8a34f46e6838f06f231440b2815f193e0dac81781a312b60ea445743799a7a37340e48dc5071e005c0af816519c240bc64f810102820de43d38da31e523e44652c19d03052fa616d8f3886f3082417680ff007e3d9c1bc8fcc95a707946ec47bb8fe61f5200bc0171a8a37946e38cf117d22b4c65287bb1ad937de3bd8fca8f77))) (q (q (ReplayFast.packedGroup 6 0x3f140368cdd0062135a2a1c2eb206d135e7c88c2c852f0aec16c85431b6902de01d8017016e0a5c5e9818709ae333c3d980b301de0784175820b1ab61b447b186771ab91ece0778dc489af061c26b46d185f61f343ea8f650fe60a8c14e838b05760f5418f874f0db61b546ae44d781de0bec175820b06aa1f6426b87cc852f0bec14b80bb01de03cc07b8bd517fa17440df8d450972301214bc2970ba20a5c3688bd5037e1ecc5e681e100ca36f2368c2970ba20a5c601829717fe072c60080b305f61ecc5e681e10da21b6c18f82bb106a19dc60246d185d61f3c4048d1b0406368c3a78c050cee1b443dd8f629a37185431584e317f92ffe17d82970f662f340f080651b992fd60f082fb05d606740ac8161179641345ff80ff1f222f6c137803f067e1f3c7e6879b0576048c04c852b00a22fd23d9d0050ba309f4601429785f617440418d8f0f66078468d8ddd052e06fc6c8429785d6018c105807f00be0a5c18c4ddd82b606ec35f88bc9a37020c0ad90428f67363c17d8d1b0f6609f468e4dd58c8e19a26e9d00519b9364613e8d909b1f057c17d82eb0416059418c82bb053a1f6c7d98f450f1a41043ebd051190517463eb85d11b1e1db43eb8d8f189206fc6e24d8f83c2018c17d82eb041601fc02f80cd0962363c6ed81bf0f2e3ecc7dc829c9b1f018c0f082fb019a12c41758dc5037e072c6c78ad309a2364c6c58d850cf63d8c3ea87f30da61b746c84dc580c607846dec2fb1b9917462e8904f0edb09f463a45d19b8a346c6e985d10f7a37422e8cddb00c60bec175807f1baa07946de876d020217440fa90550f7d36f613787bd1b79376e3de8dd984de359a6eac2eb00fe017c06684b120aa1fe26e9c2eb041606742728f9105760a743ed8f4520a237461378cdc9a37371403182fb05d6082c03f805f200a373468d87f90f2e3dc47d988210fb20a8c14e834b07160aec1e8831f0e9e1b6c36a8d1e9a37079468d4dcd819a12c46a24d1b9a36130425b8d0d08a610c26e2c1bf038e335a3ebc15f0fad368e1d483d49a8b0bac105807f00be1fe43cb8f711f663fe23ebc1d705f60bac3eb819d0a1e30b40da8fe31906337407f826f159f1dcc41dc7cf0f35143e0eb82fb05d6082c0e381010f6e0e2c1e7834b0a1e1eaa3ebc2fb05d605943d98c2d19063e447be8cdd057609bc56747b385d6082c828850f8f4e135e18c8f6505760a7214bc0cd057612c47bc40b780760bac105807f00be005c05b80ef01d203cc07b8bd317e22f545e387c717fa0e3c0d087b30f6e0a8c14b81f500063d943c38fb109ae023205bc03b016e35345e9850f0f830f7469b422985d6082c02f883b007e03f43d387ad1e2e3d9478a811f053a08a43ec424b8f220d440da8c91039a092a287c50f0f23057c667450f86b60734125835782ca3242125c0fd02821eb478a87d9030f09f46ad410385d6082c7c88f7d1a760aec137829d06a23ef205bc03b05d6082c03f805f002e02dc3e087c717c2092c5f88bd5071e3d9c3d982a3020607d43ee8f651e663ec43eb818684970bac3c887c7010635146da80491976056c0dd8ca505d6082c65580ff0f6e0e4401c87911b6a01fc02f88bd05ae092c3cd902d1e561d9c0c287d91ec6190c28783570e05092e08f8339049535161058fbf1f6e35125f0c08305d6082c0d0904317aa35e41c782a30fb63d147ad815b19ad1f061058d6d0f822fc47df8fb717c11f063e0815f19751f061058fbf1f6e1f026b6c08305d6082c0d18a9b17e241341c782a30fb63d147ad815917992a6e54d816519552a6e175820b071e0a8c3ed8f451eb61f060af81651905172e81787d8816f00ec175820b00fe017c05b8a9b0f8e1f045f88bd5071e3edc3d982a3179a07d43ee8f650c2a3ccc7d881870b4e172c6008ecf17f2130c60247c18f82318c1ee8c488f8300ec00b8da302b61f026b4ce5905d63d8c33c8e4b08a6113c25347c19ad2396c3e38d69195603fc6d18d79008a0bac105807f00be1f0414e82bb013a12446b683228f831f747b28f330f823ec40c281f5098a130c2d386151cae3b3c7254da39ad232ee65d8cfe9adb1b6c2788e5309723f6a6b4c20b1ece3edc07f8d4599c2056c69ec3dd193533861ee8cd6953702dc01d820b15362fc47b38fb701fe2f865e6815917952a6e05b803b1536318c7db8be0953706dc54d4cbba00a329613e8e5898e73d140af87a28bb3082c7b38fb701fe400205bc017007602dc63985d90f972fc41ee8bd48bb30bac10585d918c6410c1c782a30fb63d147ad815b1859176603187c7033a0bac105807f00be3df415d829d0fb63d947a28fb1096203342ec87a303c6395c25b87ca8bb3018c25880cd04160bac0ce8f7d05760a743ed8f711e8a011404d85d909e20c822eccf5b194a078c2ec815b096e32ec0cf8d8e994b06747c88cdd1a3a09cc63bc3510fb131ce05b819d00760bac105807f00be2a6c5f8838f03920a8c3ed8f651e8a3ec47ad84b1179a31ae0329024953700ec175820b002e2a6c631838f05461f6c7a28f5b17c3057c6164a9b85d6082c7c88f7d05760a743ed8f451ee2057c3d18f5b205e337413787d88f47414467f40b7833a00ec00b80b70f462f1c16d84e48f471f1c175820b00fe017c3d1881718c631dc1c782a31eca3ec4261845318d51e8e175820b00be) (ReplayFast.packedGroup 6 0x8346ed80e1069a05c41f7837309da0c821b9cddb01c209bc3de8db8869b117413e8e82841b033c05381ed05f6082c1a681e107de0dcc070820d09ca20e42ec82bb053a20d43ed87dd1ee23ccc3ec834b079e0e2c3d484308bb3011417d85cb813a13a418f44e5869a078417d80a719721ef46dc883b016d08360f082fb019e13940cf820d057620e441a8431997e19ec659437385f6326c3de80ff1ace00fc7e682bb09ca2b3a1a6c0a3019e40c40708431069e374c1b9834c8a8711740b8434d8416017c22c8453200a320c6868d0b016e03fc01f834c86e74014368420d833e038465c41ed836e38820c0c20d03da060401d808d0f9602a405383731af203847298ca508b239642298e49207e392a1b9cfb702b63382106c18100760234053816502b21f1a0f6c181023200ec04680a7002e08345f0837303da31221b9c017007602340538181033a3e441b98bdb04de1f121b9c20b014e033c08c820d09ca0aec14e87db1ee20674026809b1f220dcc6da826f1ad10dce105829d0fb63dc408c820d17c206740ad85430b9508360ce8d6d15362f1c3e388170f89060601d820b011a028c05380cf002e08341b981810bb22fc46558d7901fe0384729834f1b6a09bc3b3434f808a0d3a3b3c0450416017c01f8fcd0ee60aec3cd809d0ece1294724845307ce392a5f8c20b1ece03fc69e45d98bb203fc7b38c6301a635e22eccc9b01a6307a0c0c03b0416005c04680a7041a0dcc2ec815f030122f610587ba8303060465d45d98416176463987db202a0a721b9cbf106e62f2a0c0c20b1f6e0602106c19d041a22f48218f9117fe067c6ec4bff84de327245ec20d033a35b42a1881702be2f1a40bcf9102be09bc5ed454384161f1c2a1820b1f223df415d829d0fb63d143d18f5b1ba1150e631854318591f1e1058bf1179a150e1c78f5b08933e2c151420d833a1f142248d6d041a3e440af904e8893082c3dd8542841b1f140ce8d6d041a057c22447c584162fc43ddc38f06a21e267de82a28893374c224904f007e3df43bec2bb1f991dd65e5819f17a91b4666b819f1905150e655819f1af111265f88bcd085f0d6c7fd420d95362f2a046c08d002e00ec224842f0da232846a0827b041a3154018806d0ef61e948288ce50eea1df43c4808b0576150c6b581bf0f6603dc6ff8f6f02ba38023d9c2fb0631150e17d8ede841b1b44650827b05f63504074820d036a35ac7e581bf00fa017c3bd877f0f4a414467283ef0962150a3bac6d1194209ec6a0819d041a315401881a100da35ac3bd87a502b21eea106c27b1a8203a482d820c8da309ec6a08303006601b43be87891e2e1dd405b87b30da231523d9cd4104f600cc036877d1e2e1dd405b8da70ef61e948288ce50efe0bec03e805f01d23f8c1f78d6b096206fc2a1c5430ff11dd613d803300da1df43ba819d03463154074905b1f2202646d382bb040e3dfa217c449011a350401d80171c0637c4178827b06a2190c81b8ce506061ecc650842f18aa00c4036877d0f121b440d081591ad510be178827b06a2190c6d382d91e7210ba3d9c2f104f60d44019806d0ef63cac12c86771c091b46162808a8c87081c7e28f1904a51126046803b002e112428482fb17ce03bc6a0864318aa0c6436887b28f77414467247b3875e0eac45e88ad070a1b0446087050e8d1b460d181a1194205946b5464397ce350432181bf038e1e746b5464397ce1ef46d382fb01de190c1f788170da2056c65046d1896201f402f80ff0ee61e6c2a1882c8c871ef46d3820719ca0d5482887ad1e2a094c2a1c2f31c091126046803b0892142613e8e02889302345f3808d1be200ec1a881b9085f0f746b541b982be0dac35f896a816f03fc3b9408d8076005c05b808d085e06e461e827b00620bec175806d0ef63cac3ec83550892333a0dcc27b085e14242a1877b1f8a01b469d80331f2206e46484543837a0bec17587ce8a1303a417d8df705d601fc02f8f2b105a1f64258835507de333a26bc4d1207910be13d82eb05f63f2c3bd842f089307843e7442f85d63f2c3bd8f2b1ec6401468e86771a3d0fbe03281e10199023605b808d00760fbc6a6827b187a00c4036877b1e5631da1f7cd4d0f823534175820b04f60d443ec87cd1e2a3d943c1829d00da0aec0198f3919210d6639985f30ec1023605b803b002e023407480f301ee1f1c1ac8c631af2394c0d0827b200a11247b78cff1956057472a435985d6082c1c782a304f63c82046c0b7007609ec04642978f0a20442714181985a3efc641408d816e00ec175820b00fe017c00b8359085e07243e3829718c600c4036877b0efa3cac7ba87891e2e3d8c151817b0302056404687671956190c0908509080e0fbc33c8e58852f07243e382eb041601fc02f82971e7232ac07f803300da1dec3be8f2b1eea1d9c78b87d91ec60a8c321872507221f12217c03b016e0bac105842f1e420a8c1c78c63006201b43bd8f2b0a863d8a217c017007602dc1ac82eb09ae0a5c2178d79089232ac0268cbc8a87396c33b8e58889303fc019819f00da1dec3be8f2b1e2e415c3ec442f80ca0bac105807f00be3ce465580ff006601b43bd8f2b105a1d9c7b184b107ca10bc72584491cb6158c2628e5689af0bac105838f1e420a8a1acc2eb0416150c67f838f06b20a8c0ce87db0efe)) (q (ReplayFast.packedGroup 6 0x1e3639d815306dd16c62d8878c8f7b171c2df47bb8c8e1aea2d8c5b1114e01f403f839787760e5a3dbc47f0b791ea639d81530f47164c2b6479f8e76054c2c4856c8f3b107c334476f8c961924016476d8a2616f218bc4f50dd90c5618a83168ea3080406645b18b6222643a88883073222742f6876f0ec20ecc3b64789823a06aa3b6c07d010201ec24e878909aa210431a81e703511d461cc889d0bda1db42de87510b7d1db61cc889d0bda1c1c3ae4751873222742f6847f1142020403f86b70dfe1d8c3a8839d10fd195e2ca862e8b630e6444e807d0102195c2d885b31112171c281850b11261ccc2c185690c5e112c29b42a985521af21ccc3990eda21fa3cdc6470cd50e6603e807f07321dcc1948841075a218a3c8c32907311e361d4887e8f1301f403f83a9072e21fa3becee309391dd6040807f0da11dce03e807b0ecd1dbe39488a50e6a0dfc43a476d80fa01ec1d488410ecf07c40d4475180fa01fc1cc46d18c7e1ada32bc5070b65176639987648ba3017c3fe8f5d1e2a1fe400682548b97020425f882c8b53039c066450f8036090a284c38f07851396245848f07e612ba218c4e5038e10c2272c4e5199a073c6a844e5839a07240e88cd2846b03d411a443183960724682442f83a2073c67644079c32073467b43fd87d60b7621a900300d907fe26881d30ab60b742db81ff0c150fb60ec80f51ec10e4602e854b107a3b340a44373806e036c148806c86af193435d434fa0063f0a1a6c04501350c7e0ed810d03250b762db8ea485431b7433a86d284970d4c0a042318b4218da114c1cd06b60502106c5190bd216f20f6c1570aae05da0dcc10703a606bc0c941b78e821aaa0c0c193032e04542de411f857a082416e40b79eb21f62048c2eb04160e3c1ad8788811b19543e9403f8cae1c4201dc5f30c5d00ce1fe83fb0e21005e00b803b011a029c048803f17ce036406e80d11ad637fc62a8be920c23284019820704e202dc17d81d7107237e4701867900e6040e78c8254816f09c41038ca1006637c41a88fa504a5028e1ad8f5b1e3e094a01fc091011a029c067803b002e00fc6b580d301c231546ff80a301a6412c62a40a39ad63504650834f033e369c05b879b205a3cac3d4826f040e094c1958351072500fe0b2803b011a033c048803f18aa035c6ff850900c6005c05182fb03ae3792051c0911a8200fc62a8ca1034600e404680a70076005c3ce8df101fe0d6c7ad87a70f5a3c5c78a811f04a60ce410282071b4e012416b8242807f005c8258017007602442848d411942040c3de8da7007e0cfc0db820702be3df467282bb01464142081cdf106a206e2051c2310f921eb2048c08d014e00ec00b809101b203440518d37187a040c5f48c90820709ec019810305f6075c0c041039a9a00cc1a88fa50fb1028e046809101a20364053803b002e028c624810304f631a20c3c27b0fb1040e081827f18e9040e60f810318c6075c17d803303031f3c3bd8072820709ec45e40a3811a024406e80d9019e00ec00b80a3009a09ec08182fb17d2362c81881e107de20e46c9831f1b09040e051808d0122036401d820b014e040c3dd8d788207082c79c82bb053a1f6c7a28f710fb2056481787a281470234048803b002e040c13d82fb01ba036410580a3014e033c02f81811936362c07f80332062078441c8d931b0a19ec7b188350f9a0aec3b583e71b0601447c0418185f6029c0eb87cf0ef63f447f18c9d024300d40394103811a024406c803b041602940538017020635e464d838f01fe00cc15187b70fb606743bf8f911ace09c40394103812200ec13d808d0122037405380cf0076005c0818121030200cc45e81ed009e36d47e682bb036e061a0f6c0a7019e06dc7c880990efa36d20c3c1d5013e13bc101418184161eec6554121824200cc0c0900519fd0606105838f05420a8a090ccab085e320a081c20b0f76394a048c08d014a00ec00b809117a6040c61e80d31a6e061c1ab812106aa1e42081d04b020635340538c91030207b469b80e11aae040c6a687bd1a76324401f82fb014e033c7e682bb1efa17640ce83ef199e0d5411441818f7a34ec01f826f19e1040e0c08103187a034c0b28d36830302946488103187a034c69b8351030e04863ec87d11d96057c66780fd0281040e3e0824b02050246046803b002e0604048834d02421744048834d02422f1c06987e517a904860908165041904860b2815b02410d36048904b0ba2013417d80cf200a2f340f083ef02b22f540708bfd107230145fc831f8cf620d415d85ca83db09bc13e87bd1b7d024617d820b014a029c0f68091179641345e380ff01a61edc5ea838b03ae0f3c1ea834b0e9e0c7c7b885d10fb102460489043041a3774090420d9b22034c3b64121a09e034c818409182be0bec10580a3014e033c02f831905760a743ed8fb30f3e3d143c687d701fe083406b81a30072143c090876f0122345c20384591a1508368288c2c83db0bec10580a9014a029c06781ed179603fc106877517aa1edc070839117fa17448028bcd00ca07845698839180a30045fc867b1ec61f343ea8f290ffe1fcc0c286d90bb616a43a8843b07da1c0a18fc0a9014e033c3ed882f053a0aec18f86db208d083617d81d71fc62f6c13787cf200a1e6c5e68bf5016d07b617d80cf03da) (q (ReplayFast.packedGroup 6 0x9e47694ddd81ba3daa652c1cb1bb9320e2618ca4885f0bec641424b839a092a203c42f080d0a6e176829a9ea303847a85065897e3cf2796c4bb1e593c3e0e88f0e94530bbc5144471896611c20cac1df032941863488840917b03ac45e423583b208d22dbc1df0b6d3eee17f8fba9d530bf4754505b8916122428983f30a79415e0658488a0ab19ec3b450518dfa16ca0c6c18d2001342e1168d0aa09f161429b504d8b2615aa825c69504562102823c2f904d1048e2958122a057039c8155045841e099a16ec2dd04ad410e2b790418e1e0dc27d5c0491f5540fe1f3843698e331c40bb476985ba1da2188c20b062140ee2fe85b0a06f014c09d50318816318a64acc951a9d40be39187190e3e2ef2812c7390c8a1a1280acb5108162ca2601c03118053bde2ad8ef68b6f04542db48c98c3a138a1a6c0e50699231e46288c90816231a802c211048d400628985be9ff7077c2d1408f81ae12e40474ff98e220fdc7fbc651005911c61f4849308e13b6e10b8eda9fcf0bc41a88f4098070344601806c9faf194c23e86ba9fa71a2434283690e6e055a7e8c20f04d53f3607186e31d6d22167e688870af622127e6c57d0af222427e2c3270e05392633d8e48836306c404d4fbf8a0e14b25fec20717f93ef631385a70c1506562dc81949f770e6c1684fb986960c8a7dbc5230e213ece0e7854b02853e9e39d83749f4b1c2c29e4f9d8bc2208c3d74f9785323a727c9c3a903293e2e1058f109ec70bac7b1464384e2190a5fec26d1cad2f265fe849717913c8639a8f209f131fec7ae8ecb0ff2002c0a14f818c8a19aa7bfc70b0e0a15ba5f6cbed17c934d640187cc988f18f432f468d85e23f92344c68d0e0a1a2261dcc3b1a6a068c6234c3b834a067c61d4f798e2a1d527bbc47f0d753d0e3988f429edf0eec7774f6987d611c2650c1c719413d1e78c8f4685bb005400282dc9eb71414296460f818a030403480650c223d6c3074bfb80d20194288856e97a301a40328063180e2f442a48bfa9b9f0ef46e74f678b4a1d327adc5190add3d6612d8f1f02913d1e06180c100ce01941b5872f06e20ccc1ea4bed84da2fb27a1c06900ce1a32790c06700ca0f2419983749e331ca43a34ecf80ce019419683709d4b19143454bef84f62fba037c7810ff601bc2194e5b8d721a1272bc2e51e211da63b48254921b0ae41d382b29207240c2bd890c9c930bcc12a4e219f2e2032702c64d0d0937e61f984869bef03fc0d181849be31cd43af45b78b6e066a6f2cef504c537762d581889bb7074417a8fd69bb3071c08081489ba7073407e824a9a6f100438848358b7215c2188c2eb04b50c360e68148860f0204358820b060e3c4412a88350faa0c343f986d2860f0c1c14e87e11eca1fcc7d883110da50c1e18483071a6e1b4a6e8c2010c6937362f6875c9b8b019c0664dbf8e621d726dec7170e8536e639d87109b6b11947c484689b4f16643a44da38c7e197a6c9c1d717fd364638a87428a531bf429486629b1f11fc2564d858c8a19a26c1c647054a1af26bcc73b0ad135b62e685ac9ad71044211802c9ad308ac18282ca9acf165c44c4d5d80a202826adc2230cc1040e081806c9aa71c9432087029aa31cc43af4d4d8c7a1c0a3a2c4db0c3d167e2cf87448b1b16348244d458b3614e269ec5830f9d34ee25f86d71a6f20843cb4d1b8c7e1982657c17f195d343623686b29a171a7c3304ced8c7e0a6423686b6995f0a642368d4087fb12ec1fe4c37988630da64accaf0346319a621cced192a068c6214d058e82354a61bcc371a6133de2f9863299e317342d74c8b8a0e14ba61bcc8b034a30da676c19f03423062672c2fd042e0992670cf1b028133760798f9e99af0be4669c20f04c9333e3668c90997f0a641c9421d843a087c3884cbd80fe0b8c3cb48bd917a0ebc04d4cbb8c2202ec2804cb389760fac21d8ff708e932ae25f83eb0cf610ea652c67b087132860808bf0993b185c2f24c9b83ba0e840c94c918e3a1d5a641c0f303ae033263bc0f303b2033263ac2f7059a31ce10882b098d331a45f6827b1b9131a61478275051a2f92624c0651891318e31f866298ab12542498c1a869f0d3c2194c4980d215aa61ec0f501ce308208fc6b1023d30b63f987e0980b0bec1e74c039f4e022a600c6b10da92ffe17f80cc97f31af476a4bf581fa04046064bf180ba3d0a5f4c05700592f9e10482c11f412f863278bdb8e721c425eac4c30cea10d25e9c1db021a055a5e6c1c11e8e051a191c1dd07420bfc1e7431b864602f418d4bcb8b4218ca543ca871796255c34f8a8897971a8c34e894e950f2a4c4aa86a1150d2296282889d8aee14ba441c6c90ead210631e86608f930ef477447738e5e1d1a2d8c5190b7d168e083819287331b1c3ab407b8b62210403e808100f606a40f385a30732227431c84d509de127444145a38b6221042d187731139168e3e485a311492b3e20c853e9537144c29b48bd81d60272453c7050cd5228627c86ec9133144c29c489389e21bb2106c47f04192226205849e90ff174c7c383dd0c4121d62ca853890c7144c29e484982a61cec2b9483d865a1e3241dc73b06dd205e20f87e58a2214ea3ebc41f0a7d1f4e2e387548f9f144429c47cb865a0d223e4c38910911f1e23f85c28c6307f431847c58b2a14da3e0c4250cdd) (ReplayFast.packedGroup 6 0x23e627a848a91ef08bc68d48f3803e40aa043c0871126236a478c7090e1a1a1246dca550915234e85d8a55091d232e40e87fc918f174c3aa48c58e0e1d82461c38511d90e763b1875d0e0e0e742df48898c4a188426a875322161bc23c4c73906e115a61d4907289e71cec0a9856c810f224c043449d89ea18ba24dc737088a15a20c7c7390e8d024e04984f2810f063c5428087093642fc1c2875d0e5243ca24dc18f150a021c85f8a3706fe42745324087831e021c24d846b217e0ea41c2849d14b20ddc472449da13a246a24dc3a908d6234c52c88da810f0e9c0c78087217e11ac1c2849b14b21d7439491068937047424d849d011206b40f8837715be2b543bec7290b3d12761bb89ee89370ddc555408788d6278485f838b08d6021c24d8a59213a2a2224dd09d14ad021e51a80871479063e1d4818f0936240446a846b11f6294c47c90f7070a447447f449b950a0e9c0c7849b14122c340448a6308d61e245a3449b950a063c1d3846b21ee126c3be888908d6294c46188c5045e231c044849c918f43dc585911d161d231687b8b4b223a2d12461d0f7141a4474503477d93b61df4526449b870a126a444cb11141e2d340448789845e127624e90870595126e4ed8a4d14ce297c04490e70d9a298424f849d080a1354378868908c60be40778318831f0ea487b83a7031e1e2424d88f3119622245428916911308bc2058889124a198c37e863d0a5a247c2ba8ebe911319943498663123e1bf4482852c89372a141d383a9031e1e241c2849b21ee11ac4628889123a246c5298a55122a230c24448c5a1ee11ac47a88f714aa294c24488f111871004852449b88d62314463849a8f1343dc23588e31186237c4fd90bb0912131c3c48a5311b927ee46f846b11a6236c444c40b0da2127c1609030831f2a141d3818f13f60e1408e90f708d627f4509808911122ec424f849d080a13542c8845f16da15d4510c5050a5d284e58f8b2d155a0ccc3978a55091228061ff8d3693fb27f45108a2d081614cc29885750a0614148608a1293f711ac54289e0831f2a140c747899f021a2437890251e050c9e1118f80831f063c1d383268e0305e42df4327870a27ec08e832701121e240bc9114864f43dc2358a0114a62c7411783410e020c9c376852f098e15d4244874d08022ca455787390d092c765918ee1163928065988b250ee644624fdc46b13f629645138a2514a63b8450f49fba1ee11ac50089ff14a627ec88ed0a50dda1004880511b8af215f45b1418f831e2a1685d8a8494a7190436686b2831f063c1d3846b223a294c52cc40b09373b8c24d4a5394b2295c7708a529f9303dc18c4087810e1b420c7c3a708d6446c1c5911d031e021e205863f21ce0bbc24f90310cbe0224043820917ce1a847e4418f88d643dc52c8a530dda1a2437784c701ee12247f683ff031e16fa7edc0d71fb544762358a5113be1df6044877ca2371b4452889df01120b1c843849ca22f0c0c80450878606421a556c9fd222e2ab288cca011562445e1178327068144562df83ff150b122452ac4c70dd927864f08a8514aa444e20591118112127a887c9e114aa02240d450c9a19243cc53250c9870a4322886c37715b143c63498dbca13342641c290f0952343a447049539522254c6c8510b86060f8a529ca5114a61b34873510989aa18ba883c377155d28d61bf8a34a20b0e0c4c5494587122512881c4c70de1430e6b58668920b15d42bc90c3120944062638488a187146486150ff89f218ba87ec11d0a5d43ee1998be092a72a143508952a1f3174c31050f787f2133424450f595121b4454750f386ee2af2878c383137943be1bb88eca1db0ddc56850eb92ae0df452050e987062302873c63f0d6531ee63d8c610dc63202872c4a1098e14dc28a8513091d438e582892502fe2e3a870c7330e21437e2cd8536a1bb18ec33450db8e3e176c3ac50d9891e131c25750278a6e14e41f99026a1af06e431950d58b361d22869c38313a943461c48946a19f0e0c4ec50cd803e0922865c153209943261bf8a36a18f0dfc51c41f783ee033285fc3c9217d431618a86f2a1871cdc2b450c18e5a15a285fc7350ec94146137867c8d6f414435b50bd8e621a3a85dc40107e619a285cc6971b7942de39b8684a16b106c6c250b3883619c2858c6c91df928ee1bf8a3aa15f13bc3174fc58c7a3f12856c645214942ae31e86910cbd42a638e86c90ea9429e1e3836ea14b1cac34250a385e240d2850c6c70d9a2a2a84fc51d0e214276394875ca137176c5b25099929a0e2453f509783e2188284ac383070a274a849c389129d424627884ae83db07b45474c7198e205d2835d06b070a423e1bb8878a11b0eec1c94af387762bca845c3bb15f542261dd8f86a10f13543795085823a22921f7c3ef02e1420e38f8758a1030e145e04a3d86fe28f283fc4f10836118a83ec385115541ee1c48954a0f31b246484bcd80ba2f3283bc1f10c4941d60b8845b02d941ce1bf88cea0e311443444a3f86fe28fa837c1f1034d13ce279841d095d41b62be857714e141ae433906986fe214a521c37f1485419e0e9820283db0e244a9412383c607b2020c041024501be06e806ea06b09ec81a4f6b8a321ea265dc4cb1975327625b8c9c8723073c1c8450985da1422150c4c30541028e17880a29da7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a82dc0bb20b544de4e683831519430681790c0a26b054c72f883b22670c04132511da23a28c2898cb09076a2baa897c32d1b7144b61c4837f12e144ae290818b22562a2c2e1512b8b7a16fc244818b1d9127867fb89e11675440e881848aa2531ce4886871092ff25c41da897e9f8f0ef47e3512794e244961c189a8a1a30e14868512387762bc2890c371223f0444388511d97820a6458451198e76427a88ac32f066200b2886c3352219443e03380c321bd3a4674a8e670ea63a42886c33700590c1e1798306a2171d543ad871d07762c0247cc38511f1441e2e98b6092870e141c48942a19f0eec3ac48fb91f60e1486750fb8e76147419b8710a1eb054c1b550f38e1e0db26bfc3db07ba35c26b9cd7307b60f846bf4d739c320f746b9464385ca190a876c99b07062992875c3bd07762a8a634cc6905260a3c13e8bdea1030424085871083f71c5484041f783f607da47dc8fb1529439e1dd9078a1bf019406083d506d52dde38b8b7691e7250447990eaa1b32a4c187895692830e144a050d589a2119a23bc4ab09ca11dc76350c790221382860c71d16e942ee117822d1279429627c8466a13b1ce4343500f8b42403a84ad08f10cd420638f8721158d416e05f86128b3f1cbc2cf504f83fa409e27790169fef141c2858b38966715ec5994fdf8e6e1c447e2c64f1fed3e9e22285c721953c2e51b802c8b3b10142ce4ef9882614f2771c1191dc535ee3638d7a940715ec2be8a029de715d4771c4050a7d1f3e2c287ce92c70dfc4b14eb186fe257a521c38514853a6e54a837715d5397e39d8ef2985b1b1c34f8c2c9b4f146c5f04d7b8d3a30b26bcc385218d35166df86ef15a61bb269bd0ed14f11816302875c985b346c37382bd168d2f9e07186e105d23c2a5edc6930d4226da5c7c4fd0de12db680c88130bc12d7e2e685d316bd2d363638b468ef31b343bc4b478c7e1ad25a2c6410e4a1b14128867c88f3180423c85c096571814220856a964b133c30544e789ce3f7a58fc02b0a452c762058f5a962f00cc81e4b11880a19a2587c51b1d592c361c4895c961711ac77c4ab986121b9a4edc5d313b52ab618586e69557108c3364a8f8836129a545c4cf09112a1626a85c70c3d29f63228a7294f713b43764a6f8e6e29ba53bc6450cd929ce22290b694df11143454a698a0e16ba531c1531f4d298637c852c94bf19145ed4a598a0e33c24a0c37f0712250252ac71b0e2e2ae2529c1591d6129462658479094d293e031806502e929367458d9b0c363a4251fc06500c605ca51ac64114331b1435a49fb93f629ec2e48a7293f7174c2e68a6893bb1a8c34d8a8a92a702fc305490f921e397c30e8d7e921f186430b8d7a91e70ddc1c1896e91d7436425648df8196182a46dc6c71ef1234e288904e8da3166c29f459d8a0614da2ccc385221906ae109824283531c2c343418d845e1992043c3dd0eb10096043802511e6009446d80250352021c235818d14ee29f474d8e1f14dd06360c681a9010e00942cc81ab1b7e42fc057838516f62e3c5d88bb715ce142c3938fc4835706a404380250b320ea48408ed508d60e145c78925174617340f8862106ee15d457389fb0a2235e20c6c8d3004b021c0c685130b7e2774012418d810e1b441d38513121e16fc0bc818d035211ac0d588df14fa07c488741ab8a2616fc0bc81ab0b3a0ddc3b988ea921f1b4452680868b3b41bc08c859d11311b4636880870a2616fc0bc818d0352243c54788df14fa2a144a990bf147d254e4a98575146a41ba487c1a9010e063428985bf02f20e144928ba320de04643a6c59b113106ae58b890f035628622ccca55091e0ffc1f9859d0a6d06a604381a90b321d32526c5131b4d28f637f8340946f1ce44efc6510e2125262ed85cd16d106a60d48893091a0fcc1ff90df010d23e61c4894891e70e9c47c8635149e23ca46ec341149a198a368c569010d06a604381a90ad3144c86a439d8e2a1c5c59541a9950a06a211cc64b047219aa0d4c0870a2643541ce8087031a0e9c28985bf0ad206a436888cd045e237463146d1810e144c2df8025074e15a423586d114362c64044849f11bb101486f46d18a2616fc0bc8a3c873b021c0c683a70a2616fc2b48a250da227740c6891b0a2616fc0bc8b9b03e241bc08c8539146e15d431085d3073a2ed2368c91b02f2009459186d1173506a60bc846b13c623740d489dd89ea195a0d4c8e1151229fc87a81f1034e06a408c82c10a7a101463148dd91c205e40128a5714fe1b4604487668ad30e141d380870a261b4486a8087031a11ac4ee856911b92776529837f11c642fc4674569810e144c444848921f615a2444c0cb017e131c18c86f08da30e9c04385130b7e0e2c86a81790db611ac01289dd03e21d9c83789df0232439c36885390a7a416c1778575080a12c4878888918c61b5c6168be6804b293c244802b004a007c2cb9026949f131c32b49dd93ba293c0d5c089093e06ac526c405023214f24efca510112277a51ed06f0232351251bc58916dd28d608c889894271ce47fc4a098a26015c029853c93fb0ccc1d149fb97462dec74d8b8e93df141c4f0c50516c1276e771861e8cb7196c38141eda12a07b248fc40b0a5923e626388f891e7123c47984e4922f0cf42948702920b0e0c4d949018712252a47dc38912b1) (ReplayFast.packedGroup 6 0x2dfa61ccc390346067c6224c39987206946994c8f991e3072644cc891825323664681a1192d323e64c81a1191d322664481a119250d3e60d8c13183a130c10383e7069d46861f3820b09860d3a5d5c9cb234227144ea86911399272e5d589cb13861a5c4df49cb8d261a744e54bab8d361a843518baa835701240d551a1a3422ecc34c8baca3431a5434f8bb8a32b00d48ca519f85223f2a8cec0351f85466e0808142843b0874158519983ba0e840c05197843a3b72666c1c319994656141806ca32704440ab519186560e528c5c1df0325024660c8c0b181a304c0488c14a313012433482489fbb03847ee5153842e0bf4131501d81de407286fc4cd07f240f284ac5d1086a41f600780151e2141ae26284b90c3d41a626286d88cff1a4c33f50658bda16fa805c15302e93e662e486209ec312cc2704f4789f2195a790c5050af214ba73cc32d22a644d26efc69d1b9f1d0c37b86609b6f04dc2cd853a98fb1c2c2df85c308022a2a5e8c4cf090d293e38787090ad922463268686911f11142b5488580ae44ea43ec61f0dba1d523f0c1d303250a76071900a80131b8407186b105de12cc03e80091f62201c3f98f6520ca1b4c36a829f0b561c741c7875880131f843cc8009053921b612183a51db921ae1078262830f0d540c3485d81e2018c0f28f6090b30fe476a8bf90c9a40f242bc2fd0199214e25d83eb08651cbe07f81bf0309087e15a82b1043e1aea0cac10d03291cb60e78db6894703ac26384a30136007c24345a58c8e1af2018c8570e5a214c39780310e52019c03283770b4a21e242bc3850e5916961b8870f0b4900c6429872d00621ca442e8f9900ce01941c28377111e21e4790836b06e222041d9870f114a0194031811902da079c31085c70b92226c380918c90a73c64018472d8e5a214c018837f1e32219a396c72900ce01941b8870f0e5a215c2d2c59b0b491cb642c885d1e8e219c2bd806500c622947ad8119080a05b40f3885d0af601a403191830c491696032806302ea3b9475e42a981b601b20dac7811f8500c6018872900ce01941c281b506fe0dc442941b58186019c1bf88530666437a0d7c64d0551031625a8f3e80631ca4018806700ca4254835833306e100c62d2806500c605cc018886b1ece41f2018c0c50182184442e8021003221b409d872d0ba62f447b38f9900ca349c0338ddf00c605d413d8355035e06d46b08c7d01a200c47f9486f83e2188a436c0c1017201940318131040605d2396cf670e5a2252397c38511291ca67b387288e5b0e1442c47298e5a3af43948575149d1cb6394872d0e0e1cbc2ba8ee511091cbe42e87290e5a15f439d837f1dce21b2396c7290aea0194031872d1d7a05d2396c7290e0e22442ba8ee51f311ca68348f6710ce462439690690e523d9c389886f0e5e462c447486f8e5a1ca47b39069018a1504060861110de21f40338065115621747c383b306d521f645580c30182019c43c83d71b9d21be3948f6720d222ac433908f0e261ce4451867b0ea91cbe83487290e5a166c0628541018218447b38e7911551cb68348f6711211ca6834885d10fa2244394872f0e5a21bc1bb88589123219c44a873b211d21f6834885d0a8221f4433889123131cd4847487d90ba174c394872f10d60ddc43e5069870a464442e90690e761cd48c48858a323019c032838506fe214c39a836b10d60ecc777450d81fa14342a7518f82fe3e8a8c6c3290729462e282854ca313174c4354e7980d2019c0328ddf1a4e39e438987590eaa0d6c33d88790e72228a448c8ab0ba62252437c86f0ba621f2443c63d0d26197a438c13b02e5217642e8891110e21c439d8ecf231146162cd9184913f030c060806700ca0cb41d2836b06e21cd41ea48879ece0dfc44f485d9ece227c42e918b110e059c8c64887a31615d4032806302da046409b8a21110d4636032806302da0eb475e518b80ca018c0ba8173231204bc75e51899ece227c42ec38510b9461e39c8ecea30b107c54d518389aa118a7ccc541110a223c2bb889e9f1309241d582468a1307242844097812e12b27b9c2f51ee534ee0408d3a9e7f017479f483780ba3e221a7c67b1f323922037c06f1d9620dc0098003069d328603e8ca09dd701247755181888a164c233517f8b2a18ca67bc58f19ed45f61c4896aa2f704dc43a517986160f8a8bbc5ed0c6945d62c98172a1bb14bc296833d080a4374381468f8d7a3aa4347517382960dc28b8c15309e713cc387883aa2df1c1c3848116813b039404e506ba21e41aa8b6c649082e19a28b5d13b0b8535fe6bf8e1707c235f251dc599147545a639d856ea2cf1c34382836ea2cb0db40a783d4a1831c5486051638b8e18ca8b0c1e507a9457e7a5816ca20f1ce434549499292441c5c3515d8c9619aa817c3331cbd2dde8178b76a2b7174c30f5159826207f42cb8633037616dc29c5105a20a295a8abc90514f145561219153841e397a8a8c32d17c1453e14c8396a29b451437951038bd216c2245c48b227e440a84fc737213d452e1be89f2a2930a5435e49e7877a0eec4f3514787760e526dcd10d0a3236e289fc0cb227d451617b86bca2870bdc1584fa9818e3ea28a0ceff0f6544fe05f8318a27b0a64162450f804e143a89dc3f3005944e607e8142a25f1ac414e511987fe121a587d12f2232)) (q (ReplayFast.packedGroup 6 0x3e2a412cc270dbe1f9c33d84c308ba308c3a086ab104a1fd4795922c8fcf09e461340b784ea1b84071822305e619ec2619095245e1f9c406882f0626138c36b83bf0bae1d6438f8721016e0b22917c67b09863d747b8922d886a0054724522981c60bcc13b8c96a0bf037c0e282b4843b087460a8f630faa1fcc36986af0d62307c3f5c5b91da9087626881e500c60bfc5ff83a101da16dc60781c11816158c18f8bd306ce0ebc10e44a1814a19dc13c8f630faa1fcc3f586af0d62307c2508ed49da7114c60e485d8dbe19dc13c82e500be08140068015000a082c60a82ff05660ae415d83a1062630343f38f5d0efe2f540368c1d178a217461284c503963c4242ec06905fe13440f2885d17fe308407684b917ce06fc60747eba0be130c25c84c5183a308461280690fd6082c60a82ff07da489a3f5c67704f20b9412a87eb24510ad636f867704f20b94788807f00fa003460a8c0d1da609541d082ff05761f5415a87f30d5e1b4a788c2e51e222ff41058fbb98223eec60a51ff8cee040c8ff44a184f206f4059829d09aa128461e8c0f037e071491744a1899a01a436f867704f20b945ff8c151ec61f5479587f30ef61b4c35790f70942306c1b9922988a62f1214ec6df0cee02cc0de82e518420a8460e8069099a0fe49169231183248a45ff8c151ec61f5440887f3053a1b4c24886af091148c60e881c9245f30942dc8c0ca45b0fe426686df0ae2123c24886af09c2417c915c821101d48a661082a1183a0c0c37886df05ca48a460681bf038e072c6078c0b184a158c86f816104023afc6118899166e2752914c677016616e461281cf038a302c607810d0366326c60a8f630faa20443f984e30bae1b5a081c001001a040a7f2c081096601c23f5cf2b0ef6467a3f1cfcb17891dd67f28c0a8bab1d3c30842a1851e19d417486e101c612d403085d5086a1ff47ae881d1042203435386ab05421b5c27187750fc61fe22eac6e105d2038c33a84b500c2003c2ea84390ffa3d7440e8821101a1fe435586d709c61f8e1df85d71ddd175600786e105d2038c33a84b500c21f8c406882f0ff2138c36b85d50e3e0efc3ac47e387ce306c00a8007001e1b8417480e30fc60c4c15d8675096a01843bf8f71104e01b412a86a70d562f1460986590096408460882bd182a3b6c35782a10fe620ac3cc880909c607ac2ea857b0c411f8e33a82e90dc2038c25a87e70fc61fac7ae882b10222f5421c82a10dae0a7427183e507d6174c3578491183e2a2c612522787c2303a912c27d184d488e36b8c9d102620c2910c6dd0dbe308460b82fb1071487e33d83e7098610ea90ec39b075e3b7214bc4b901ba0a3437082971f95486e09885a2953f03343ae84cb0de527e64ce83bb12e527d61de83bb153d279e4f389f5076a27e22adc55b0ac23bd2898d0eb226119fe31e867e9973443441d4497a43632e424b8c20a43712642498c1e9c4303747108f60a4330f9c5ea52178a96268290ad0151759484e2bb90eca42315240a348c9896a2322907c0fd1e7d47be03f91eea41b17dc3ae520b8f4e3d9414d494f870a253a904c0570855481e026813aa40b124c7b086b12407202c40184729ec3124c7b05201870a25428ffc2f304fe01c2816c78100e53cde0a581729b4b2dd435089a29b43131479b4c0185de30025f2cbf1106e004c2194bd797ca36941498bd697cb0a1c1448be497db07e431b4bdf83f218ca5ecc11303251e2e5f68bdf1b421e2c5f68bdf1b422f625efcbed050a0a2c1398bde8f1709e45eb4787a28a1bba0c1c1010f161e1c7a2902d0f560ed40c151fd9cc20f746cb51fb83e23bc28f8c6450e6247c434251f983fa403a8fbc41f0ce1437628290dca3eb107c46951f38b2a1f5a8f8cd8508961bb28f7c2ed1e7d47b60f883e29b4309fc148828b1b4105f60bd817d1e4930fe0d18c3e991f0fac7af4c3b9876323a8f5c6ab10521f528f4cc110cba306a0fac1a103e93d7e03080d71ebd479e7ae8434a3cb1ffc64951e38e1a0db2702c7311c094786278841b095e19c47c886caa3bf04a40a6858902e53e962128fa50f81277e39889dea3bb00a428f918b8b86462c2de51db8bfa02ba8ecc6970dcd475e8eb8a64a24b0e1489251d78816295a8eac5b91d81474e07e814484af081c1388256a3a3400c0395139839a44e28e7c1f90bea18ca8e6c4ff23912d3e3488b5096932d243498b4e95130e0c54451cb89f64726100863887831c841e08756a38f411c37751c583ca182a8e1c2991d2d47061ff85b5091d46fe2e18ffb0b7946f602680a0a37708f47c051b9884a14da303c7330c0e1d828dbc4cf06ad37263988686942744345094bed9b922fb45ee4dc99b9209dc1388db29b9336941418dc8941724c41878a0aa36b016c06d82e32031245634e8914a367144439d81530add46c638c8742813b165c29f4045808a02728d7cbab1c851e7e288879ea35b18fc8d5c40b0cbd46a669e858300aa14da8d3c3c106560e4a755c50b1d55469632686bca347041c08585bea1e713d4253505586a2415261ac1a5033e30d282ac2f104b1360638390f29a8735d41ed8d809a6701fc03e8d429933083c1b1830104c5325e26190549927070c070879885030a04147828904fa3682140cc9304de0a046e44c939b6609d46d24c458c5e03d43194af395e6) (ReplayFast.packedGroup 6 0xbbc03f825f041e0c0432880270ce610b4261802308721dac60581e11fa51dae0258c0f027a070441b80e10a863082011c0270a8249e460580230a960794612413f8d7a4702011cc111816152c61282050046033426584cf1842307c09f8bc5103e232c613413f87d6018401a8f531bba1fdc09f876aa4f307840ab5277842e454c9369270a4eb133c6125273839a0bb2938cc0b0096303c93282f90696019c13286730e7201dc0b8907508ba115460d8c21183a0f9c25a84350ff63b2c0a080fb005a193c342526d8096303c91ec36318a9488e1438c1098d703cc6355211896a00d491f878510221dec3fa80dd18521b7433a8bd509c23d4c1f3849ea3d7058460751a186c6490280ec6dd184d232e02586dd20ea306c1f388ca9803012c913481f8512309a36ac04b24a513ce1f5843486f30d4c605404b984e13cc60e86d502d6308c355837918321d04025815f181615241a9896f0b222582025c34b09e63074613816b1846012c610845918360f9c35583791832057c60581cd24221ebc3ff8bd518511b562798c1d0d56309c144828f1822305c024820f19ae48f47c48c2108b23612279c4f302be1aac1bc8c2700c60a241478c11182e012466b8f030d060dbc21f910c89e7057c3558379183203b42798c2503b213447f6926c89e7302c8d086730d560de460c8c290ea6171c0e6816b1846151c27986d5103e407236ac6ab19ca305461484c506f230643a98c2710421b5426484cd1842307c36e8c008dab20843f886ab19ca305403f8c29098a0de460c875305ea073402e8c2701da010c7f68267182e0d2c36f8ddb0daa0a645f386aca34330a426286ab06f230643a982f50b8e302c0e68c2702d6308c2a384f32342132461086dd2445468626286ab06f230643a982f5184e03b47f68c170dbe1b5c4188813203b327435644f382d61aac1bc80c70192010c13282630d061d9427989aa9053115460e46ab98261aac61446ad88a63082355c6ad182e309c33b82f302d6057c6118c0b04fa1d041aa82590faa20a4355845924e23082355c67718361aac35486db0dba47a418d8c21059a114c60a91a118391ab6613867705e609e436f816b1846057c605874106aa47ac12c4379984e03b40b58c2302be302c18081d700c61ab43a080cd183a12c42a4804b18420fb422c8379184a41343fd81cf1d9648441a5886b04d247a453b8ebf16dd1ab603180ed03ae0c0406684c9184230a436e84d1184a12c480e8c17051e038c93587410c2e138c40688270d5a06dc3398cd3089e47a280ec06301da075c18080cd09921bb480e52718dba06da937c451184149b61ed8c16a4d711546114f598cee30a2768c3df181d00460e6805d06b600343fc8f6d1ee2004412d400d801600347ac426d8dc2038c170830105fe304c60a80b70fce30447b18ed104d949a617082f905f6304c60c820b06b6499e12d8f1f1bb10c1e25f8306a4cb07040e18c0b06c6306292cc44d1845467607b925885d703bc5e280f3181e03dc61080cf017a0bac609919d24ca09928cec0f3181e03bc5e281c100fe016c067919d0ef620b41778c28a4cb12cc25a84b7183e3074612855b21bd0bae0e082eb20693e5617182bd1f2a3e82931c675184d498603c80cf0fc5497e3398438a4bb158c6124fcf896e3f3a92dd19f184d48ae753922b09723082915c2e90c2a3a9c61086e109c648ac36952558b86184a009c013002a050c78f8254a01b1fec3fe8ecb1e2a050c008825485bb27d416e4f0d80c6403262ac3dd183106560ca85b907523c32238c0f7184203cc60780cf017e02ec60d8c551f821dec3c28801102211c426f85a70c2a186c3058c24a0070a4c21a90031f950bb603f82ed0ff10d9e92b815306ce437c60f91e3897e30a21b3c06524aa478c0bb8233184230a425f84c5183e30941b383ed04c2304a8f1d1e324b308cc61051e388a2495a1b3c24f02a6490c60e90df08961ce48388c1b0d0e0d9c8f15257a4863072929c3dd181d0d9e0a9834b06c60d7c1b38c1324a605dc92ac233184230a42618ed2a4a7019405480b50962057c5e2803704f63f0c3bd8f2b0fb2096460a86731b262c5c61e84b518392fa61fb8be8a4a307343bb524f8e9e17924fac679184d1f0e0b08c22846712e46144043841e30449268217184e086c227866d23d2492c7f68c1b0086114c22a8c15040a493c15d82330f863dd44fa81d703a6306414d8c0c93eb3084611802b181e18744da86370bea17e40f2903d138e0e9c60c825f13e9493e107821718224934613821b089e19b48f48f9f249730546088c1705be0af4925524d8436085c60a822301de305c16f82bd089e309c33691e924970a1449c5249981e491e1f08c16a48b0ba46145243898630a2920c3db18310de61bc8459183548fe06e806c8d4f1a9c21a523d809605ac611404b809610b42ba84d508bd48e63d78741102a1602025c04b096a30a433a9239087215240af8c0aa4730a8460b86dd0cea48e400987fb0ffa3b2c40e81b704fa0a240af8c131822302c781854924770d2c0a25239985219d45ea86dd0ffa20740db874104fa0a243528c131822196491bc20f1f1148d607186e309c509b615e826d0625232e33a91e917aa1a9e46586a6a4670a4c0395231899e4702917c14f06dd48b61f583e9183a113c60d4f8b80fe))) (q (q (ReplayFast.packedGroup 6 0x1b5661e80f724911a0e34086830e210f5e0138262816302c461440b5984203dc0788c17233e2f12058cf530daa0b840138f7305ea30640588f530daa0b840138023016a09ac70283d6816b3d4c1778c150d720bd460c80b10daa0b8401383650d0a0992058cc2905ea306417086d5004e098c170802305d2305c41c8c211f9e307c7a982ef182a1ae436a80b50162029c07d834b066e0d8c1b28711181614840a085710f5e407424890c69f9f3d4c36a82e1004e11ac7b9c35704c93d4e36a8c2905de30547c782f5073630627a8c1491d9a214a769c337021a0d8c7694edb8722302a769c3a71db60e8a709c7050d75076e25c84d5183e125c0ed86b107d2480a6d0c1c51f9d175e33b82f304fe09543ea88110fe6175a670c6b118292fd6179854b0cf6499a5e6c4b90986308441c8c1c92eb04f40b6482987ba03cc607481f839a017406e8829106e1dec3bf87a50282002c40f483781ba3f0a414c1cd00ba0374000800302823d1440fcc290d5712e417a87f8855309dc1544581983a498c60e83e7096a10d47ae880d203a3d4226fcc1b183a0f9c25a806101ba008c2678c2909be303c8c1806301de3c347f68ff505f6304c60a8c190cf6070c8f382ec89bf307425a80dd0046012c0798bc51fda304c33d82f3116111763708c28886748d461342f18c3a309c119923483b7037426a8c1f092e12cc26f41d581b23f0a0dec42d0d11001e3ea8f2b0ffe1dec21a800700e50546177912e820320dc21940ad80460b841748f0d182d028e78a83108047028c6108023096e49ea011c0a3184203740118c13037a11740a88c0f03aa2f1405681db183207840ee81e518162fd4612861b0202308c2a38bf102860bcc3d788151046160477e8c9c820307545e281011051076e0a89252815b028c61080dd020230740118c1300fa02b460681db03ba077c6058c19184a00442a3926a83ab028c61080dd05e105460518c2101ba008c60981bd0d5607540eb8bc51816428c60c40dd81ba03840a8445d8046304c7ac8c2685e3008c60981bd103e309a080c0a31842008c60984b50202302c0f081d51832303c17880e108ba2f144fa8769119709fc61348b184f61da222ec0a3184212d40808c0b03b6303403e81bd0046304c02f81d5181e03840f08c1905e21fe47ae81e3184a22c46118545190630a2080c0a3184212d40118c13037a040460780e108ba152c61281e503be30646068bf505e20d6c03e8f3e9163116c6139053183511760518c210202303c07084b508ba30640ee8c0d1942008c36acc1305e630a222ec0a31842040460784b501c2008c60982f113ea0042080c0a3184212d40118c130d56074c0ec81d7178a30346128c1901ba152c70940a38046304c613827d0202309c0518bc50046304c22e8c0b03c2306436a905488bb11740518bc5009604f40b8445d814611745e241018faa1ffc61380a3178a008c609845d08a611646118c1d183619e481f85450a92040461246d58cf23b4a080c1e31815028e6138023182609fc36a80d9181e07540e981d71816303460c835b0202028c765800520591b560118c130daa06f440fcc290f5709fc17991fe8dab008c609827f185202a405a8023182606f42628c2503c607943ba8c188c5b0ae4247838b0c59086606f80db02a3303c0258bc482430484608410183aa074c7a98c0a8087012c9244023a4f2207c6058c290086008c08040438086086460e404382a2012c607881f0192010c9234219984e05441a5804b181e30a460581bd098608649388c1701be0ba436a8bcc843330a440f820f12ea11744658c208203302c40f81bd178a040406c8ce1242e051c76587811f95040660781d71832076461281d3181a031c10c826504c619cc1a58c290f56131417a87ad0202208406d8f728433303c0eb8c1903a6303440f80c9018e030410c8217182a0e8c1c781f7035a22c2670cc29178a036440f81bd23a2008c6708001000600d479f8c1105d20bbc62a8c171b423052670c81f004603640de926d00da002c670526d80b6207c0de80d900463fcc79a8c0d05ea077460c52179846151c93d46d583ce04f40b88455183a152c61281e50daa30624bac04b02e1054640f80c9018e09a4131915310d608640218c1d02a2302c025907502e21b542c98c19184e29dc0f291e9242e30920a8cc1503c2076c0f1815102c6306460683a3184a308c1c7854512e9207e063881f24fa49fc9368c0aa4ff4a0c93f927ca50b1ebc3ff8438a507031c40fc263041e207a93fd27f04be04f4613927125030a3c60b527f818e334c40fc81f182149f66138293178949e60f081d524f149ee61281e524f5491e9389246a4f7076493ccc55181d49be40987faa3a3130c25c926f18393dce7b98c16a383152c21c43ef9bba303a125c77b0f4a092a011c34b0176031c131915304d2083c60a8c1100fe0bbc8e083ef00462f128e0c35318312f3641b8bcd00fe003c60a843b0ce633927a9c7ab1819395e2258c1a9bbb0f7c60b4101820201f40de83531e7d368678183c718e9128603480cd17fe0c0417d8c151826305c03f820b1eb2036c2508e568baf0bcc13f84b109a2132426686d7184a308460f80dd1fca175c271476b8cea474421c43ef83ae07946078da11849008e180804b0046307422a844307dd008e10b8c151852) (ReplayFast.packedGroup 6 0x1abc35885a7091e307a038c05f00e2304c14ec301248101c63f381bd00be0434606807d016201c461284c51ee608647c58c1505fe3f9c60c40b7843219ec5fe8c11016e209461041ef8f56309a038c071097247442618e051842308c60e86730896114c60d8bc5184e1b7c1b98783103a06da038c219037a07bc60c8071178a012c7684071837a0434606807d0162017c065802900e2307433d8fe680e3158c81e867300e107be10c82b5184d06f602f80cb017a043460680b10042029405981bf0392303c60c804b085e0c046148bc5182e304c13b81bd192e30720dec023030b1284613405f8042008c1eb8c13037a033406781ef18520ae460f805f181e03d46358c17030a0a7461341858042008c0de80cd00be303c61e8c2918d6305c25c81ef019e061460c83d718260434606807d09d63c4202fc475183a0ae460f8c290042008c0de80cd019e0f5c275805f098a12e45e68e05154230946108c170c9a1abc2b1922b1b92139c27e8cba80bf043460681bf09d60ae460f8c2903de008401181bd019a033c1eb8c1300be01f405880fb0052009c80c87971e6620841ec8f8b0db23054357862c89d730a41eb8f7318250f660868c0d037e0f5c6098c290e9e3dcc1eb8c1300be0434606807d0162008401181bd019a033c3cb882120323ccc23a8c1d0572307c61481ef030a306407d80291e820d2c1ec838b0312169c24786af0da648846134475985207bc0108023037a033406783d71826043460680b10cf6130c23a42b9985207bc0108023037a033406783d71826043460680b1097e0ae460e867b08eb11d460781bf212911d6067839b8096325c5e242b985721d3c61484bf03de008401181bd019a033c0c28c1907ae304c02f810d181a044408780b100520e6c81e86730e621c443268c27244234ec36b81bf105e303c7b88c6b04aa217460b439b85721d3c61484bf0042008c0de80cd019e0f5c609805f021a303403e810f0162150476b8c25039616ac80c88130bcd0ae661484bf0042008c0de80cd019e061460c83d71826017c0868c0d00fa043c05880fb0736307415c81551dae0f64612838b03963c9c65242b98736307461484bf08d607bc0108023037a0334067818518320f5c609810d181a044405880fb005240f433982b924aa30921cdcc2907ae304c33d81ef0042008c0de80cd019e0f5c609810d181a02c425d9095037e303c025876917890ae602f807d03963d0480c834b1e660f641c58ca483df06f41eb8c130a12309a0dec3d7182648941eb8c13037a0ae460a84b100be0434606807d016207bc60e84d1099a309460f8c29039616ac2e586b10f321dec403847483df0f5c60981bd05723054614820b0962043460680b11c9219ec3ea8f8b0ffe072c3c78c2507d6133c60f41bd87ae304c0868c0d022203746108c290992132c2638c1d184a171460f867b0b5607bc5e280d9181e05846118545037a05345ae41ef981a037461084c7183e132c61285ab099230a402581bb0d12012c6078c1301ba30842648c1d0cf624240f784eb17050ae625883d71826043460680b10572072c0df8c25181e13440258c29183a2f1433d88b0857312c405f818518320f5c609805f021a303403e80b10f2e1fe478a88211eba30a42f184cd183a19ec3c780151c921f9c60b82b90d5e3d3c36942b9804e0e6c15c478f896210d22f1c10d181a01f405884b107ae304c02f90191e6630a43fc8f5d01f6009c60f878f05720e2c65285e28f1f307c61484b100fa02c402f8799100e1fe43bf8f5d0d5e11d42d585e3984a134460e867b09e511d6258847507d60fa460e8c1b089e2f14613827f1f951426011827904fe305c7868bc4830b043460681c907ae304c05880fb0042009c0118c290a12033c06e80cd1842132426584c7183a309460f867b0ea616ac3c7854518460614418880520d23cb4357890d1829061606e8c21099630942638c1f0b5602a47998813030a178c0f791ea8f1f32ac9378f0e8a1330a40868c0d03920f5c609805f00fa02c43ee8e050f2e40643fc8f1510263d742848541193a307433d843b002a1e3a64ec541021a30340e480210046158c2ac8c2518461d4c7878c9d0b4e16ac6108c1f09ce15c2284c10d181a01f405881c907ae304c02f8e050f2e208478a8f53184a14247b9c677184d14263a983d7182602c401390690d5e243460a8311069614227a9c3d71826017c0868c0d00fa02c40e48e050ff23d743cb8f150052135c60e867b06a2096e82e825a9c0b043c08684c5098612fc6128c1d183e3b5c86f47dd98520f5c609805f021a008401186730fba1cdc39887390a12381425884c5097230946108ea70c2138163578673185230340e4807d01621e5c80c88211e661b643a98c25236e072407d80230c26169c1dd81888a13043460683d71826043c0588027121a30541a885088fbb19cc614810d181a07241d983d71826017c03e8111021e02c407d80290036009c388864d0c8a243460a83a304160e3c3ee829b05460aec3588c1f154240647c58f330312091c2d38c111d8e08ac61287650ea62bf2550c0290042008c25884b90912139c61047dd80fa02c407d87dd1eca3ccc7d88189098612fc2d38c1d1daa307a284c1c90766017c03e8295071e0c441d18aa10fa23dc43f787f90d9e14221ebc14b07ad)) (q (ReplayFast.packedGroup 6 0x308c313860b0b72307c040882d0ef602d461340918042008c06780dd019a132c610400d804e003460980910602043c1a58262853f02c407d8bf0821f003460980910602017c60581cf00e230742a580b7181a045408980b101f6009c39687af0ffe043c7b6807f0102003c60a8c1f08760e843398f8f04d61ae41b28710821f01c414f8c1c812300346098071183a306408780910432305c17c829f9852498c1784091983201c460e80fb00be302c087872d0f5e1ffc7a2800d1826073c2a580b7181a044c02e80b1004e3db4176800f182a10ec17e867304d630a41b7883b0e6a1d4c44b400d81220ad460b8071183a30a433d829f00be302c0e7854b016203ec178800d1ed90a7e0388c1d00be302c07d82f705f6305460c835b053e1cb215acc290432017c60581cf00e230742a580b10cf61f9c0c4c5d120fa10ea05bcc290572304c02f8c0b038e01f40388c1d016219ec26183790312305c10c80b7061a2f141ad82b5183106261bc80cb00e2307415c8c130cf6017c60581c701f6008c17b82fb182a30641059269071e0d6c5fa85410a9228a41868c2518461f3406e8f2918423ef40c4437980e2307415c8c130cf6017c605837906aa0bc21bcc05f18160ae46098355061b01c460e84c300be302c0e380b100fa01743cc87ff0f2e3c5415c8c130cf6096a178c071183a017c60580fb0042008c06780dd019a308426584c7184a0e4460f42b980e2307402f8c0b01f60084013802305720bc406780dd0432308460b82f91fda404413584c7185230941a58c1f184e19d41c842f1861a017c605837906020bc460c437985720dce0138264861b01c492b430781f602c479f42b982f201c402f82b885e3071c03e805d016203ec80c8ecb021e050215cd16f11e21a14385811683171324610409180be0d5460540718122017c605807103150ad617d82ff182e305410c82771f1501c6048834b004e1e548a98263182e3054180821918320ed4038422980be302c010802315a603dc60c8fed06b6304a0dac03701ba38842708c1f092220d20a1c05f181602c407d8143036a2fc20c5c3551825024602f8c0b00ba02c407d80910962134426684c9184a307c6108c29039e020406e87991eda20442a38c23089a306c61386dd1ec102460488ecb0f020ad45e282291826062c60b81bd8432496a0c5c023037a0be40c54229856a2f140488ecb0f021eb478a80b1055208a460b80a903790ad604887af1022012c2298455181e308461182f1182e08cc0de42298162232c114806c855309dc1548229800a094a048c05f1816008c1148c19056a029405981cf038206f46128c0f182e012c5e28091182609dc18382b9187a06160c28c28860f017c60580fb0a82051215cc1bd182e02c40148023207a19cc12c8c290faa1b8440887f309c61b5c30a85d481230c0404842b580be302c07d81408453017c60580fb039a05020dec05f181603ec0de82f905f60bdc6148c1318323054613867706223c543d68228853f3c7c18841bd80be302c05880fb0042008c0668f0d019e03cc5e28c0f0382050479f81b59d9600040da40918042008c066805f1816009c0e781c1038e30946078c0d03fe044c341826480e301fc02f8c0b016203ec01181cd00e2305c0488c1305f2043c79f818b979a30a2087c05f06f1024602f8c0b039a01fc02e80b106b6024425884d12032309461487ef1bb5024602f8c0b06b6082c0e6807f00ba02c407d802901221f6c3f687f905460ad41e1407180be302c0e6807f00ba02c407d802900e230340878c1f037a304c1ad829f01221fb43fc83c307be12cc25e874f181e3084612823503163aca14fc4b109a232f4612829f185106f60388c0d022a044c02f8c0b039a01740138683037a032c25884d104d632f46128c2906960a7e3f88dda837b01c46068113022a1a0c0878c1f00fe478c0de410f80e2303408a811300fe017c6058029099a043c6098683207a06f42a0835300be302c0e680b101f60c343d387ad1d963d943f8878107860f7c607804b178a0ad4151829f000a0c1403642b58d9e30a2087c4cd00e2303402f8c0b039a01fc02e80b101f600a4105835b01221f6c3f687f905463e841e186af060a1fac3ec8c250fa21774765830c81233d147b881490fbe0c42038c05f181607341d9829501f605e403881890b4e0ad40878c130572307c76a86af0fce024215cc0fb00be302c0e68071031202c403f85a7056a043c609835b0416017401482b9207a15047b68dd908de112215cc673060e30a215ac4d1099a30942d58c1e821f01fc058805f1816073402e829502f2043c65e8821185206f4339868117f2309c60f86df0d621b4a0dec05f1816073405880fb005240f42a083531ed9043e2588c29098a12fc6128c1f10b22fe43868ed680e3017c60581cd00fe017405887b51e661dfc80c8c2909723084225845318362f141b98c2680bf30a402f8071182e0bec17b82f91832305460981bd0f9a043c33983510621043e0de87cd00be01c460b82f918260bec60c82f7182a043c60e83511451043e02f8071182e0be4609810d181a0bec60c82f7182a0e3c08783a3019600a481e8ed70bb2309461387530cee2c0a0dec10d181a017c0388c1705f6306417b8c15071e0be4609820b037a032c05880fb00523d9479482a30312) (q (ReplayFast.packedGroup 6 0x4a04021802301de3fb49128c128087008c0218c131802305c0778fec8087012c6078043184a02cc60c8ddd008630940258c0f038a13140568063004603bc7fa8c151f16037435640b3898a309c0258c0f0046417c60b82fb1e19010e61380ad0096303c01180430166070c0df8c19181a488410e4043808602b4031802301de3fd47868c1505f630641a88f630fa21fbc3e68803001a008c08f8f55021e0f0a08fcf630f9a3d9410583bb1f420a8c15d86af0d9e1ac418d8f8b183e037487b84f11841043e606838b0336169c2dc8c1f097e48b479e40d985ca12d433c9235101a3d747b89062801f12d40e0854901b2003c5f24101981e008c0e281bf184a065460640d98382152408040b7896a40ca05acc170dc608642668c29183e0994107821718223054142811e816301ac61284b701ba335c6088035015213346148c1f184e0a2c36e806d1c421e1460d881109c6185c92c406b89a202a40588c2309a2019c02d8023182e02d481e8563181606f43bf80b700d6033205bc0dd06020bf460c8c151852073403f86aa816b03741f283f107f2306c60f84b319ca305461486e1240902c6268844d0aaa306c86f8037183e309c0548c1705221b8c71040a980463fb4053d04701e6303c053923d1815029e66b8c1105d6339460a406b982e01ac2ba80bd04d20f6c60c836302e5028e01a80cf03aa01b4607828301e6305a048c27704321dfc7e54071981607343ba405f8c8e19ba009c06501b2303c0358219182e037461080a9014e008c03788392022017c6148c1d184a1ff433a8f15103a004c0388c2305261d043b586a9005e001401a865904aa304491b8c1280e303648f540138a8a1f0a003c219182e0374610802300d601bc41c8c1d0152029c60580130a96309480880670526304c33c8355000e0962009cc0b0432305c06e8c21004601ac0378839183a02a405280a700e2309480884cb00ce304c28486790026403421a40719816086460b80dd1842008c035806f10723074054807100be47040338679182501c63fd87ff1d961e147d98003246501be5e28219182e02a417c82f71852304c60a867704fe3d8c0378007183901be5e28219182e0be4609827f185219dc17b8c151ec63cac3bd80dd184201cc01b8e5680bf008c06780dd1842086460b8c291072033460e84c717aa0fac60f401185f2004460e82650ce6008c1f3803718522f3421a87ff0f0a01cc1498c2680230be4131836318160d741328739069619cc033800d004600cc3418c29184e49c45e69221178a20e40168293184200bc06e88371fe61e0c3c28c0d103a20440db84e1184612442268c1b092e13342dd8486801b01c460e92431852003461280110122043c05b8c0d00e2307402f8c0b016203ec01080230146305c8148c21016a303c0e0806f178a3c342678c1f01022fc205ac1430022003461280210146305c08780b5182602c40388c1d0cf6012c63b80f3178a133c89f8321190609c460f86db0ffa304441082cd19c21b4a0a1c011001a30940388c1d016a304c33d8091021e017c60580b1031207041cd8c0e814701c460e80b5182619ec0068c2500220244087805f181602c401087e703120704607804b07da2f149148c208023043c05a8c1300e2307402f8c0b0162050c0518c290cf6004460c82fb05fe305c60a87e704da3d8c61087d50ffe32ac90f8c1f0c1a306a051c0cb021e02d4609800d184a01c460e805f181603ec05280dd0432308460b822905ee05246148c150f5a19ec05141439852050c05b8c0d001a30942dc8c1f0b4e043c05a8c1300e2307402f8c0b016219ec0088cb318321ac417f8c148287032c087800d184a017c60580fb014a037410c8c21182e08a417b8149185230543d388030285043e05a8c13001a30940388c1d00be302c01185410a92308c08780dd043202446108c170196189c11482f70c1630a460a867b062234d40a1410f80e2307402f8c0b016a304c058810f0382303c0258bc5185209ec64b410f80be302c05a8c1306aa1504614810f016a304c0388c1d00be302c02e80b10cf60a7c3fc8f5d1ee2096a14fc071183a02d4609867b001a309405b8c0d00520084011807f010201ec60a8c1f099e16e424780cd20b61ae485e410f816a304c0068c25016e30340388c1d0052008c065810f00fe020460a8c1f0b72123c61486130d7219ec85e807a821f017c1838c0a816b02d417c8c17060230640878ed0828702dc6068071183a169c2dc8f2d183d043e05a82fd182a01fc05882f9182e086402f8c0b00ba0c0460c81cd0f32201c61480cb001a309405b8c0d00e2307408785410a92308c31481431d82307c2d38f2c821f02d417c8c170432017c60583011832073417e8c1500fe0a7a05ac0b500e2307402f8c0b01f6009c1b9867308721fec765923b04c502d605a810f178a30a40388c1d00be009c1318c2724e20a8460b410f80e2307402f8c0b0a92308c2a080b5001a309404880b7181a02c407d8027021e3e340e08c0f0c52050c60f802704ca01c460e83eb001a309404886732006309a0a1c4cf23a9043e0068c25016e303401480230102000460f8fc3099e16e424387850c1612444088fea816b00346128091016e30340388c1d00be302c02e80b10042008c61083ed0996303c06681c101e22f140a185410a92) (ReplayFast.packedGroup 6 0x10e2009c0070a82001405e8043001a15742b281231dea30f413584b524bd001e006802302ae004c60b80072342304a003c007183a27d40098c1705ca010c5e28277000e3074006802302ae0d9c00280cf0ed1004e0038c1d001a008c0ab8367069600140678043178a004c60c8363182609ec7e5877b1e560b72009c8290009001e0038161181e31540068023000e010c5e2815706ce00142268161002603e42388c1f184e0a4c86f86731836033c7e0877b1e560d2c1b18c130fb2095c7dd401388a2001e0028043000e30f40bb40079852308c0098c1705d2001a009c043000a03cc0bb400780862f1426a800d0046055c1b38005019e02fc18186e101f2080414682971f96185c3bd8c25105618443a7873507b61b5c60c867306be2c5a002c043178a001c0568c1d0162308406e800509a2309461481c5039e303c60581611846185c14b4005815a30740218bc500e6304c06e80051816073460c802300d22ffc60a810f0ef63cac0c34005809602c46108071015a3074003807318260b940218bc504ee003401181570696043c3bd8f2b04a60964002867321be01d460f8c1b002630a2087c043178a001c0398103982609dc10c8fca8097012c60c8071015a30740218bc5000e01cc609827700460612025c0dd015a30740e681d100950376038800700e6304c1728043178a09dc10c805b01ba1fe4614810f0ce6040a087c07318263dcc03d40dd80862f1400380730122304a05ac1c1181d02c661480ad183a1324038800700e6304c1728043178a09dc10c8023012207bc613882f0dbe19dc25086d7077e3062038c0ad183a01a4003807318260b940218bc504ee086401184b1016201c460c8bff182a08cc6108c290896306c01b806d0ef6309c79586771ec502c60568c1d001a008c1b381570ac630942628c28815b001c0398c1305ca010c5e282770432325c61440a9a0420eac124407380e60a74003407380ce008c0548c211e92307c0568073183902b60548c2100ce008c8094073984e0fac003821900862f14614807317a902a603380070606008c61380cd015a02d40548c1c815b309c0568443183902b600380a9854230a2039c7ff0f0a467a037c2e30159001e60b8007184d004e26a84971c420fa491f86c50ef620042394007800e19cc0098c13015201bc60e8675185101be0218bc50162062a009cf59000f001c0218065004605b40b985a10406164c1d68030800f010c5e282931852010c5e28023000e304c0098ff5019a3054037837b1ec5001e0038c2900862f140118fed0886307447880dd1842131c2658c1f184a0fac5ea87ff0f0a01cc781812080e7010c5e283eb17aa1ffc3c28739021e01ca06ec043178a003406e814318223c0c107873917d2306c05b80370ffe1e1491f400780862f14011811f182602a417c8cd71822001c0a18c1d107202c461041499dea09920a1c043178a00d41fe8c1f098e4844610411f9852010c01180131fea033460a806f1ec63cac3bd80430fc5004e1798043178a008c06584b1000e1da460e883909a213346108c25183e1b747f285d7039607441058c0d183230541d08c75040e3042003c043178a004c003410f80862f140068003006e00d460d8c111e06083c5f4834b06c23b6a021c043185102ce1f591e6809749746054043984e018c00680430ce619dc33a8c13183a339460a84531842037425c86dd00963044024820f005a0f941f883f91836481460f404b984e010c33a8c1d0cee304c339804b017a4934132404b984e010c3398675183a114c61086dd0972037433b8c1319ca3054177804b181e008c22784551836308c30e84e303b6203c26687e91fda305c14280ad857a0c4a021cc27008602b461084590166304c0878c1104e60d3a087c0ad1842010c60e84c3184e116460d83e7086a1ff478a80b3182603c40318023104a305c0878c1504fa3d8a087cff505ee0b34276831c8167043c03d8043183a130c0568c2108b2306c1f384350ffe03c4030804b181e008c6728c1505de047c93287990432305c7f682f919ae13b413280b304720c7208fcce5182a309c8239045182e0b7c6088285057a24ea087c043183a130c0568c2108b2306c1f384351eba01840258c0f00c600340118689021e0124107802d0c9e1a147e9873918163c0c8a98f050382305c60a8c1904320bb2087c0430d1230742618c27015a308422c8c1b07ce10d47ae80f100c2012c60780630046304453b80b324ee454c42b8c1709da086436f828510964994080c2e90ff102ce61380ad184211648f48c11008630742618c1b07ce10d43fb8f6501e2008c60a924b04123fb417c84c709da307c18e82bb02a102b60568c230086307461382a1182e1b7406e804b181e116c60d80b70b023d74612880d09be02ca056c10f00f6010c60e8c270dba037426180610096303c464880d10223d7421a843907d615142a48c1f184a302c08084cf015a1e62087c043183a309c1508c1701de1b7406e84c30096303c01186891fda043c60d845b184623244068f5d086a10e41f5854524ea307a087c043183a1a2461380230542305c0778fed0dba03740258c0f016e16047ae8c25101a133c059cf61183d010e02184430086309c2648c210dba012c60784d1184a186c0598b9f08aa18da059c04309921bb2021cc270086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efa14fc6c70d922eda14eca431d350a5e5de8bc30d8a2f02148c33302261f82145c7370add0a1e32086cd0cf90a1630185c10b7a07744624283819a18042e085bd03021c1c38590bf0eca0c8c361427f81120b2a13dc6471e9909de287903684e718bc529863284e31a645a2426f86520d020a4c36f06e20c040a4426d82fe4642135c63d235509a61968b0e84b70e0c49e425982a63bec067910d22a9095e293870284ab17f47b542538bfa14643db424b8c761af2119c0130e161f1a114c6bd0dde2efa10ec00b0d0d062e2bb8b1c8313062c0c442198e1a0cdc19a90c28023191c009805f1b1e084402782d30021082e398920c840f0c043dc420583c20c041e741ff853228d20f7c66b1755076e2f88637099215aa0eac32d22a23c2a0e8c43d0e761444210844f221a477c72f8ef50059026e6c58d57034231ba026c04d01350716290851f1d5906f688a8710836f164c80f41b58e661d7a0cdd0eb15d506564a48ba8831709f45eb418997ae09ec1378bdc830f00ac7eb82b6830b11fc35f41518afa1d0a0a1c6550025048e013801b048d04863b7866c823f1004246410f829e0ccc85341038c8a2aaa080c32d02660d2206fc0df0232356c3e540df8df214ba06ec32d0f1a163c1d291cf07a9033e029804902e502de1968e5e816b0e9477f40b1945e286c26d89fe800b001462f8c4d057a315a056c4ef095d02ae36e86e11c85029e2e48b7e81472d742e98b8281232e145af8b9280e7077c592406f8e0e1c3c1b7406da41a4734066406b80ce01c2021c089059100de382879c806b1a844cf402f8af22c72011c3ad0e721cac51d401583ca1842009c47f0d81004604c80bd01d63b64159400d894e3ff4256400b8e1a1c141b6400781be0402002c0051bd60b046d9400585860afc6d440038e720dba000c0071816010c4ba8001000a03cc9228c168003000400282330daa3082000c0050172010c5e2800d002601cc609800100060d741b2828d050e305c608820f00e2004460d400380862f1478292228003001c6058003016a000c00a87830fd21dec3fa80071816071c606801300e6304c00080a3182e00140068c3d00160d741b28023183a00bc6088035182a085c90e8c9a806b0014067845d00dd00be0028c3d017a02e4006820f00e2306c05b867304c9008e0028c3d000e302c0e78c25038e30340218bc500d607fc341400b800a30f40f38003002a1e144088783103a1dec7ba80071816071c60681cf002601cc60980010146305c05e8023064630540058c111fa219cc61386e3246a06dc310400b84123e52001c01300e6304c00080a3182e001c6058005019e010c5e2805b1e6a00bc0018037006a3cfc60d8c11069602c2000c0071816001406780bd00862f14011807f00fa02ac000800b182a303403683a10ef61e943a5814080e7001c605922500e6304410380910ef63cac1aa8252812301cc6088043178a00d4912809080e7029c60b92250026001c605800500862f1405680730382303c61e80150ef61e14795881101ba30749148c2881bb00140038c0b0382303c61e81cf184a071c6069225017e02e40218bc5001a07fc06e8c1b08ba06d206ec05707e200b4102821304aa1584339807480e748940398004815b001c6058005019e010c5e2807f00fa02ac60a8c0d1f723c72053c007181600140678043178a03cc60781c12069028e0038c0b000a03cc60781c100e7033c0218bc500b63c22009c007181600140678043178a30640e680131826232c346401380e6305c0098c1900862f147818c11006a00140038c0b01ee30840e680cf00b6454c60a82ed0efe20da039c01300862f14039828304ee029c608820f182501ce00280cf00862f1402d8007181630640e680730ff23dc4416877b0146304c1ad82a88147004c0038c0b183207340218bc500b600140678073105a1dec0518c1b015a00bc01a8c110163083c00280bd0172010c5e2800d04d619cc016913b07e2307c60e8771184d02b60038c0b183207340218bc500b6001406780731e69028e0218bc5006e028a039c0131832001c605807f0002002c60a807318220844053824b0145029e00280bd00862f1413b82631825028e00280cf008601b45e240739832010c5e2800b000e302c0e68005019e0d4c039401380263062048c005019e01b2039c1411e364652009c013000a308461e80f707dd01c61078be88027010c5e2800718160d2c40f4007800e054c009404b8aa6119a009c013000e00140258c13014e1cdc039404b800a004c0798007008601c402587f5000a004c07b8c21000e150425a89f5087101ce02587f5000a004c0038541017a029c3398de50abe30748ce843880e305dc2ac8c1c8097001c0028043178a004c0258c13014e1cdc3bd80cf017200340518fc11822306c781820f06c22fa2025c77b00862f1413d8015a4c20012009c007002a30742b18c250ab2308c0218bc5182e004c6098091101a012c61084b70c2e10ca025cc17000a03d49134015982e004c60982e500862f1413b80070a82012c3bd87f51e5627d412a8015086d012e0218bc5182e040c009c007000a02f40a98013183a157c2b38de48027001c0a98c17000a033c05e8043178a004c3bd919510d63042009c7f5000e054c2a08013184a001405e804b0ce609a2025c4c10fea) (ReplayFast.packedGroup 6 0x35842b58a4f039e397c1518147060235643d783d5097a208c92740f18b1e034400b83a702f60ebc0cb8d4707b60f846a78d39046a00f2068c58f239d016e82488f2802f163c1c8828d002e163c0788bdf188a18540bd8541057615ac15181cb059e0b6c16b82d505c20344229805a81a3131472a405b82f210c41fe84d104120a6c1af8d27185e2f3c068805a85371e9c3d78f6510460a6c1fc8e6485ab163c2b584c918920332146c0170b1e03c4319861502f615041d384a30ad60a8c0e587930801072e71e8e2d05aa33d200bc58f01e22f7c6248633188a05e430a817b0a820e9c14684a30ad60f0c26482a31d0e34646c981cb06be38043d687af1e2a208c01e834b0f260f541808dd7002e416474483110d9a1792251c15308df1e4c1e843c3989205ec2a083ab149e15ac2648d9307fa128c69381cb0b5612f41fc881910263ca42378bcf02ca412464383c31bee397c61783010b51128e2a08c490ad613246c983fd038e0d7c3d78ecb10460fe4251846f08a6301a251c4bf1d250ff67048ce905ab072c263428d8b1e03c4319861502f615041d7828d09460b541ed83fc89a3370466f84c78b5612f47ce835e898b38046dd8d190412482c1af43fd9cca39546fa81cb0b5612f42f0881b10263d14237835f17e6057c681428d8b1e03c431981790c2a05ec2a082bb07b639940e5828d1a0615ac1af82a30f5e395441183f98b5612f42f0428d98ce05640af8c9517e60a3460143c39a4e16ac0d842a3857a15c202dc07d0b5612f45b68ca100b62f3a078c62b0be217d4151858f075e0eac824839102e205d4031804701e204ec0148109019a07ac1c9c73b1e2632e21c8c3ab2092054c47942a387560a8c0a9858711e50a8e2c781f304e618ac22c817483e7144429b417b82f6162c1d3817b075e440c18f85e9098a18bc2b5845302e505ee0bd873b0b2207ae1d588f282f716448ed83ab11f614642d785bf0b8e3e6c2c883a7075e476c1d582bb054607ac0f98575098e226408c83c3072643ac1fc8391148205ec55143918b8e3ba20bdc1f106ee41bc1f186230eb621dc43d838302f60e421fcd0ef11c10f0e8ed84c714fe0ddc56c83938866158c44c85190a6e01541f9910d1b7204a47e2814883e707ac28c85bf0b8e3e6c2c883a7075e0eac2e883bb0b1214dc1f9875909d61c8438e81f3212e2b641b98ba083e723b41b9892283d714642df83a707560ebc28c859123b6171c2d381eb0aea131c84c87c90bfe17ec0f985cb154613540a981b716020f0c36490c5160d07ce3e483bb0eb61d6438e81f3124623b40a981b683e707c431183e309aa0c0c37086f30ac107ae2e885d507761d6c3ac86f90df60e4c17781eb168629fc87e891083d701f4310909720d607ac0f9884311fe40642978f3307f90a8e28c85af0b7e171c1d391db07560e1426883850a3216bc2df85ff0b8e3e6c1d383af23b60eac7b7851910aa23440f88eef0c420ecc1de857d1466179c5228433025204d446983f9054600b477a8a628b5f0e9c1d791db075605e42d785c71ff6175c2ec85d5070a179e26888d1212e15d42be88991489178e2c488988bb3175c1d383af23b616bc7fd85c70756176454088e3212e15d42be889914cd17661c285d7875e0e9c2d78ffb0b8e05e42c891db0756175c4948ba9152a07c431085751132069c5ad45d7874e16bc2e381790b220eac2ea84df149517561dd87590df6451a2e8caf9212e23ba2e5caf910de23ba2ddc3b5232116be28c83a7075e0c7c3d145818b0235bc36f8d988b031b8c36e8d768acf1c3419b90c28acb0e148494561a1a62a4a2aeca891389155e024816c8aa70e144a245478bd212722a2c37706fe292a284c5190bfa40ec399831f0ad913ae2c487cf098a11ec270c72917f5137e1c1897c89a329247b78a80899b155c18f85b0898f1ca430744c5a20617a486b44c182f21ef225dc3bb231912de7fd87e10c6d12c6089819889431c6c38a8ac8892f07ec3938aea891f25245ca447b825204d401642878296284a0fac1bf03e909e638e8286836f1cdc0db40d984f20362007c0e1001d11d638f88c688e711ec8ee44718e2e19fa237c07f2369006e013801a86f70dec6a8445d89763da222ac59b05d1112627d8dd0840b0d8c102443b85f2099221bc049204110d63268dc8886716248d9440185f63d2a1fec19f0e5d0fbe033885687db161440b43e98e9e43021bcc73f06f10f9e399860487b314448d443d780c63baa1e1cf7922150e6e19b9120872312e45f3401b803644aa1bdcf431a890de638a8b7686e70cd451b41b19af234da073c0e7036101ce2dc807283eb034c0fa436785f231da1afc1c72335099e133826506960b8479f435b8e0e41021aac4ef151d0d4609b87ce869f04c41a0c59b0fad0c76281870b162214b2189cf6703d90c3687b876c860f0ecc2ec42fd8af646c217bc6ef0dda3c0c225868885e718043ae42f189961bb2175c59b153501d6234807508cd0ba609a84210a750b963b7866885bb097c11042d3881e14da166c5a102ed0b262cb8ee4858705fc2d742c187b61b9a15ec5a1215d09ce2cb8d3d0a2209cc29b42b990421b4a15bc58f0ad50ad61e58df0856726e41c48ba28553144c5048fb485471c3c1998335032645aa0d3c11d034d0a8631c845902dd0a7e14f8bb90d9a)) (q (ReplayFast.packedGroup 6 0xd841b4807088030d1422d844f08b2083c8a98f0304c63c140ad82e10a8a34b46918d131a0e100467c8ceb097203843708061038601fc75b45458a8a389c1ef8e4e8a8b13841ef84eb9c72003c71f44e19cc2003c733434582ca0d147818f051a850d1622d81651b36113c6c4815b19b6152422c8d97096a01241078063068a10ec8998d42868b0d2c339873908721fec765814501f60b9e5f48d6b068a09220b5c4e1041e03b602480a8818b15247a8404189d639ac02083dd1b3d01067d58339086e33740af80ed02ca391c696816b19920e941738353039a3a5407e8dd31d521e9c7078f1700fe010473684590836113c79d8e8f1cfe320406b80c489d710dc1078f05226613868128645089e19a2001ccd702b6000a268c63903b218ba264c5351d89131e27c845e898b15e485c44bf8192121a25ec20101f10a9e59b8ba516fa15dc5ab41c99c6e152c71141c78caa0a9c35e41bf837e071c0e081cd1a6106fe25e81bf0392335225ecccd19950e8e7c983a281ef1bb437780f71f3d08a64e88389045112368a98ce50e72443472d8f8f091a3b4c0c8839f8a42045a0eec1dd073e2f62258ca810bb629aa251c4930d65112e76c8a850f6d0096012876c886310c44608693117510c634a86a112451006694861d1a450ff67488c7f149a2874489808916350fe630b8a4c87e32564115822d13c90fbe28c856c81ff120c07f43d99d1a1b7c71a40ff8bd6170206ac03901aa0afc07f81a31fc10b8e03f82e30ff10a7e4b2896f0afa257a14bc29f052d0f4e27a86f5095603a41af403d807a08e46b543c3845619821c8c7090e1a1a1a1afc4ab1faa129a15ec5ed057906c62e39082834f11fc1ab417ba3721c2c3e0413b866e408a057c59b159d00661d783ab1521005e00b8591075e006487480ae802f005c00c817b0b2202bc1d583a7034e2be45c3859902762d0c08e817f231a0f7477841a7803205ec2c880af120a069c0bf835f015d069e05781f1034e00640bd8591015e0eac1d381b116762bc40bf90c9072246321c9c5cd0eb10e461d380190b221cec1d991230ebe2d6a0d8c1f102f616441d5839107261f3c08c8ef103610e4e1d5801702750e462c880af0032005c1d583a706ee04ec55140af8b2200641d5817b002e0ebc1d38a4b11c229fc0f880af07222a4c53f839307c6421c311439387660eec0da8a948723292c4708a7902fe29fc0f8862309b6295c70f8390815f0eac00c817b14f2005c53f85c70b9a02bc54a439194d229921b3c50702fe29a429786191de10d7e1d380190b22137a00cc38500310b7e26d86ea8277161427083668043164c0a9817105be009c28e8109036e44d200cc01707560ebc1af80190042018c0328ebd02da05d42c4813a86bf005c0bd83ab06be0e9c1c88a49148e0dfc5198367148a15f4645439187120e4c00b83ab0e7e0e441d5839302f60d7c778894a8727005c1d583af0e7e236441f83930afa2354469837f01e207442194393875e0eac839817b075e0eac46b835f0726322c46a4393907e0d9e21981d111a50d7e00b83af07560e141b3839306be0e2445643938e7e42642be90d086bf005c1d5873f06be0e460f8909886bf05ec1d5838506be0e241c8817f12950e461c4817b07560e144a581eb06ce005c0bd83ab075e0e1408c83a702a60e441c983890e7e4264868850719e225641e1820301da45d21e1c1d70c0d0e4e2c98d38872312c40cb81dd0f1907ae39f81ea86cf04643e7435f87560e9c4a141cb8836017a02dc5cd1ddd005e00b805b0f2616340bd83af0756072c1bb8a9514f2238414ec17f1f05072e1bf801680b7005c1d3858d0756151200bc3ab03960e9c1d7817b002e163402d8793053a0eec1af85c706ce0e144768ad102fe12ea1b3ceef14810d7e1dd85750f260f4431981e706be046469e836701e2047486443679472233c520817f01a2065c682435f83623bc407842d7876a09b2167c36b051b0f5417d86f284e713241e941cb8e76005c2ba80d1039607cc5fd8273086617c4225863905ae1d42104c4450865072e1d380170aea03441d783ab0396082201ec03d0cd1082616f83370411072e1d380170aea03441af85f30be208040e5820902a61cec387856f02e60e9c167828d01990d7e1d380d102a6005c2ba8a4f04110a8e39d82a286230064010806310e10b7e0a981712016011c09d42098f1a397c180879307a900f63b7823f0ce100ee11c90c2802f0e9c2c780d1002e00ec01e82cf04110b5e0a9858f07b207cc21983f1039d0b562b891190add0b3e0a9873b00ce01a4061856f07aa1c3c531420981a2163c00b862f0c7200ec2f88201007a08240e581530e7605cc3a8828d054715bc14dc06f06020d6a146c43d02a601dc0e7420982a61cec100858f07b207cc5fd843307e203340e7d10d0725072e1d3910f075e0eac0e5840107aa3cbc1808e5f066e481c81b82de8397054c1d783ab22ce43d487d83ef240e40dc1b382de81e3230c467405b94660e14551403d8b1e0eac02d4017874e05ec1d780d1032e0eac00b80f10b1e41240e78235039600f41ac8d4f053a43ac1dd83bd070a28ca0e7c58f19ee34e479183dd1a9d072e0a98235189215ac8b884c9085d03c600b83a702f60ebc06881970b1e18542a08d4701e20d2c0a98cd107b60f846a78d39046a) (ReplayFast.packedGroup 6 0x383473e8e891c82073402e807f09e6038c3bb400f889e039407e86670d0a1cc42d290ad083e106c208865908b21bc422d828b0ce6003c011801b069a045430a80d30c26170c0c88147030638cc70e811318c1060e3719235101a209c352857915762d641e08aee828f1b740a340d38de2034c0a3c741027b2ba41be89d481a703f4069411581fa1bc430882a701a71b8c36e8e33080e31ec7148081191d006e092801b22de184c31882a703661602011c7310de20a2c33980d30036184c31882a700461b8c36e86171c89008e0118b6881a703f4378834d01a61b8c36e8e331c3a31ec089ce2919f602041f581cd1ebd034e3a08b7c801f113c07280fd0cce1a1439885a5215a107c20d84110cb21164378845b051619cc0f3800f0c3a0a9c11886130036044c06940fd896a03f2089c0e109c6203440488270d4a15e444688fd111607a441640fd897212cc73940d3934e0df456240b3816636746c68d7d1ae2361c66c84b9010213cc071806124a102ce06984b9016634646818d11010213cc03091e4816712e4070805d038202cc7128e6f1bf632f435882b88167070402e80e101fa385c72a8df501660b8a07ec05d01fa04f470040fd83820174070807f05da36846498f5d102213cc2718e870c2a1842069c0e11cd234ac7068e7d1d12070c02e807f096a406a038c5810dc61b740078e40809b0104004812702290026004916e801f1b8c36e8cfb001e38a2020c00308b6113c22c820f0092018c0af8c99009a010403891531e06098c8228b41018e032c37892370cce107c07290b70d0a35fc398808b0c220a9c2e285810e820f746b9890f0329022e92a823080e33e240a58d6a80833afc3b990448073079c0df8e5d1a42357c01c8c79008201c201cc19f01a600e40c1808b07be0aec7cf8e3480e30f7c71a400988b2000c038804d190a113c65a845b1982152407e8049041e018c0048f031e0a2d046538cad05161bc466286df06a62b12004cf890cce002207ec20f208a44cc1a58cad198a073433a84c3250a051a038c20f00c6000c02480fd049235ac089866700e2013422d844f08b201e40b881d3022a0d2c3b980090876339413291330196360c1b786f101ca0ebc39a82030c2a0afc16c8e8d1c0e099c74042d9837a152491c91d2857f339c6928d1704cf1ac40f641bd815639da0b5caf316e62dfc5bc86cd1cc5045622d90451d7e23ca07ec3ab00e3083c0318003086e35ac08a841b008a3eac0248411222a199c026845b08b201e47cf807102e21dcc1d681d320ce1bd41d28711032e18bc2f680091d520d942dc87bb01fa0a3c08687411cba381c63c82bf200d04364ea830b127903f671a8e3b01571d0414b407180f23e7c1078063000610dc6b5811501f6106c0228fab00921044333804d08b6113c22c915304c63c1482283a5018e032c0de80e50e261cc41d681970b7a171c0388e1519e638d47118e2b039a0d4c0624071851e01c41ed8c65057e37ca038c9e70eb224fa003cd0f19ce33cc6808d2500c22f5403f81c309863d74003404d841e012403180aa80071164026800300e2348a055c10d1ad602a2038c45902be365c64c83dd1cc1010616c8f9e800701c407e804d08b61164024820f00c61bc4001816b19ca3e243b98667083e16946b590fb029634a468e8cf91a5a33ac35886e1177e2de42bc8b52800701c407e844f08b6000c0268459041e0124031915304c63c148228b41017a031c0658ebf1aa223cc1d283ad075610dc020809906be199c6b590b70156057c67c8ceb1a0e30c415f89e6815714e437881710c72043481c85c307fa0a9c74c80ab07f2065209ec08123ca13ca07ec20f009203f48a98263019602a4072c3f301c903f61f9820f009205ac672826501963e24072c41b0b4a1222038ccd702d63c0a026c00308b6113c22c813d01ca454c7818f05208a2d04145804d1cea32dc73f8e271bfa393c07e84b901c607341a991ee809b1bc4339805d04ce12d403882e70a9210e47ae8345194632a40268cb0868b474c89c8e6b1c361b8475f8b7d0702269a173ccc71ba6399a038c4b50f5e3d143ff80710a9210e2133ccc31d16398474785492272130c94240e58006116c22784590092083c031834b01ca330c7458e750a92474c7c487af0822106c3ff88531d0644ec24690250b4a415c13240e58696116c227820f0092018c0b5843b19ca099489980cb1f12104420d85a51ad6122407d80e51cfe389c6fe8e4f0972038c0fac1cd23dd03960728145028215240e68e6681cb12d402e87af1e8a1ffc038854910a6380c718804d1cb101c602e8e3f1c16399c026c0e324e500262088d6b022a44a2001c459041e01240b2840100060cdc0048361226647f2004c003020e03ec014834500e20704200834b08b6113c107804900c605047a287bf001239ec6aa861d1fba07d40ce8c6d1efa03940268eb508360922004c0fb0382038408383370092083c25a836119ca34cc133400380c6083c02482e708020124031820f110a0d1403881c100ba059422d844f08b21c2439c83650006339413280c705c235ac016902104920f9415d83a7025e168c8fe835d00120f7c27040099cfe37f473880091aa90d762758e2680e310041a283dd0092083c03180711a0e44cc1b2835d17d20d86085812714be0922038c063020a))) (q (q (ReplayFast.packedGroup 6 0x7f429f86390c66014425285b700c90136074809e806300c4026404180620102038c03100e10c86018847a807b00c401e41cf8062073a143c031050d00ee018803a862b00c42b34259806209620e8c03103a104860188120843300c410c41c580620712188c0311f890bb60188fde83ab00c40ea406d806201b2173c03117d10b960188cb885c700c454f42e1806244a216cc0310edd07de01881f6857f00c489d4269806209a215dc03122290ae6018910c854b00c4273429180623fe2145c0311ad50a16018842e850700c418a426780623ab2066c0310199098e0188ea6805b00c4016424b80623a8a124c1f11f3106162f687b6822700c423f8185022608a414282a5062a13dc141422988fe06147bb821f0e0a07d617f875e822700c406580bf0192044a0f4c7630eba1c1c38287350b7e0c8c35e41d382f240ea0c0c1810b81073620581510dee197a0e4c2110d790706384870d065e1d7c76e86bc837f0d7c04c801f1d8d06f6326868e83673a5c33081a1852a092a0cfc32b1aa5064617f821f02d6465a085c6bf02161af20c1c027163d05ae38380ab0eb905160508d5d009e017a097c18507421f1a009c47f002646642e041178e0a373208ac711011b00c4046411389060a0a085c65317a103f62f6863281f70a5416340c3882614da060c25f213902e671886b11bd501a63628aac80cf1c3c29e4065917a06ea031c5050cb614b2018c0b906fe00c41c488468063019c032835b00d2018c2d0889f0061018e032806706b601a41b580b9070a030c0608063147e05d408c81e701f63b3c1b880310666044c0fe885507aa486c41f90651de2216a07dc735221e0e9439c806500ce0d6c03480b9070a00c443081130f8a101420f888710bd02e67b3806700ca018c07e88a90172219c1bb887906d60d6c1d98069006216840898a3f02ea0b2408c80fb06e21cd439c811481f721140f380c301820ccc148888107aa4194778889a80d301a4032859322d102e67b380fd1152030c05c806700c6213c190837d061e21e407d91871156042c45140fd9ece03f40a2889481fb3d9c034806700ca164c07e811710ce044c1bb8729208621e208bc593147e045c0348065209a018c097823508cd05160a28f670a82060c07d816b10f1060e034806300621684852416b86fa213a0a3c5a121fd05167b3884f06fa0e0c43c8867074a443a07ec06300ca166c0ba8a3f02623af47b3813710ce03f4847411780ca018c2c9817482270194031811302e9045645190791155044e0fe831082171b245f78dca81fb0194033835b00d240bc42485f3221d03ee39a8ece81db128c37240e78c96083c33540e5879a181a071ca03142215e450240d78b1e2fb2069c949070a27ec2588a74818b364447d40b38cd23e22055c5b5099e4462052c37f125902066ba8c5f0342352a03fc305061e28ba007c7190941001e003837f06fa26a2003c96107122b1a001c0030092003c003820f0092018c822814b05ca3e22007c003041e012403f800f1b0a020204dc73900b901fe001820f00924114899807f22ce19a4040c3ab204101fe8b3918880e311ec29d4061832e045a02ec32d06dd013638880418a42147c016403980722b7c1c4896680730dfc1be89c480472ba41da8b068037006c1be838911d9006e457837f1181003e02482490c8a4622004c3ff22a1001e6c292368007000c22d844f08b2012410780630082003c21d904519ca099489986f106961dcc06380cb05c22eac07286670822106c20f8d6b21f6443407d800702ca0dbc39a800922de03f4073807100361b743718c7b1bda33ec70e80d703e9006e07e80fb0de22eac32c801b00ba008c01c81cd07b63cfc06b8c5c807303f47348e171c9a19d403f40239a56344467a867501a5006e07e81e701f61bc45d585a5054e006c30a81970b4e00e402680a509c620344058f5d10060204030802301360f6c677409b87d611745ea8495186502060a281cd0a9239447258def0d6208a2026c141009901c61078049074a0e9c121404d81fa018402680ab1a2901860558d1e809b01840408fcd07d6020467d8c2b0cea3d7a01cc0fd0f4e1ebc4018811246a138c06b8c5b18a631847968c58800f083c0318003001e41143b9845908761bc45d58d6b01f60124208910d0cce44cc13280cb21f6339420f841b01ca0b84063834b008201e422d844f01c606fc038804d00120e7c0038039054e08c4045c75f0c2500e66ca80391981001e2c083d90116026c1f580c5000d026e74286df1c55022e71186df1ced01360df89fd01f643ec5d585a50696049c092908104ee042c15f834d0e6a022c0a086110f4e3ca402683d9037a15247a8809b016501365d5816b009a0722038d0fb0ee61164378845b089e01c483a908102161cd404582a71afd038e08381708167355c72987b11bfd013614789d5070a3a82007c00f0092113c02640a98af215f44cf404d841e4094054400f841e003c07640239a1233f46718f2d19fd003e227804108b6083c0318b410516098c17080cb018e3c1478191530ce6000c02486590cce106c6b580e50d0a03ec398804d01fa003c01186dd016605948b780e700fe33d470b8de718ba07341a980d723dd01fe1ed8e4d00fe3952069cd191a2201fe1f5828f0d4d017603f80811c01008e07e8e691a56) (ReplayFast.packedGroup 6 0xf246f840778e6a1d7c03b86ec82df166c44c845b153503de1c28a6c803b226480091a3063e1f840ba4015802a00741d2816e803b0d1445083450dda00541a2801d00ee03dc1d6816f82de0fac34d894e82df1a4c350920081ef007400a81d909aa1d0407b816f0c3e171c0eb87a92196054c2c9845305363d2c805401d9be2007417283ad002a0e420ebc1d702de174c14341d797b6174c0eb439183b21cfc84c88f90ba61d0426a861e85cb164c0a9873b00de15bc229843d02e604b4172401d9be2005400e81d9068a005426a8741072203de5ed80f70c490e460b789db050d0dd6015801f048d00761a284fd003a080c0a3859302a605d422982a281ef1cfc0f88430803b053c0638015068a37c40ec836b04ca007401582e501ee0eac39f87412132276c47c421d8a8605b20ecc1d9043905be0b789b4850f268434d8b6a850b14442b9421fa002133c012421d938e1a6c5d741d98d261a844e741d78e7e1a4c6d2416f8d362e5a08fc21f0d7d009628991be802b1ce400a8025065a04dc2cd83ab0f96048c22e853f01820b9a03bc3cd0796051a02cc5350e2100d62898710804b00541a2820900b200940f2816f06f60762012c059002a0d14012814f03ae1bb42cd873902ea05c4229807702520c4434240258b3608746df873907aa051c378816f006a1a1422f84670c9a10647868025023d05be2cd821d028e1bc439c83f90d0e0a14786870b0ca2193c2348455050e0c840b7421d8e72098422e868683b3098412f81d90de2166c39c837483b3166c27c81470c12077c28985c31536226422a8129057d01661a286ed002a166c39c8059068a00540ec814f043a097c2cd843f08a60c840b941d9843a166c39c81d90de20dd601a805988ba1a1201ac25f04c210fc221868106420a0c7f88f0d006a09142108058843b1ce434383910e160dd422a814b062107660a38261043900d612582e0802b0d141c58035002a07640f2842707960782213c1d903ca109c21b83f8884f228430841d9865a1ce421b836c802b0d1400a8261006a07640f281e1828e1bb20ecc34514f60d1437680350716354400a826103c207640f1873922ce130c3424015802a124a0f0c6110c2603342d08201092900561a283f9006a0e2c27c84fd002a35442594035868a1bb401a834509f213f4213843703c1134e26987ca884f0cb439c805d06da053c130814683c30eb4196873906e20cdc0f0820320e21a1c344831108a604cc0bb414789da13f40664035868a43441c588f91b7e00d42138345028e1cfc84c8dbf11f60d2c0a044d3800605b20a0c5d30eb218840e1814108e9047e22184d3023e1a120a0cf210a0a3d6c286854d0a9e0504766921889cf10fc2918682806b051c01a44b387161cfc84c90d111f612cc47c4035806a138435084e396662cf2270c98d0af62642261c4531fb100d688d85790afa00d200ac01503ca12d61e580cc89271bb41a2447b878a0f1c06644278e2a1c645b886a1135504ae09c812a8827109c29c853708260c82213c51504960c84213853e88bb1944385864f064214e221bc3ab01ed100638586810ae50fe62218688843b1ce410e43458e7e2eac1a2838b888a1cec0a985931efe1a121a2c9cb0e7e0fe434e86a1134e10dc1c28a87075a22fc1c5899908ba0e9409b84a3136225ec1a285db13ad0e2e34e86a10986141434e86a1075a15e4196838b123e262425189d707761004130847b1362176c7b7447b89de168481384d10c5e08042f580cc8803275c2bc873906e210044d890830b8e11ea0ccc1070331100628587390926176c3868400886f272c21b83f90d421a744dd84b5134d0d162cd8899068a26c225ac3f90d421a7439f8385150e12d44eb8f870776130e1d2897a896b15ec0f886210b8e36fa21bc3f90d421a7421b88be896714142e9857b0802002c1d98f8688031c54883842d0a990fe639f8bab07f21004246c153036e111438590cb220e17d42f88261019a098c03c9180825704ac0164401891a1002258c2c3094b171c3ae448d939612341fc84a380ca128610583658b420da41318364892b18e431985ef04c5123635189a1086e123435189c70e7e0e1454389af0bb6420c1d283bb12f1124e2ed836d0766420a246c3f90b421a8c4e3873f08ba264c2bc8385150e1234130825f09260d8c1d28f3107aa3d2c0f281750b7e01dc020449384c2026c0a78263074a16844bc83bb1cba1b74734448d865a1a8c4e3873906da0dc41d990830b8e0e9423dc31f035216fa22ec5a10a26359c54d837308b7103c1904337866e45ca21dc3110d0d0fe61fc8437875a10da1fcc3f9074a10da21cc04103a910de39f8385150d0fe63a084010d46272c1fc89b512f21ce40f89077212e1b8c2e383e307660eec3b089c6885f05fc52c44078ba621f2200c38913850ff621a8ea923490fe648c86a311710fae1c28a8285db146c17643e5824e0d220f9c58303e50f7e2f483ee87b313d431c43c1890a1aea1d0c1371acd0e0614a86c28217042c3af42c99b7e0b246a8437788da142c0bf85b286d317e45ef4191880a04643f2410b8322042a1b2d1c901990d76202866486a71cc41888710869b04dc3e543458a160b0a164c1e511be0f3a098c0bd1d7103a65e4849309322f1a04fc5f90ec101961e58d5080a3456416481310b2e)) (q (ReplayFast.packedGroup 6 0x3cc0b6831f187619e4275cc89186a30fc697445782ea13ac22b42e58266049c172823b09d9115e22b86ee89e70dfc4ad44579f52080c376875f0e0a19a422b845918e105d6399859309e613f403c8b8f01e605d2279c1b509d71ecc377417588ce1d742b1817489c7446c27141dd8e2e077221fc015087d028e05185cd21351386386832f06620a2c33444d3802a2b5c3498ad489870054105843f8e7e10fa249c9b90afa265a207c40f089300541d28940828f0e240a3443f8072005434986a1028d10561bf8ad6881f082c00a912d002a0dfc1c481471f8e333c4b543918a3216c42de831f21ee15aa1a2c421081e0aea105c20b05ef0eb4072420b802a082c7c082f71b090c5609b874c8487065c61b420b802a1cfc00d86ef01ca0e944508fa9002a082c6028d5084170c0c121801506fe082a121c0150e7e00e43508fc706fe1a8400a91ed12c901167ff8044841725c43508ae083df0cac38141dd8e321c6c5614155844619c20a3c37f12d1044628b826681f317b40ee8760806f3e0411d8d8500ae191439b80370e22147417340ef9f8e1d5a072c015128100de47884470575005601b8071002901b615a8735013e165c036406b828e1bd2032c4150cd1012e1e6922e806f012c01b806b002a019411d832d0e6a039433382e7223e0d12072c241092501960258155002a00dc035832d0e6a1cfc07787110c96019489981ee80cb37c401b404b82aa00dc035801523760c6c0258065013e082c0668f81048242d413183ad00f2080407c404b802a00dc39a806b065a012c07282430e22090411d84ed02220d12121c2410cce124a077c70b0cd50396035801509e6012e00a806b065a00dc52f804b1f02071407283b3048208ec8dd81550a06138439a8d8509da101420884c9022214b407781e709a6150a077c3e30712282c185899881cb0054035832d006e297c7c0824104761cd413484ec80d7055407280ef098600dc03583cd07960e440258735002a191410580cd048608e418a852109d9090e39a82430bda1122077c15501ca005421f823902aa012c27086450cd2101418a8a5f0a0603ba21fc155087e0392261c15501ca0e4400a80571b09090e2878efb0486148c109406b80d60554072426982220dba035c3910a6a015c00a864508220b840358269007501ae01b83910a6a015c00a841105721cd4287806a8723055429d80e5870a03921b2d20d06c909a6088806e82ab01dc01b40ef8a5a4342035c06b06d9012e1c280150986012c07280ef072213ac13440ef802a152c21180ef02aa0ade16c866a81df130c00a83eb0cd503964ee856e8097130c01b8735002a03941f382b50432051c06686f501de012c00a8037056a130c07281470dea0f9c06680ef0e6a0ada261c0370e6a0054322844521f63a9412f828b14ee000c2c98464886f1c340a4404b88460d140aa82d921c2157c02542b78cd211a4231870b0ab2130a06cc153056d034e335812705b100de00a80d301b210dc2b391f3083e16543e28671006e1c3c28a8db50006056c1b8444f8496143221bd1f5002903662b38437002a13cc73c8379048208ec11e851b01a616841d6832d0c2a13b42498127029641d41d2834502e60c6c0fc916f08b2113c00181970c5e0dac2e385b907661eec06c86a30d361d645dd40d98b1615347468e411bc6036473e416782ce18ba2b3c437002a1914335824104761ce406986690b4213b422d81271e6d10de1c484368a9b159c7f786c70a9916061cc8fef0ead10de28d84370b01162e2268697132a16162bc89a2889b26642bc89a6886f14ec06985a1002a361420880570572191439c8437089a00ea2c1c15b06b516061c2856f92a21a5c4aa4545805615122b6c6490c9604aa2b3c56713a108fe11f8493892619a2213c2a5084e118a0f7c32d03de0d24453864b06e2041414586708acf1a5c4e4454d8d2e273a2a5c6710029152601484ec8a8b00a400f84ec89c32cdc35180a9815213822a1c33704cd14ee7c080148a6b361400a45218b42113228dc8a101a51436190887487f307e40b6414185621af2069c01501a60fe40a044f799ca1af21fcc3ad09e6090411d84930cd20a2c0a58127074a0fe2279c66b0202124a276c28b05b219a2275c15507d5130e10c814885cb19c48ae828a828300540a08071883e166c038414181a6050417284c309d615ec27644c38afa15e45b2869b133d0b96069801504320b920a0c01501a60864172834b02810fe683a83f90262130a0a0c3790e7e23ec8689099028223e2276cb3f0d362642275cb350d3626321e3c14f078e0daa261d07509673d2c1b5449387d6052c16c40d3802a19142498d8508223e0439c80d304ce049c1d2814b20ea3d2c02e44938e721176130868688b7113c0018ea481a7005410c87390c8a10fc01d80d31f0211360a58371000642040b9443f802a3e0421bcd8508461914060824281a700541c58d850846191439c8219089a3a9412f828b0062052c39f836f076623ec39f871501a61d62218d07f009e109e86f84a887f30994001813102d901c68b686690e16192c03843eb8e1a1c141a2439184ce1924134434586e20dbc073913285cb44d40738e5e817f02fc0648202813f1cd41e6809e80a30ea402840459aba011423442878776436a0ecc52d166903e605080f883af) (q (ReplayFast.packedGroup 6 0x2e6c5c485c916dd123e5918bb30e8a2e6a23ecb7516a215dc5d0421f891e087c8309214843f199423e8b4f0b29009610f8a010049000661c8c8d0001175e3318c630c7a2eda2e7c7050d79172e4918691123516765df8b2f16fa249c5c88377160d159e3628d0c89fb27fc5158a0d09fa2892058c6e5155a02c2274c0230acd0c8e19185be897f3b7417f83cf005612fa240c4810d75134e3dc875c87ef0fdc7db41d9802a1d0c6de871903b10f861f08d9a830f02340c3802c82cf059c31a43c1811a0f04016445f88be042c37987050b39129e27a84e9092a1af4382875f238a1d7224acc731dba031c305876288bf042c7578e12884b03340fc849484c7098c22f4415811a00b4172ca010d750b4e6e787430e321c5c5b54227802a1d0a06fc0151b7a1d0c37b871916d6037c59a4185884a129a07cc0f901fa37341a4811b8e0e06e4832407b80ce029c12981850e861be438b871b14aa14b403d88e9082a27c44398ae315b62b346458409081a41dc84b81f1155a377c08d84d909ba173c8bc82f5044e3c92053c0a7030b06141bf8add0d2e2b6a0c2c69d0d260dfc571412b8b76172c74e411783ba1cfc095874316420b941bf84d305ee0b4a085c10b0eb9004e2f68117030a004c46245d586561c843ac8d4d0b8e140c38091908ba3193453945cb852a05e411945c5924a41bc5d145af80ce2ec45d68adf176a16bc36687250ead16de04680348b672d545068af11f2e2af22d7cadf077a2ed2294cc470a5116ae2d091ca8b5307c48bc45a7811a1aea2ced1430d7910a631d8660857710a415d459995f60a64512453380663b2458b45299b462eda285cb550a162bc2201c64f08061a1223ec5330a5214b20c3c18708f910ae327842a8b2b2d245ab40f581ea01d22c5c05f057e1aea2b7cbbd1742174c5ba456d8cca21042058b268ad712148c5456795d2249c5c8826d160d158e06682630886119a23ec47d0d81157e757857108bd15665978bb3177209ac5ab448f965e123c5d9855588162d5a200c40105d9123e5ab8fbf172106564a48195091e17245c0454da2da099a186c55506190bb684f82ed0059151e6fc86ba88071c1c201453b8caa091a290d0050a37023435e40a783ba1d0a048c0a70121142e14c8a0c81232d9c5d385db0121029e5af80a70121140607a850089fb1a4413543df8e76163c0a983de8733127427a90f309a23d5a1c8c53709f23d1c26384d11ded0b8639a8dcc83d7106427e41bf97c20c44170406786fe45f40df806703d600dc4b68793225a1c5436382c10731095e1d5835480cf019c1bf80370e7e14843a183890a36257a0dfc8a103d5019e03381eb128204dc8f940678a1607ac29d894100ce0dfc01b863f1b46346c2028223075a0e443c983ab037e151c2a5832504ae1c54896425784ae1d0a2a5c349026602b481590268a8f27ac55f8d7b15750e464a08037074a0eb46d181eb0a76163c033837f0722005c3c98547081627a45538a9711ca2ac40bf914e8a8f2a9454c89eb19da2ad229dc52100ce00dc39f874307123ac428dc579000d126e38c846083d70dfc29d81eb0afa0e244b241eb83d6126c1bf803707121d0c38b90b512d1126e1bf873f0a360e2414f894106fe142c01b8d1b0712088c29d83ad0e7e1d0c6de86f90a4214bc2c9811906921c3c00d89690936171c84b89648a77146c29ac37f0712257a28dc941099207aa1f6c57b0e8507ae1bf83ed03d61cfc286c389053d07ae1bf894103d60e244ae837f006e1d0c1c483a50df60eb4279892d115e0a6465f808907b60b1a1f6c50d06fe250409b83ab075a0e9429a857511320fb44738aa913da2b2c54e846d02fe0a6435b43ed826e15ec1f6851a8a6b00dc4a0874306a2148638c851b8e7e001a286c37f006e019c1c4850b12ca25740e6895e8a171cfc01c4067806e250439f8039026e346c6d18223080a019c1a44111826e0442264c137015d11de32f86fd0a6111862bc8742837f163c1ec84f50a8e127410081bf08ed0e462f483a507211126322844886470c8c3b143558b4242d420d835509de02b486f8f7d08c1130684b84c120dd082e1058a5b0af62972212d0df08c105f631f865f0b3a1c0a088c425099205f4088853c8577105c15d44fd89de1f1425392310cad13263e0856d1f4910063828400892f1c6424b413f899e04fa07cc70901f1030632880c081af17d406b44c387ea1322032c64900c905f628a8ef880fb01f40be446f842221b222bc32d226910ae20187070d15087e01284890192168c10f40f98e1e03e4832442187ee0d6602a842a828f11bc1ac412b86fe051a050c515025500de00a80a10d2e1a8c1bf8969006e01c421044498e6200c2072c50b0bb60b0a01bc0e5084200dc05086a30e821122210c0150e7e028434e8038814302842104449802a3ac400a873f000e3d6c2028d84820709040814421802a25b2172c2e50d2e2452207c94d0afa251a17bc4db20ed051e17b8147156d0bde2be857b15650b96490869312310b4e00a8add0d262b8a105c57d0af229aa029c42100a614fa0bac24b0b3614e42cd82d30641051e2bc8ac0814302841d580e48143228417b80a081e70eb44a040a18892005410584c3081e471c53d91e10e7e006c4a0814709c205d41728349048208ec05084ed005240f422b8079171e) (ReplayFast.packedGroup 6 0xbdc303914b0c220aec247864506120c6c16b90b50d0e1a148a990f701710bde14490b506fa117a16bc6071572452a163c3fd00cd0af638581c50cdd0aee31f869f078509c632282bb0069094618d893d13a625f4460810d13660a640bf8d3e846b26d417e89a083df0ff401441e986fa2b94557869523590706033860e8373230416b89b2822f019c08b89e10382029c2ec864103722ba4557856715a106e60f781b91601070603389d3139a25bc0cf897c837309c45834029875600a20abcabd15ca2abc34a826a82570d146db411b8c3226f208bc117158e1c8c57241178e4a1c9c5ba404d932e045c4c04029809a00a409540fd80361834182837d045609fc557407582fe26ca014c1c100510136270802980ea013407e802880f71a6403d40fd823203f4003811b06fa2af44528ad882371894510899a81fb001c74c838914423ac2053c0670c2101d609b8028809b00a402685a101fa046c6e6404d80520d1c014804d09f2168403a900e809b00a409b804d014d01d60b28074814f2eac18d80a709d21834185826d1b6608ac30740a7800e029c2bc8534809b0d54014813702ae01342d080f981fa03e40dc81c520c9013603383770c1a0944308804d11421672026c3050bb21a6402641c9931604340b5c93d04fe23020abc029068e1e6a08bc97319da263a03dc3090d8a1b9a026c04d0dce0a643628b00809b0b1c51a846e80530d24014816b009a01ec08b812b80ce181c247837d13e6412c5724117824607240f484a70c0601240ab816d026208d476f86f280f7088c08b807b0256172a10ec97d03bb0df4551407b9d3201ea08bcbab208a088c7f4811703160bdc5ab856d1765062e4cd898b137a27140c589a8809b0774057904504460c5425f80670916006c306804d06ed077618a82230b962eac0ee81819d321d0a0b5c16b23c20d24014816b0c2e411411182bd0692185c120823b06d218740c086f5171e0874833839e88bf27cc557830504fd0da62a4848883033ea40c0861b043a1bb215ec0670c0e122c306804d003505ae0148349044605ac08882bd06d2117c24a862d00472c1c574832b0045117e22f80070a420df42bb8ad888bf006c003837d15b2092456843698446181424a860e857b09ec033416b80520d248228fe902d60c5415e83690bfe0bde18782f700360c6c2fd800706fa15dc55e42f786360c3c00d837d0bf60bdc557436987120af631282bd13aa26f44c582f711810af603387bb08d60af42028dd4857b07744b687430d2e261c41989b682d70d247f4831b00524114111834108be019c302859d0c1a0c2c00d800706fa14842fd8aaf09b615dc83b4029869200a4450816b057a05ac09185a109de409c2d583690c5e3f8c1af81570bee033c25384e482d70dd40b585ed1ace482429d85a106d218bc88081808a770dd42d08db506470124253416b844605ac03385ca82d70dd40b5920906ea16846da855f009214ec35d402991420d243158355064618c42f681c50b7a16fc5e985a102e218bc3f08029220118c603382230b3a18b6306830f06fa184489e8aa286470c8c1c482230b4a0a543068e9709d118ae1a482230c56019c302462b869218ac191c5ed038a0c8a315c35508bf0d243dd82410476152422f462793a6368c4e24625815226f44d485771335187618f85c30b82180c8c9461b846a1bb21cfc24104760e7c27646178c8e16943c3861689132224244461986fa2b62303c0670c0e24f230bcc7322ba0ac22fdca1b15b22e842fd8b18897f042c38286bd0d7612fc3b184cf17a2182c01580c7056101360338305009a44f430843779366274c46089a912fa0ddc4c5461186fa2b9a307c9b3118225bc16b897c84a3242c48388ef124623b44928ff70e4607ba026cb0115462bdc5768b0504a211b40448dc7009a3142306d14b1279181e4e9896f1f2e25f20b5c8750e1605ac35d460593a624f44be810d227917fe1be8ae88bf709440448c4e8a432af41be899a894f048c290449588fe1eea191c3230b4907be32081ee88df022459441c988de048c1ba81c909e212063798f9118ea12bc02b851a88df08ec32385a5094e120424a445f8b4a2f4423787628393042c22f87050391129e22f84a70d7a453463945f99686102c58c45f586921c4411184288be72d445aa864116a22d5c50c8b548bd70b9c2324023960e28bc0118cbf177d012e39a804a8b531cd41b242a787ee19ba095c5f30bd604ac2d48bb916fa2ba415388410e460cac03145a9a0c2248c5728a2b17420ed42d4412b95be04ac24745f396022bec8308b068bd72bc455e812b0b650d9e2f5836711fe241c452891086cf17bc2f8836702fe16ec56c45f196c222945c345ef96722cec8c78b428bd72bc457a88a515f1172e27485d90bde41842f585ca8bdf17642f78841123501d603a862e8bdf176442085eb95f62b7c16b8b888bd316cc4f7853083eb07d42694075a1aa01d2212c5a10b561092064d1bf09122a2c06485a30b7d179e8448b7a8bcb422c5da44d389a61d7a2f0cb6f169622945cd45d99602248c5c682d715c915562aa8b2e84db2bec48d8adf171209b457d83b515bd175e591891b144a165402145998b32175c90a9061177e2cbc8188b568b332ec45d98bad146a16562cc8bb0891f2b7c5d88afb1f2e289210fc21f091e))))) (q (q (q (ReplayFast.packedGroup 6 0x189c3328234808300fc01187cb0202049c058804104be10e2020c02307561f2c09381010e6a0cb41b680b3065a0c440ea8221008102ce1268213040d02c6011832d007e04043e58137024e1cd4058825f062207d41fb80090066100a058c023007e04043e581270e6a10ea045c2a5095d02067be8f39201500fe0458023007e02dc39a832d02a6052422b80810536012c5958dc503ca156c3ae408b804600fc1a88e79016e1cd419681530292115c3e580e701020a6c02584211656371403c875d0ab61192040c593007f008c01f829f007e008c196804b0e6a1f2c2d180b301f2022c239847901022c5c0f28dc48117008c01f80b305c20eac18d808b0f9604dc196804b0b462eac6728735237a00140b18c7d0e22140c06f80e30161058e01187cb007e049c080814399ca146a07cc023007e02cc1d5832d00961f2c2d181370232022c67287350aea05a40ae805d02920f2c899850301be11e40a182a5162e118c2028bab03b214a42ca81b881bf0eac18d8119175646f400280df1b7a14bc50340df89fa1562059c7cb026e1cd405980db840a1d7a059c32d00ba05240c19132811700fc011832d00961cd40598f0119a6090402e80cb02961d9413382d90116147c38840b38046023e3e5810101a5020612e81f4807f008c39a832d066e0dc401f813302ba056c0408bab011e02cc11b85330bd502ce0118735065a0dc40ac815b02ba04cc09b831b06ea3ed46348ec505c21894059408f9756008c39a832d06e2056c0ae813706da0f2c1a5818907560c6c1b286251b8638fc6f08c0901b6190a040c0230e6a0cb41b8803f02b2056c0ae8133026e0cdc1d5831b010203e40478223047631a43128415036a00dc059c3e11c7d023e01f813300461cd419b82b68103008c39a832d06e200fc0ad815d026604dc19b80810476035429984648103008c39a832d007e04cc09b833705b20a9a01fc023065a012c39a833703260db41e583710f960eac1118081016600fc17080df011e058c23c8b17019a079603c828482c72eac1118599027e0b4a047cbab063615d40b18c69036a373c04740df80461cd4196836d00960cdc0c987cb07560204059803f05c20c6c1e58c73046607940248c690c4a037a0f2c0b300461f2c1d584a681bf037c0c540ff81fe109201fc02307561f2c059837517560204196873506da0f2c639822300960cdc2918fb5007e0124027805703ca11942ba85a1084e0b4c10f40b380460cb43e58735066e08ec12080b303a70b64018413f87121892059c023065a1cd419b87cb010203543e5824104760b6405940d58cce0fda040c02307561f2c39a832d010200d4154866710c5020601187cb010202ee02b86d081030d045d58023065a1f2c1d5831b0e6a0db41e58c730446012c19b819306723e247da8215057616a43ae813f0176182c04c820309960d7c2cd853f01aa1014040852903a502063328235120613ac13a80808577008c3e5873507560cb41b683cb18e60cdc28d429f9e0237c2058ca2f145a28ac36280b0850b0a9423340258b6e0092136c69f124d035671f8cc71c16358c06a8c7e844b02ec18c82e2817702ec4a941d383a62ec2109cdbf0b6a0d5a103c735232e37c2011c3a5004507fe5918b8908da2ec20ddcedf037507d609381330059079686f86be83bb1a7c2aa41d396de2e245cd85c916462dbc7558b88838302fc76041b98a6217ca0dac31b18d2181201fc213007d067e57c8af10aee2bd20abcb9b174617e46d1414793a61a7c5df413d97221a7c4d9411b93362d2c34f8b56811f270c4df8979011e24e207ec93108c224ca047c717006e1d0c0ff849280530df40ab4023875a00a439980230bfa1d72011c0231126008c08d91f1011e019c136860f075603f208dc029011e019c39983510a420704053811b121623bc49188ed0a0e067a08dc1dd06fa2b4428384b0811f008c014873309a606d404782fb0d95042e4c289ad137232bc49b408f8e660eac085407d917222dc45a81cd1165008e01182070279008e1428491040e0a7c014802303ea051c10e835103ca06e4187801b06fa046c43b8adf157a07c434f82bb07c6368c68d86eb0dce0edc1dc840d0812089426c84dd011e01f43b341b992de06e40e985ba850b0a7c1038029004607d43c9821d050a0794163837d155e2b7c55e869f23590b1e460898b137a06e426d85090aea41da142c0290046081c14f81f50e660b1c2fe8509061a133414242c7843a0b1c28881e504da1a7c6d184051b6d0b1e0dc81370bc50a7e0118a7d0051081e011802900ce07d63268a6f22a6469203dc37d15c9008e1d581f500ce008c01481f50f26019c1038067229618441be807b15c907d60fa813d028e07d41038029053e094c8a583090236006c1be83510a4207c45518ad10a0e0b0c1f185c7060d0a7e0fa8147040e0c3c1be8ae515b22abc34c82de840f26f44b7897d118204341da91ec83eb25b41c4814703ea0dfc4b4829f217107d61a88028828f051c014c3ab005106e60dc896e83df0df456841e58c22274a05cc97d160e1a7c57d402980521cc405c8dbf1aa207d40f28207234a47c41e782fb03de0b2430388930de21a1c34490f708a61c2c3c58123231507be6a88dbf03ca0f3c17d9008817300a439882c703de181c2ff86070036452c30882bb091e) (ReplayFast.packedGroup 6 0x36e39f9098811b062400a801d070a008404682fd11f102368d88a6a80430e241c2801d0312164c010840f0a2204ac29b40218312005401490d1041203fa00ec189003a0084026834d0e7e23ea026c73506ca02f40174021803a062400a873f0712008401180d9133a018c0144021802a1cfc47d90d1005202cc0108201005f027c39a875d1be217dc25a401d831200741a68189003a1f2c08c83ab0e2a00546c8802f01b20e2407e810b1af62284226402f803a06241d287cb065a1d3c0808127005e19340df8091005a0ffc1ab402f8312007406c87cb024e040400a8d910aea0e9438a874f071200bc4c68973116a0134072898e805f09ac01789a2809b024c27c808d229a013206cc83d01ba0c0405b4035881614c200ec0d9003a1c543a78189002a1cfc6c8857503da18fc6d18d1b02fa03b4202833b15360e4483d401d81b2062400e83a706660e141c4892b115a022406d87390c9a082408780350e2223e44a5851721b60ecc1ed80fb0745036e0c4801d074e0e241c2892b002a36442ba80d90e9e25446238405153614dc04e83910a2a0c848de831b055e001206cc189003a0ccc00a8d9101661e341d98eef0042171c10080db01b100761c483850326062400a8d910aea250c4568f6f0b8e1e7c47c80e512962a6c44c801d200211640834197825607ca0b7c51306e605ba0c9c189002a36442ba83850712250c05990d11ede054c13585c7111e25420c5c0891ad106264a0800f874a1cfc1d5800e830718f4828884082d336441f88dce8053102c01441638b42158a06ec16301b9029e32880a682cf150424b40c38a2a030a0b1c77d0045055e3a7858082731114273410982120d82095c1d10865045e32283ea821b154c8824107820e12da085c9a51e42265a076c6c701d903fe288873b02a610cc22a8149087a0ae207cc4fb00f212f200fcf8123ee007a07bc73f01cf23e417e909881b7110423d402994c21d0a00fc01f008200a407180de803f007c335915d01b5038e38c871701ed037e059874281b71c3489a40d58e7e23ec0f680d5076616043ab8387214103560a9883b21ea45c4199824f0b8e09e446d8eef07762bfa062c73f018903261c480a8816743442bc88f881631c2c21b40a7866a0b72051c2ed005a1c3c223857280b30de43ab80591ddd01061d583ad0081024e4ce899513f2220c4cc409184be0b743c48d81029e3cba047c4f502cd0106047804080c71cfc011899d0af226aa020c3a50081016605186c90121010639f800f0396019a007c00f003e0e24011912d003600e41a880670082174421f40418a6a019c279837f12ba24b4205865f222218ec37f846b07024232014c79b006d007e3cd8066801f007c0078029004644c40fd83250e1e1d642e3800721b608741ca81790b7e07bc0204029801e008c4ec837d15d5003e02c80290046003c00f83250072001c89685350af2018c6c84059803e1c3c0954029803e0cc419780670516017a00fc3e50046007c1a48119237a016404983d122623e0401481fb0eb2171c01c80071f0e029c05885210a0a14c445085f881630c6c03f8dab1c2215542fc865d0b42442437540a7823210141ac83f307ea0d5c8c585e8805324a45988a3100520224625409380b2024c1a44041918226cc14e896e80532ed4518822b13b1009632686ef0f0e3f24376401f8692008c39e8041004a007c0499131007200a44e6897d13b217544b740938232024c003401f80461cf402083490f3645740e9801f00aa0af4064404d896e03fa012c1390049010602c804106920464011873d014e04cc02640a780ce0d9a03ec99d0456283a020c0410692008c39e80590266013403385af00fa16ca026c08d0099024e1c48f211d61016609b834880830d24011873d00b20104450811680b304e416c80590cdd01f61bb81e9014d013638882e50a45012e0fc8bdf03c60a82011c3ad0045010632382a680470e94011403f871200dc03e803f0afa042c4bb403f926201344c94023804601dc011803f07160eac02080230e6a037c00180e3204204cc02580db02e5012e0718023065a1cd401f80df1d524694020902100ae013c0258123032602c4059826105c2088c2ba80930a06022c06a80150316046c2eb81dd0a590356011832d0e6a012c02080b101c600fc06f90210246064c75491a504c202cc17080930e1615d402b804f0266000c11186850eba37c422885c70b6a0814254816d03ce0354310815681c7010406f8023007e097c058832d0482112206fc03f086a037c0118735008202c4196804b066e064c1b683cb0352024a06fc023065a00fc02080b1038a297a06ac6210e861bdc38c866116c501fe03f810c81271c447da85bf18fa180404980cc816704dc154827110c502c61d58041068e0104058800300461cd46f8875d040a05cc0b68629038102c6020803f00461cd419680b1026e04cc0598ec509860024019842a81670cb452f8fb48163008c196803f0e6a0cdc058804101660dd429189df086a0c6c111835307ae0b9c0278c6911d6072401b80d50bea08d206ac03f00460cb439a836d07961282059c64501aa19a2058c023065a010401f84350e6a0db41e58c73066e0c6c02581970446153425080b3220e110c2cd80cd0a7e01e42028c690162005412840b38e161944173853c8163)) (q (ReplayFast.packedGroup 6 0x26cc217897c83a303ec8768383023a23020e7c77300a2196412281cb1526255c4f18309039b08ac18d8db283971dcc02881c98cb2091485d831b00fe36ca0e3c739234a3aa444841c58b9a0b0a04ac0950cc90606196818100b907062bb887e836b102c0b241838d3e1c74364818283271c7438f89a28323285c4668a3113ee039450a418999222f0488e8b4682fb142c5ad8b57169a2d520b4c5070b9a1c741c98a69071a35320b2c665067e11da0a8c3a7149504be5ba847d10fe2ef2089c3a91601041e162850b08162cb489e8aec81fb29fc8368a6481c728344528a1481af15542fc80d70816136c5ad915b1671035e598887f1625035687185c4819f2c4c58c8aed11ea463c58a40c9942a28c450b828713ed030e5e085e7160902560c880fa80b708bc07d405180a21cfc0618023107a02dc18083a507aa034404a80c300a20e241d680b7107a0c0439f802302a6005406483a50f9602d48b091411e623aa478385b1000a016a051c73b0622097c05140c98cb2088c06490208187196404a8051018603541ef80d70b1e033c86883850712038c4a584f5093a0f6428385c7040216b4235835e81af033c06a80510b1e054c0fe81db201605c402384ef00f2044c06b80cc81c71cfc06a80510f2623ec1c2838912aa041c24680ee81ab196404a80510186434439f909901aa15f41c28389115a07c487886211f4e03ba06ac73f2132196404a8051018643442be8153002a0e140b48593165643c40a880ef0df206dc222852f0536432c08c81f70aa1033e32c809500a2030c0a9873b002a1cfc122812f001e163c1ef81fd0f26076c805817111f60b5402381250e2a47e424685a701a903266e78575019d030e70f85110b123b9c0a9873b001e033c7da405180a2030c07e80c90e7e008c04a8015071205f42ba81650446346c332840501c60e6422681890af224cc0d989a483130e2449881b30311038e04a80c3071203f40be801500a203240b282230cca101468d84ef03263b64071416589de15d41d6873f004605942d584d10c5e3d5c1af41938186025402880fd019205f40b28015074a088c1c48193108226520c9c38912e624c41118317089a470c0d3818882cb15d41d6832d0e7e008c1d287cb020211cc09381f502ea13bc813862f02ca135c233417d8186042c1134175837e0c4404840c98216032411340fd81861324028405b927e24dc49a900700b5030e061817481ef13c476c40c380a2005439f88f90e32166c0578419018603dc6da81650e8615ec813909881ef01442cd87490e0e104c19a80af026a025432c824504be029c3c4836d05fe053c15281c080a3025400a805101ee05f41d688a1001e088c08581930cca0e2407e844d06163a7c1658499130615e44c0417d80a205d600a88f90936434207bc01501ee0eb4064819281ef00540974051802a03dc2cb8051069a04dc111835d0a7d014607b809500a20ec4007859700a605d410783c70666084401385ab044600540be83a30cca0f1423d840504e6098a0bec015001e088c0be40f7802a03dc085834d026e088c3a18ef30cc903d60bb8173029e03d2073c01501cd05f61ae82ea81eb02fc07a820282171cfc011817c812b0eac04a40e38a56042a062c59b0832104c6da820f0371025604a838b01c5025607b80e3002a16840da84ef012a128c0e080b30189070620c817508d2097c0dc41b581ee168447c80e3002a196424d90d1036a014c0608f8881ef005407b41b5875e003a071c01701c506a630d849c81c70ebc07140ef870a0e244a840e381c606d400a80ef01be06a40f540ef8b4223e400a8659001e126c11180ef21a2014c0ba820f06ba1f1404e85831b6906e629b85830a7d06d600b801501c61cfc84c83ed11f106a62cd80af0186071c1904193801e088c6e741898712265a031c38900c5025604a841d01590606780837082fb1c5438c8389135504fe1d98d80825f1cfc0869099039a4342095c14f07f101be1ea806e8227073c21e82a2820f1b248ec83db1df903fe0fe901681f728f433040a981520e1c10540ef8056433200ec01d01de1a74449896c81df1cfc077912d00462502077c37f12820e9438a80ef01f60d440c040fb8e7e14346c840ef8e7e250400e80fb0a6a36442bc800700ce1c54450896d071203bc36485d112d103ee2cb8137159d03b611782c4804b009406ec4f508fe12ac16d86f2806f044c7bb870b0e0a04bc3af402588fe0f4a00ec6590052250400e869d075600dc21f802512d900a61bf8b0c803b250400782231b9e19942ba8405081614d409b853e801f0624014800f003a007c1c487cb134204641a680db9e42264a046c6c9058241e203ec46b0701003e014800f069a003c00a873f0046007400f83891326271c06c871502a226d201fc28300d500a600e801f0ac9008600b83b0803b00840c4801d069a1f2c08c8029071226047908982805300840c4801d069a0eac1d2873f0046005400f873b107a02dc0a980d90b260c0475491611e62432c76183ef088a15c4360839d007e1d0a010c553003b00740c480150e7e008401187cb069a0eac8de808d027e00a46c8807d1b9d02363e5811907560d341d2873f0046005441e80b72282093c1808ea922c2432c3d4842d088a140c2388035000a281a010c01d0042023406d857b11f1) (q (ReplayFast.packedGroup 6 0x2e844e68a2b031604bc0628b28807f0c6c028877300fe0084011832d074a1f2c08c8085014e02d47768f07026e049c08081750622075421c8edd005a130c1ff81950d8212b4717803f0be2035423680ce814f1ce401087cb074a1dcc028832d00460db41b78ea904be041418f8137020210e403b8609032a37a470c838f1a91021601087cb074a01443b98023010a02d478381370636196403f8eed235e15bc03b80a707663394899800504361af45188a2d0ef20622042c77300a2008401183a50f960c6c03f813700ee021475480a7850226f44ec90891351021670d8deb071e352c18f916701071af403cc2971c8d01de57c819f15ea21fc584403f91fe17bc57840358cc21bf431e8b5108fa14ba010c021009a00843b98051007e00d41d7895723f2436432c8a87048a07344f14035804222843b98051007e238454a8957004219645438a9321b2060c546848d14e201dc03c8a7902de299428286e70d8e0c4c32681af06ae3ddc525846b021a475c1dd83e3093e069401a407981ca054203bc0510ee600fc54a89571526196454389e3045630b40d98312807f00843b980510cb200fc8fc80771756123489283af11f61c7c8fc90d30d3e214442681fd033a185432c82452176096c18d807f1aca0f74827810d0eb203b43ab85df0bba0bbc16580850f4101de01f83af0ee6014401091f9039100fe01088a100ee008401f80510ee643a432c8bab091a449403c90ed023a1414298865d04de0e9c05c40798ee623ec01080770cb22eac24691250e3e014401f816f120a176c1d3816c80ef00842d080510ee643a447d807721da06d4086807921a606a4807407989de04743b9805102ca03ec202822d015a020c04681ad139a079c1ee848d046206c48924077807e1dcc47d80210b421dcc0cb912500ee03ec771866480ef1dcc02890e9045a0e9c4be84bb077603940bc8079120900fe028877321d2008485d825b007e0c5c086911704fd00fe028877304b642ec32c824521d223ec01090d3063601fc13f810d0b4213bc6d781cb17561a7c36e803f091a26a201fc71f0eaa171c31740218ee6014432c803f00422a1c4ab8695151a0dec3b98051007e00844ab8695151a0e2c03b83a900a21dcc01f802112ae1a54546838b00ee0e9c0288773007e00844ab8289051e238454a8695151a0e2c5388a7f0cb209144f182c504fe21fc14a8a570aea029c07e4077952a04b453f4021807e1dcc32c80210706043c03b8114821f043c1d4810f0ee6014403b897d075e19645d590bb04b601fc1628295053246940a3410f80ee1cd43b99099224a014408783c906660dbc87483a7213207c432c82452176096c18d807f1aca09fc0b08159021a36c40578624821f01443b990e912fa01dc3b980510cb22eac8c7813d02de421408d402180420ea43b988fb004201440c68ee70706266c00b877300a225f419483bb2176096c65f81ed038e04a413789cd0e3a245a035c9d9137a26a44ea86250e3e101a010c77300a243a4010833303421cec0a9883b021e0f143b9909902a620ec1d98659007e04540f883e3060601aa0d0c0210ee623ec02890e9213200fc89283a72176096c1c185d30e3e1d543ac82f5109a21440f883db077e188c13f82cb0dba12e47ed4021804206363b988fb00a242640e7912482db196486780b8822b0e2c5d5409584da230202dc9d90d2a2ef201fc09500b600fc02d83a700a21dcc84c811511f604b400b805a825b292c1dd8f8714e1045604a805b022a00fe15a87350ebe0f3409683e7007d04b639a875f079a0ad409682f3007d04b639a875f079a1d74178860a822b016c1d7805b074e1dcc84c805111f604b40f681151a3504b60288773025a23ec0db80fa825b426447d8115845a25f41dd8f870042449203cd0010b8e005c841912480b71dcc028805b12ae278c11583051a360c4c039c66103420b1202dc18d075202540dd82b50e6a1dcc0c6805104b642ec68d81ed0ebe1d7408f83cd099e07dc066807302a6016c08c807902d901ce15a811f0e6a1d743af83cd00e608940968125090a16d415c811480e70ad439a8072837706341d4877300a2096c0dd88f703d9073e1c181c5a11225f20ddc77311f601443b9825b2176016c0dbc661067a06da039c75f0eba047c1e6806b00e63ebc0dd418d80a21dcc12d90bb076206340eb88fa831b426468d81ed00b6063433081d10232101431d86fd10c61aec35e846b052a35b4076830513650706460897d13b226a407289b2812b073c1d780510ee602540e781510ee6014404a8a7f11c207c486c8a9310ca21a40e783e30dd60ecc1dd83b9076e136426d84dd11f61e6452b8735102a1d942e390970382005c07e41c18a4a15a42bf918f14f106de1c1812992fa06848464095839e0ebc0e78095074e04a43b9909900a243a40e8822d067e266c4be88a523f6449412a89b282531dcc84c805121d2434c47d81d1038a08b4876808d038227340db9124812b1dcc84c805121a6073c1d380510ee643a41c1877300a225f404a89b30252046419f835d10c504a6289906f098205e42ba85c31536226417483f3080a04a415c90ab037e273204ac17f23f63e8c19f91250b120252053c0a7082506de0a98519036d07160e9822d1a1603ec37e811d16862d6c57881c51675074e4de89d91336) (ReplayFast.packedGroup 6 0x342ae859304b208647c0915d226900463cd8296801b1dcc000909900421574006821900e243b4008810d00a22a44032895714e203f47ad8305080a19c46ea822303da0ea489e8a4a80cb44942bb90dd063a1c8c52f838313990146000855d00e243b484c808900f2255c53880fd1eb60c1420281550595004627890b5083642cc7a680650a1e1c2c38282d907ae10c2006c7730042158403f80010aba426400690ed0022043426d805100d2255c53880fd0a0a0ea4525852d0dd610141448dd5227a07b2034c4db224a15dc8ad88fb0e6a15dc252874480a3158484c810d09b643b4548807901fa41da008d0ed0042158403f80010aba426485a8011010a255c5388a8d00a21a6453c849500d10216000855d004244942bb8051120a0ea424a81ed14420cfc89e84de80a315dc2e480508023106c85a90ed0042158484c8a91010a255c5388a8d01fa1a641248a79002201a603481ec810b2a4403cd085224900363b9802100fe00042ae841f069e0034548810d02aa09fa006c59b069e107c0bd80af216a143c0298fad001a01e40dc90e5030901e62cd80af082604d4108851a80ef0e1483d406b96e2247457e918f1715016e2ca8bb10c821b3435a40518a0e3efc30f85ad080a2c2a027c71d0eb1008612d89e280172e745cc9079172d0006010800101b200841d5800b000200843b98051009e228402d807f0cb2008c11183ad065a0e941a3806b00ee05f403c8147017240c489e89fe80f3199468d8107145901de2cb853f080a1994631814680d7196409187390b4216ac81384ef1fc618bc1af84af24621074148405b868e19641ba81230e720cb4326871106ae016c055806b0a46120c22e842480d70e842cb8eaf0c5d016e23f80af0a45013e3b98021075a0144000800b065a008c1d287cb069a04040938175037e0c44016843907f60fd41ff91071d521b040278023074a070403f831b032208ac6d6854b020d002e01083ab0015013e2d084c6801719643b98021004600040058051114200d2015c20f009d002e01083a5005600043b9802300b601ac03b80c720123c8c005914480ef008c1d2805b05a2173c039c32d22ca0602035c0510ee60004015805b0cb2088c5d5831b00d60c8c634405b8446196410784f7009e18ec5d58660805700043b980210046014432c83a50f960eac015803500b6031c039900f09f201d60ac82ce80e70974027405ba0123b7c807402b80421f2c09383ab074a0eb400087730046014432c805b0e0e01cc03b802b0ad6462c24181f505561092015c19900f200ac1558075010a047c804913f090d0216047905b0632402203acbab00fe0c6c1408d4b118201d44be40799dba0ac41b580c7019605643098bca80ef008408087cb024e146a039c02102021f2c093814280b71f2c0938101074a0cb4011814306da0dc40a78f2f0a3500d65d58034809f099417c9008806b01fc18d8078800300841d5800100421dcc0118035107a0e9401fd1410ddd00d6010803500b600fc111804f074a1dcc02880210046022c0428077227a0a3c4de80a313b1013e32c8001006a016c01f83750e721dcc0288021075a008c1d282a9038e030430481950382013c02b804905260a3c13e88eb17ee2f8c5f580cf091209847e480e8807f1dcc028802100460e943e5834d0116021408c803f00ee0a3c144913c80b71dcc0288021006a008c02d8073012a0e9402d80a70d2a36945d0847d10fd029e4de80a3838a26a204ac3e9075a008c09b83150b3603d40ca8539000604fc3ac407380a21dcc010802300b60e943e5834d023200fc34a80771b4a42245d040358ee600840118659006a0dd4039883d016e39e4107800303ea0e9406a4073806a088c0108d1b00e60e94045c77300a2008401181c7014d01ce3b9802100a200d41118023074a346c0358085014e0c140394085943628c450a908913ed020e05d80c0806b1dcc0288021075a000401183a50f960d340808127006a054c41e80b7060202d48b08f0701463dac041808504561984332863d080a424480a4085919a286c5188a0d13ee10bc50b4083937a27644cd89cd136605a44be40358ee60084028834d0f96049c08c8023074a0404196803f010608ac01a8d1b0e7205d40df80a703ea0fec0de408381c6286a035c841139900fe4de899b114a26a2000c0210ee6014432c8001022a0eac41e80b70602054c39d832d004601fc18d83a522c23aa47a5803f04be369c20081f50aae040201fc0b10105000601083ad00420eac01f87730042008c0288001023204dc042869f137a2764312887f1351000618d80510ee601fc32c803f012a2eac0108023065a0e941a4822301860304024800118d201aa000c021065a0d2432c8773004600fc5d583a50182012402b804f00a2025403f82230186098406a809b029e0c7c04580bf02ee00042ba80d6817f02fc0b0850108d1030e0b780af019209fc067403f80420eb401083ab007d02165d28b57114a2df201fc021007e0d1c3b98659007e021439c82230042008c1d280c30182012406a84290d0d0356130836322bd030606082468187008419683a50ee6014432c807f063600fc042873901360db418f90211d52013c62f8ca91bd6386c6a5838f034623ba053c0c30565021632c803f06ea088c02887730042008c330863d1246)))) (q (q (ReplayFast.packedGroup 6 0xeac2c88023007d0006004873b001a00041d684571cf202dc10b87cb07560c6c2c8802f175600d404080048013002c39c80090c8a00341968f811b0a015c11d8031031e008c52f82e709860e6c00883a50007000c06a4009801a002c004818f002a046409b88a100950056006800b0012063c011832d074a0d241d5801504c2000c06a809b029e078200ac739007e0db2004c00d0012003e78c80228013003c004800b0e7200341968a5f004207d401980151d490086322832d04760e9404840158e721914196825f020600c452f9081014204e4812400f80161ce40068747004600341968009069208ec1d2800b0c8a1ce46c2841108b60a2c2a180d50021002600683ab001a005409b811900160cb4000831b005a00ec025800900421e22004c00d024e002c0998311026e0eb439c832d0002097c81081f508720e942d5819907ee00247548f07015a1b040078026802b003400580151dc2008a00ac00d065a0eac1a481230002002c39c802d007a0054015836d076610ec2d08035009205dc0f38045071201fc1f14045a2f2270a015c00d005a00f400a832d0692002c1308003025616ac0b1401580020e94022801509c600aa01ec00d07560cb41a48083001500b6770800b801a0eb4005402182b631a2005c021001a0d1c010800d001604cc0694021801a1dcc011800b07560cb41d28349047609040168021007a095c4508047002a0e24085874300c6113404685850125011e111807f009a01e402380510d3228ac13f892280a31b9c375829709aa191c3dd81410c5e134406586130b7216d409d83c0809b05ac4c5404796522cc434c808c807b1684016c00d0ee6008c016803d065a0d241d2817102e604c400184b2805b0034005877300460cb41a4823b074a011c0168705007a41d4334403d801a002c1968349047609040a584ec805b0034005832d0692090411d8545005900ae0858742801700341d5802b0ee6000401e811900760e243b98001005600340118bb5175a002c01e81190096049c09983a500b6050c80784f903f201d2025c00100960e242f0404b934226d44528992807b00040068773006a00ac0058023065a0e941a4803d00960e24091822312362eb45da830504fe016c59184f50901012e4d089c7138a264c0c9801508c100ae005800d0ee6008c1d2834d026e00f42cb802b10ea02746c0804b09f20a3201ec001007a0e24022cbb516de17947c38b9a807b26844da89c712f226fc2e983bb009d002e00683ab001a1dcc00580011756008c01e8389175a2ed40468bb2807b26844e289930af22eac4e389c503261d0a01dc9a101b6271201ac93907122892017c7cb074a0c6c5d58023065a00040ae805d00e20dc40a4802f076633947bd86bd000a00d45138a1f2162288a005c00d063600043b98023065a0e941a6813706ea03142cd831500a614e429f92370e0e1c2c1ad836d00e6053c1d980cb0c26151c01a810b001645fc0af8c69138e055c4e0400b80160164035402792362bec5c481ff0b2a05fc6a0400d804e0ebc0064027807a168400680010b3e01bc01d8065004d00ee39c8d851f02191411c842308b600ec0a5810902e5009e01e859f000201bc006804d0e6a0b84022841f0846104415c802d004e192c1fb404d807a167c006800100de0144026804480a3228401e404d807a167c000806f083e01b420288fb00a2003402683a700d214142628a910a6204748738a4a80e31c14058406f8aca1572022c23f0ce100f601e838b007a01140068065843208e489a403d808a1dcc038806500d201b4006803d0296045c33484051eb501b647c912680d343448764065a13202a4909912680a303bc89b404d80ee1582023c13102c20994259402d857200b40a5833722660dba022c0010aca1dcc000855c805f0a6c037401184d21c42006c001002200340288564801b003401791f9000200442b2801f0a1e3bec006802f0e7e011447d8735013e0ad4906806d019a09dc27f820122ee148c0d582cc805f004447c87190002159400a802f069e037a017c00100221594023801f001a0c6c39f8fe901f2011401788fa808b23e400a804501663642022c0010aca007c2d08341230a107c7d680450a6e04fc86d4047801a0044000856509de03fc1aa4045870a2402010c597089e092c20b853680230034026801100d20034010858d0b1e0f7c0a9825903fa3b9c805915702e243b40238507023204942988405024100860088069001a167c8fc802111f6449c03f8561008a3e0411182c5052a03fc26a86e90d8e16940f640458b42167c47d91f90e3e15840fe91630eb242a40324011801a00443c9800d11420034034801106360d542d0804501f200ba008c00d0022123400688a100220034034859f1522008403f8085021a3e04111827e810b00341aa80688023003403480110e76163c0a98259016219aa008c00d00d2167c04288a11522008403f8561010e13541aa810d04fe088c00886e8810f008403f831b11f60fa45488355021a02242d08231008a171c0438c40810b0034034859f010a13e4034800d0b3e1bb4042c8fb00fe15841aa802103ce2a44086808904fe06b419f8957151a0a240464079945e249c13f8b2e80d30034000859f0ab901961dd8112801b00343b980010aca039c028c59304b2007a006c7730002) (ReplayFast.packedGroup 5 0x169414a8c73008604c44978c43072d005e00e873f0032005c00a402d9ece00b4000802b12c500b64d9802b86fa0e0c7b38389000900760008009003900a60fd81671701009e00080f0804b00040144023800244b2003c001000d006e000801a80433aec4ea800112d900462d282951d2d0036021807d222100160008a4112de008c575800d15be0eac4f983a522622a8c182800515ce0a6466782c5064e0082002c00504761e6a002c00112de0eac4f98305074a2a8c0119131000a017c012805500220d22012c05f004a0d2409382bf0f75009632383310b1500160118aeb074a2a8c1d688ed226227cc1118241068e0d0c13f8aaf0222061c0028abd15a210bc56c90db158e053428e80d100c1004600083ab13e6008c575870d064a32fc5739149211900360008a41001a0eac4f9400d8002008c575896f001a2ba40c18c2d00422b9c3268010801b00044b780250d2a0a3c0108001001a0b1414a91a515ce0a641d28aa2804b0004006802312de0eb44768025157a04dc1d29131060a0f8c33281f1080a027456c40258002008c575802511422b62012c001001a21ec0128d1b0cc22b1c573863d0ba20082008c3090021009638f85d30a0a15dc87c8a2122b61d543ac81c301c212e417a920f0a9d00864e6800100f500660008038802f08f40204015800223ca009c97d07762762005c001004623ca004c00101e50016002849515bd001600489f3000a2ba423f835715ca18f40068663080a03da004c00515d2002c01b8aeb00122b6423f835715ca0e9c00b819b158e174c027400b8752002c1d7822880170ea4551819d08fe0d5c572827b15be18f400c89f3075a0034520832900162af428988dc8017002456c83a915460ca423f835715ca09ec56f863d15d61c740068d4d0cc6140c20285270895002623f800515d20d5c57280dd21e600941d689f3080a290413d800b15bd001613d8009080a001456f40098db609ec00488ed15be11fc04b89f3001a0d5c8308ae48013004c56c8ae900122bac0118253004e290456385030a262af408e889c80132b7c0098ad9001200540108405000b42ac002402788fe0d5c5728ae90042101424a90ab15bd00863e387b703be171c0bc847f14a23b646c780eb019a0d5c57290a915d6008c52086bf052a0ab43c88aa2802b146423a8ac680273ddc38587b7033a0094574801315d6002410681fb0fa50046006914905890036115896e801708bc64f40098d8e1b245738005834e2b92001cfc712fd0006004800d065a00046d3883d016e097c2c881f5074a008c001834880030024006800108ae39e48ae400180120034000883d074a)) (q (ReplayFast.packedGroup 3 0x3c64005400f8056003a001c0030051001600180048027000c0094023800626f2010c00313b1007e001897c803b000c4c54017800626a2008c0031279003e00189d2801b000c4cd40098a2600b2001c00100ce007439f80190c8e000c6ea840504f6009400f8223001e0034004837f004d000e0008067003a1cfc00c801f044600ac00188a100420044007c017005600040524003803a1cfc00c801f068e003c0158001074a000c1e880090e7e006c033801d0032007c11d8241002e191c0118f77028202f406381310132090a011c0010e7e007400c8067003e005c004801b074a003c1e8802b0006008c1118025028a) (q (ReplayFast.packedGroup 2 0x5a002c0150672002c0158005001a00841d58011004a00741d6801b003e3e5c8d3800f052a1afc2d2846b22260062012c3ad00560eac008800b00420ce400283bd0e42006c3ac85c7004a007e1d2801e804b0cac7c18cbf053a05e4012800e804f1f3c09b85870029009601285c10059009623f802c8017) (ReplayFast.packedGroup 1 0x1ece002c00a8005004e0004001802b074a001c0108013001a00248bd8f8500450036002802721b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32700 : (runProg 6 (evenMask 217) (s32700,get4 s32700 0) p32700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h58 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32700 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z5267,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),Z6871,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2441,Z7674,Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4414,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),Z5402,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1909,(R (R Z7036 u116 116) u119 119),Z1909,Z1909⟩,⟨Z2655,Z7833,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z5020,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z7260,Z2080,Z2080⟩,(R u57 Z2947 57)⟩,⟨⟨Z611,(R Z5138 u84 84),Z611,Z611⟩,⟨(R u28 Z1403 28),Z5816,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7459 u116 116),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5299,Z859,Z859⟩,⟨(R u100 Z1753 100),Z6896,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7712,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z298 u69 69),Z4695,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1048,Z5427,Z1048,Z1048⟩,⟨Z1951,Z7112,Z1951,Z1951⟩,Z2681⟩,⟨⟨(R Z462 u12 12),Z5048,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5740,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z7283,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z654,(R Z5159 u84 84),Z654,Z654⟩,⟨Z1487,Z5845,Z1487,Z1487⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7490,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,Z5325,Z910,Z910⟩,⟨(R u100 Z1796 100),Z6935,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2518 57),(R Z7729 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4919 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5474,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z7163,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z514 u12 12),(R Z5073 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5771,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2189,Z7337,Z2189,Z2189⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z710 7),(R Z5179 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1566,Z5871,Z1566,Z1566⟩,⟨(R (R Z2345 u110 110) u125 125),Z7561,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4294,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z5377,Z961,Z961⟩,⟨(R u100 Z1866 100),(R Z6991 u119 119),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7789 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z343 7),Z4950,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5498,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z7221,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨(R u76 Z579 76),(R Z5093 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,Z5794,Z1381,Z1381⟩,⟨Z2232,Z7392,Z2232,Z2232⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6812,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2423,(R Z7628 u116 116),Z2423,Z2423⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z6879 u116 116),Z1720,Z1720⟩,⟨Z2448,Z7682,Z2448,Z2448⟩⟩,⟨⟨Z267,Z4571,Z267,Z267⟩,⟨(R u28 Z985 28),Z5406,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1920 u69 69),Z7055,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7839 u119 119),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z421 65),Z5031,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,Z5586,Z1195,Z1195⟩,⟨(R u57 Z2091 57),(R Z7264 u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z625,(R Z5145 u84 84),Z625,Z625⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5826,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u76 Z2272 76),(R Z7472 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z5304,Z875,Z875⟩,⟨Z1758,(R Z6900 u119 119),Z1758,Z1758⟩,⟨Z2487,(R Z7717 u119 119),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z306 7),Z4722,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z5457,Z1058,Z1058⟩,⟨(R Z1973 u118 118),(R Z7126 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2690 u36 36)⟩,⟨⟨(R u76 Z470 76),Z5056,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),Z5745,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z7288 u116 116),Z2145,Z2145⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5163 u84 84),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5852,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2308,(R Z7510 u116 116),Z2308,Z2308⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4171 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),Z5333,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1817,Z6940,Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z7770,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5480,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),(R (R Z7172 u116 116) u119 119),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2830⟩,⟨⟨Z519,(R Z5079 u84 84),Z519,Z519⟩,⟨(R (R Z1338 u92 92) u122 122),Z5776,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2198,Z7350,Z2198,Z2198⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z5183 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,Z6726,Z1592,Z1592⟩,⟨Z2402,(R Z7586 u116 116),Z2402,Z2402⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),Z5382,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z7010,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7793 u119 119),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4961,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5506,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,Z7234,Z2059,Z2059⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z587 76),(R Z5097 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,Z5800,Z1387,Z1387⟩,⟨Z2236,Z7417,Z2236,Z2236⟩,Z3318⟩,⟨⟨(R u32 Z761 32),Z5211,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u1 Z1666 1),Z6833,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z7640,Z2428,Z2428⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),Z6887,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2452,Z7697,Z2452,Z2452⟩⟩,⟨⟨Z272,Z4594,Z272,Z272⟩,⟨Z989,Z5414,Z989,Z989⟩,⟨Z1924,Z7062,Z1924,Z1924⟩,⟨Z2667,(R Z7849 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z5040,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1201,Z5716,Z1201,Z1201⟩,⟨(R u121 Z2112 121),Z7274,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z644,(R Z5150 u84 84),Z644,Z644⟩,⟨Z1464,Z5835,Z1464,Z1464⟩,⟨(R u100 Z2276 100),(R Z7477 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z885,Z5312,Z885,Z885⟩,⟨Z1782,(R Z6915 u116 116),Z1782,Z1782⟩,⟨(R Z2502 u110 110),(R Z7721 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4907 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),Z5463,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1977,(R Z7143 u116 116),Z1977,Z1977⟩,Z2735⟩,⟨⟨(R u76 Z479 76),(R Z5063 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),Z5752,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7298,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 Z3055 121)⟩,⟨⟨Z680,(R Z5169 u84 84),Z680,Z680⟩,⟨(R (R u94 Z1547 94) u96 96),Z5858,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7518,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z5367,Z926,Z926⟩,⟨(R u100 Z1849 100),Z6965,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2548 121),(R Z7781 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4938,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1107 94),Z5486,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),Z7184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2847⟩,⟨⟨(R u76 Z526 76),(R Z5083 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1346 28),Z5781,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2216,Z7367,Z2216,Z2216⟩,Z3228⟩,⟨⟨(R u7 Z725 7),(R Z5187 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u96 96),Z6761,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2406,Z7606,Z2406,Z2406⟩,Z3503⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4342,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,Z5388,Z973,Z973⟩,⟨Z1893,Z7023,Z1893,Z1893⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7821 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z5007,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5549,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2068 100),Z7242,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5101 u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5806,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z7440,Z2240,Z2240⟩,Z3322⟩,⟨⟨(R u32 Z774 32),Z5217,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1689 65),Z6850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z7654,Z2432,Z2432⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5294,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z6892,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2461,Z7702,Z2461,Z2461⟩⟩,⟨⟨(R Z294 u69 69),Z4631,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,Z5421,Z1032,Z1032⟩,⟨Z1937,Z7075,Z1937,Z1937⟩,Z2673⟩,⟨⟨Z440,Z5044,Z440,Z440⟩,⟨(R (R Z1229 u84 84) u96 96),Z5736,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2121 121),Z7279,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z650 u69 69),(R Z5154 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5840,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u100 Z2282 100),(R Z7482 u119 119),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5319,Z897,Z897⟩,⟨(R Z1790 u36 36),Z6924,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7725 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4915 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z5468,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1987 7),Z7158,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2764⟩,⟨⟨Z486,(R Z5067 u84 84),Z486,Z486⟩,⟨Z1288,Z5759,Z1288,Z1288⟩,⟨(R (R Z2185 u110 110) u122 122),Z7303,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u94 Z695 94),(R Z5174 u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u32 Z1556 32),Z5866,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2336,Z7552,Z2336,Z2336⟩,Z3447⟩⟩,⟨⟨⟨Z87,Z4278,Z87,Z87⟩,⟨Z942,Z5372,Z942,Z942⟩,⟨(R u100 Z1857 100),Z6985,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2560,(R Z7785 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z339 7),Z4945,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5492,Z1114,Z1114⟩,⟨Z2038,Z7198,Z2038,Z2038⟩,Z2851⟩,⟨⟨(R u76 Z573 76),(R Z5087 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1351 28),Z5787,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2224,Z7384,Z2224,Z2224⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z740 71),(R Z5192 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1605,Z6795,Z1605,Z1605⟩,⟨Z2412,Z7620,Z2412,Z2412⟩,Z3519⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4362,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z977,Z5395,Z977,Z977⟩,⟨Z1899,Z7027,Z1899,Z1899⟩,⟨Z2623,Z7827,Z2623,Z2623⟩⟩,⟨⟨Z386,Z5016,Z386,Z386⟩,⟨(R u71 Z1161 71),Z5570,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2073 100),(R Z7246 u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z599,(R Z5109 u84 84),Z599,Z599⟩,⟨(R u28 Z1396 28),Z5811,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2245,Z7455,Z2245,Z2245⟩,Z3328⟩,⟨⟨(R u76 Z791 76),Z5234,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),Z6863,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,Z7667,Z2437,Z2437⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u96 96),Z5268,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1706,(R Z6872 u116 116),Z1706,Z1706⟩,⟨Z2443,(R Z7676 u116 116),Z2443,Z2443⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨Z982,Z5403,Z982,Z982⟩,⟨Z1911,Z7047,Z1911,Z1911⟩,⟨Z2659,(R Z7835 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z405 1),Z5023,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z5580,Z1182,Z1182⟩,⟨Z2083,Z7261,Z2083,Z2083⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z620,(R Z5139 u84 84),Z620,Z620⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5818,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2269,Z7462,Z2269,Z2269⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5300,Z864,Z864⟩,⟨(R u100 Z1754 100),Z6897,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7713,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z302 7),Z4702,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,Z5429,Z1049,Z1049⟩,⟨Z1954,(R Z7116 u116 116),Z1954,Z1954⟩,Z2684⟩,⟨⟨(R Z464 u12 12),Z5049,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5741,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2131,(R Z7285 u116 116),Z2131,Z2131⟩,(R u57 Z3032 57)⟩,⟨⟨Z657,(R Z5160 u84 84),Z657,Z657⟩,⟨(R Z1499 u125 125),Z5848,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2287 76),Z7495,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z911 u84 84),Z5326,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1797 100),Z6937,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2521 57),(R Z7730 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4921,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5476,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7165 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R Z515 u12 12),(R Z5074 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u94 Z1319 94),Z5772,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2193,(R Z7341 u116 116),Z2193,Z2193⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z713 7),(R Z5180 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,Z5872,Z1579,Z1579⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7562 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4295,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z5378,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7003,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7790 u119 119),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z344 7),Z4951,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5500,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),Z7229,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2897⟩,⟨⟨(R u76 Z581 76),(R Z5094 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,Z5796,Z1384,Z1384⟩,⟨Z2233,(R Z7393 u116 116),Z2233,Z2233⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6815,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨Z2425,(R Z7629 u119 119),Z2425,Z2425⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z6884,Z1729,Z1729⟩,⟨Z2449,(R Z7683 u116 116),Z2449,Z2449⟩⟩,⟨⟨Z268,Z4577,Z268,Z268⟩,⟨Z986,Z5409,Z986,Z986⟩,⟨(R Z1921 u69 69),Z7059,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2663 u116 116),(R Z7844 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z5034,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1197 32),Z5712,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),Z7266,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z632,(R Z5146 u84 84),Z632,Z632⟩,⟨Z1447,Z5827,Z1447,Z1447⟩,⟨(R u100 Z2273 100),Z7474,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z5305,Z877,Z877⟩,⟨Z1763,Z6906,Z1763,Z1763⟩,⟨Z2489,Z7718,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z308 7),Z4730,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1062,Z5458,Z1062,Z1062⟩,⟨(R (R Z1974 u110 110) u118 118),Z7139,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2691 u36 36)⟩,⟨⟨Z476,(R Z5057 u84 84),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5746,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z7289 u119 119),Z2151,Z2151⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5164 u84 84),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5854,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2310,Z7513,Z2310,Z2310⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4179 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5338,Z915,Z915⟩,⟨(R u100 Z1845 100),Z6950,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),Z7776,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4933,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5481,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z7173,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2831⟩,⟨⟨(R u76 Z522 76),(R Z5080 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,⟨Z2207,(R Z7351 u116 116),Z2207,Z2207⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u7 Z720 7),(R Z5184 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,Z6742,Z1597,Z1597⟩,⟨Z2403,(R Z7587 u119 119),Z2403,Z2403⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z4310,Z141,Z141⟩,⟨Z969,Z5383,Z969,Z969⟩,⟨Z1871,Z7016,Z1871,Z1871⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7796 u116 116) u119 119),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4962,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5508,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),(R Z7236 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z590 76),(R Z5098 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u92 92),Z5802,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z7428,Z2237,Z2237⟩,Z3319⟩,⟨⟨(R u32 Z768 32),Z5212,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u1 Z1672 1),Z6836,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,(R Z7641 u116 116),Z2429,Z2429⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5281,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z6888,Z1743,Z1743⟩,⟨Z2453,Z7699,Z2453,Z2453⟩⟩,⟨⟨Z286,Z4603,Z286,Z286⟩,⟨(R u28 Z990 28),Z5415,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1925,Z7069,Z1925,Z1925⟩,⟨Z2668,(R Z7850 u119 119),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z5041,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,Z5723,Z1205,Z1205⟩,⟨(R u121 Z2115 121),(R Z7276 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3018⟩,⟨⟨(R Z646 u69 69),(R Z5151 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5836,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7478 u119 119),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,Z5313,Z887,Z887⟩,⟨(R Z1787 u36 36),(R Z6916 u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7722 u119 119),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4910 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u69 69),Z5464,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1981 7),Z7152,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z480 76),(R Z5064 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1274 121),Z5755,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7299,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u94 Z681 94),(R Z5170 u84 84),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7520 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,Z5368,Z938,Z938⟩,⟨(R u100 Z1851 100),Z6971,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2550 121),Z7782,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4941,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z5487,Z1108,Z1108⟩,⟨(R Z2024 u119 119),Z7185,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2848⟩,⟨⟨(R u76 Z529 76),(R Z5084 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1347 28),Z5783,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2219,(R Z7368 u116 116),Z2219,Z2219⟩,Z3231⟩,⟨⟨(R u71 Z733 71),(R Z5188 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1602 u96 96),Z6773,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2407,Z7612,Z2407,Z2407⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4349,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z974,Z5389,Z974,Z974⟩,⟨Z1894,Z7024,Z1894,Z1894⟩,⟨Z2613,(R Z7822 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z368 71),Z5008,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5556,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),Z7243,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5105 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5808,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z7441,Z2241,Z2241⟩,Z3323⟩,⟨⟨(R u32 Z778 32),Z5220,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1692 65),Z6852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z7655,Z2433,Z2433⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),Z6893,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2463,(R Z7703 u116 116),Z2463,Z2463⟩⟩,⟨⟨(R Z295 u69 69),Z4642,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1044,Z5423,Z1044,Z1044⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7076,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2675⟩,⟨⟨Z447,Z5045,Z447,Z447⟩,⟨(R (R Z1230 u84 84) u96 96),Z5737,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2123 121),Z7280,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z651 u69 69),(R Z5155 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u94 Z1475 94),Z5841,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7484 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z5320,Z899,Z899⟩,⟨Z1791,Z6925,Z1791,Z1791⟩,⟨Z2507,(R Z7726 u119 119),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),(R Z4916 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z5470,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7160,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨Z491,(R Z5068 u84 84),Z491,Z491⟩,⟨(R u28 Z1290 28),Z5766,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2186 u122 122),Z7314,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z700 u110 110),(R Z5175 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u32 Z1557 32),Z5867,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2339,Z7553,Z2339,Z2339⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4282,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5373,Z943,Z943⟩,⟨(R u100 Z1859 100),Z6986,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2563,(R Z7786 u119 119),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1116 94),Z5494,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2044,(R Z7200 u116 116),Z2044,Z2044⟩,Z2878⟩,⟨⟨(R u76 Z574 76),(R Z5088 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,⟨Z2226,(R Z7386 u116 116),Z2226,Z2226⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z742 71),Z5198,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6800,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2413,(R Z7621 u116 116),Z2413,Z2413⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4363,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z978 28),Z5396,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1902,(R Z7030 u119 119),Z1902,Z1902⟩,⟨Z2632,(R Z7828 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z387,Z5017,Z387,Z387⟩,⟨(R u71 Z1163 71),Z5575,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),(R Z7247 u119 119),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2941 57)⟩,⟨⟨Z602,(R Z5112 u84 84),Z602,Z602⟩,⟨(R u28 Z1398 28),Z5812,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z7456,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u76 Z795 76),Z5263,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),Z6866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z7669,Z2438,Z2438⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5270,Z811,Z811⟩,⟨Z1712,(R Z6873 u119 119),Z1712,Z1712⟩,⟨Z2444,(R Z7677 u119 119),Z2444,Z2444⟩⟩,⟨⟨Z263,Z4554,Z263,Z263⟩,⟨Z983,Z5404,Z983,Z983⟩,⟨Z1914,Z7048,Z1914,Z1914⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7836 u119 119),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z415 65),Z5025,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),Z5582,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),Z7262,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩,⟨⟨Z621,(R Z5141 u84 84),Z621,Z621⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5820,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2270 100),Z7468,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z5301,Z868,Z868⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7714,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z304 7),Z4703,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,Z5454,Z1053,Z1053⟩,⟨Z1963,Z7122,Z1963,Z1963⟩,(R Z2687 u36 36)⟩,⟨⟨(R u76 Z467 76),Z5052,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1235,Z5742,Z1235,Z1235⟩,⟨Z2136,(R Z7286 u119 119),Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨Z663,(R Z5161 u84 84),Z663,Z663⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5850,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7499 u116 116),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),Z5330,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1799 100),Z6938,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),(R Z7731 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4926,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5478,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z7166 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2826⟩,⟨⟨(R Z517 u12 12),(R Z5077 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1322,Z5774,Z1322,Z1322⟩,⟨Z2194,Z7347,Z2194,Z2194⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z5181 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z6713,Z1590,Z1590⟩,⟨(R Z2347 u125 125),Z7572,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4305,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z5380,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7004,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7791,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z361 71),Z4955,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5501,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u36 36),Z7232,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z583 76),(R Z5095 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,Z5797,Z1385,Z1385⟩,⟨Z2234,Z7400,Z2234,Z2234⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u71 Z751 71),Z5207,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z6816 u116 116),Z1659,Z1659⟩,⟨Z2426,Z7637,Z2426,Z2426⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),Z5275,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1732,Z6885,Z1732,Z1732⟩,⟨Z2450,(R Z7684 u119 119),Z2450,Z2450⟩⟩,⟨⟨Z269,Z4579,Z269,Z269⟩,⟨(R u28 Z987 28),Z5410,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1922 u69 69),Z7060,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7845 u119 119),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z424 65),Z5036,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5713,Z1198,Z1198⟩,⟨(R u57 Z2099 57),Z7272,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z635,(R Z5148 u84 84),Z635,Z635⟩,⟨Z1459,Z5830,Z1459,Z1459⟩,⟨Z2274,Z7475,Z2274,Z2274⟩,Z3378⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z879,Z5308,Z879,Z879⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,⟨Z2498,Z7719,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z309 7),(R Z4905 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,Z5460,Z1064,Z1064⟩,⟨(R (R Z1975 u110 110) u118 118),Z7140,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2692 u36 36)⟩,⟨⟨(R u76 Z477 76),(R Z5058 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),Z5748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7292 u116 116) u119 119),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5165 u84 84),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5855,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7514,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4181 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),Z5363,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1846 100),(R Z6957 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2544 121),Z7778,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4935,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z7179,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2836⟩,⟨⟨(R u76 Z523 76),(R Z5081 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1343 28),Z5778,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2210 u171 171),Z7364,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z5185 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z6758,Z1598,Z1598⟩,⟨Z2404,Z7599,Z2404,Z2404⟩,Z3500⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4330,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,Z5385,Z971,Z971⟩,⟨Z1879,(R Z7020 u116 116),Z1879,Z1879⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7817 u116 116) u119 119),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4964,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5540,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2062 100),Z7239,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5099 u84 84),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5803,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z7438,Z2238,Z2238⟩,Z3320⟩,⟨⟨(R u32 Z772 32),Z5215,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u1 Z1675 1),(R Z6837 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2430,(R Z7642 u119 119),Z2430,Z2430⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5283,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6889,Z1744,Z1744⟩,⟨Z2454,Z7700,Z2454,Z2454⟩⟩,⟨⟨Z292,Z4614,Z292,Z292⟩,⟨Z1023,Z5417,Z1023,Z1023⟩,⟨Z1928,Z7073,Z1928,Z1928⟩,⟨Z2670,(R (R Z7851 u116 116) u119 119),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z431 65),Z5042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5730,Z1212,Z1212⟩,⟨(R u121 Z2117 121),(R Z7277 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z647 u69 69),(R Z5152 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5837,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u100 Z2279 100),Z7479,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z888,Z5316,Z888,Z888⟩,⟨(R Z1788 u36 36),Z6919,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7723,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4911 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1073 u69 69),Z5465,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1984 7),Z7153,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z481 76),(R Z5065 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1276 121),Z5756,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z7300,Z2171,Z2171⟩,(R u121 Z3057 121)⟩,⟨⟨Z689,(R Z5172 u84 84),Z689,Z689⟩,⟨(R u32 Z1554 32),Z5862,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2332,Z7533,Z2332,Z2332⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4258,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,Z5369,Z940,Z940⟩,⟨(R u100 Z1853 100),Z6976,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2551 121),Z7783,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4942,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1110 94),Z5488,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2030,Z7193,Z2030,Z2030⟩,Z2849⟩,⟨⟨Z535,(R Z5085 u84 84),Z535,Z535⟩,⟨(R u28 Z1349 28),Z5784,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,(R Z7381 u116 116),Z2220,Z2220⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z736 71),(R Z5190 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1603 u96 96),Z6787,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2408,Z7618,Z2408,Z2408⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4351,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z975 28),Z5390,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1897,(R Z7025 u116 116),Z1897,Z1897⟩,⟨Z2619,(R Z7825 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),Z5010,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5557,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z7244,Z2070,Z2070⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5106 u84 84),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1393,Z5809,Z1393,Z1393⟩,⟨Z2242,(R Z7442 u116 116),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R Z780 u12 12),Z5221,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z7656,Z2434,Z2434⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5297,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1751 100),Z6894,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2472,(R Z7704 u119 119),Z2472,Z2472⟩⟩,⟨⟨(R Z296 u69 69),Z4655,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1046,Z5424,Z1046,Z1046⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7089,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2677⟩,⟨⟨Z459,Z5046,Z459,Z459⟩,⟨(R Z1231 u84 84),Z5738,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R Z7281 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z652,(R Z5156 u84 84),Z652,Z652⟩,⟨(R u94 Z1476 94),Z5842,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u76 Z2284 76),(R Z7485 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z5321,Z908,Z908⟩,⟨(R u100 Z1793 100),Z6926,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4917 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5471,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z7161 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨Z493,(R Z5071 u84 84),Z493,Z493⟩,⟨(R u28 Z1291 28),Z5768,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7326,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3069⟩,⟨⟨Z705,(R Z5176 u84 84),Z705,Z705⟩,⟨(R u32 Z1560 32),Z5868,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7554,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4286,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z5375,Z954,Z954⟩,⟨(R u100 Z1862 100),Z6988,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2576,Z7787,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z341 7),Z4947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1119 94),Z5496,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2050,Z7209,Z2050,Z2050⟩,Z2884⟩,⟨⟨(R u76 Z576 76),(R Z5091 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,Z5791,Z1378,Z1378⟩,⟨Z2228,(R Z7387 u119 119),Z2228,Z2228⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),Z5201,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6804 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2418,(R Z7622 u119 119),Z2418,Z2418⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4366,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z979 28),Z5399,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,Z7031,Z1903,Z1903⟩,⟨(R Z2635 u179 179),(R Z7829 u119 119),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u1 Z389 1),Z5018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5576,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2075 100),Z7258,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z605,(R Z5113 u84 84),Z605,Z605⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5814,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2254,Z7457,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u76 Z797 76),Z5264,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1701 65),Z6869,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2439,(R Z7671 u116 116),Z2439,Z2439⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5272,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6878,Z1717,Z1717⟩,⟨Z2446,Z7678,Z2446,Z2446⟩⟩,⟨⟨Z265,Z4562,Z265,Z265⟩,⟨(R u28 Z984 28),Z5405,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1919 u69 69),Z7049,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2661 u116 116) u119 119),Z7837,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z418 65),Z5027,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1194,Z5584,Z1194,Z1194⟩,⟨(R u57 Z2089 57),(R Z7263 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121)⟩,⟨⟨Z623,(R Z5143 u84 84),Z623,Z623⟩,⟨(R u28 Z1409 28),Z5821,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z7470,Z2271,Z2271⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z5302,Z871,Z871⟩,⟨Z1756,(R Z6899 u116 116),Z1756,Z1756⟩,⟨Z2485,(R Z7716 u116 116),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z305 7),Z4707,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,Z5456,Z1056,Z1056⟩,⟨(R (R Z1971 u110 110) u118 118),Z7123,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2689 u36 36)⟩,⟨⟨(R u76 Z469 76),Z5054,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1239 57),Z5744,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,Z7287,Z2138,Z2138⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5162 u84 84),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5851,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2295,Z7506,Z2295,Z2295⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4130 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),Z5332,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1805,Z6939,Z1805,Z1805⟩,⟨(R u121 Z2538 121),(R (R Z7732 u116 116) u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5479,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),(R Z7168 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2827⟩,⟨⟨(R Z518 u12 12),(R Z5078 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u94 Z1331 94),Z5775,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2196,Z7349,Z2196,Z2196⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z5182 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z6725,Z1591,Z1591⟩,⟨Z2401,Z7582,Z2401,Z2401⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4306,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z5381,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7005,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2596,(R Z7792 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z362 71),Z4959,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5504,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z7233,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u76 Z585 76),(R Z5096 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,Z5799,Z1386,Z1386⟩,⟨Z2235,Z7405,Z2235,Z2235⟩,Z3317⟩,⟨⟨Z758,Z5208,Z758,Z758⟩,⟨(R u1 Z1663 1),Z6823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,Z7639,Z2427,Z2427⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z5276,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1740 100),Z6886,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2451,(R (R Z7687 u116 116) u119 119),Z2451,Z2451⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨(R u28 Z988 28),Z5413,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1923 u69 69),Z7061,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2665 u119 119),(R (R Z7848 u116 116) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z427 65),Z5038,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1200 32),Z5715,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),Z7273,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z641,(R Z5149 u84 84),Z641,Z641⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,⟨(R u76 Z2275 76),Z7476,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z882,Z5310,Z882,Z882⟩,⟨Z1777,Z6913,Z1777,Z1777⟩,⟨(R (R Z2501 u110 110) u128 128),Z7720,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4906 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1067,Z5462,Z1067,Z1067⟩,⟨(R (R Z1976 u110 110) u118 118),Z7141,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2719⟩,⟨⟨(R u76 Z478 76),(R Z5059 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),Z5750,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7294,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u121 Z3048 121)⟩,⟨⟨Z679,(R Z5166 u84 84),Z679,Z679⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5856,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7517,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5366,Z917,Z917⟩,⟨(R u100 Z1848 100),Z6960,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2547 121),(R Z7780 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,Z4937,Z334,Z334⟩,⟨(R u94 Z1104 94),Z5484,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),Z7182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2839⟩,⟨⟨(R u76 Z525 76),(R Z5082 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1344 28),Z5780,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2212 u171 171),Z7366,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3211⟩,⟨⟨(R u7 Z723 7),(R Z5186 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u96 96),Z6760,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2405,Z7602,Z2405,Z2405⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4334,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z972 28),Z5386,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1885,Z7022,Z1885,Z1885⟩,⟨(R (R Z2611 u118 118) u122 122),Z7819,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4977,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5548,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z7241,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u76 Z594 76),(R Z5100 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1390 u92 92),Z5805,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z7439,Z2239,Z2239⟩,Z3321⟩,⟨⟨Z773,Z5216,Z773,Z773⟩,⟨(R Z1680 u161 161),(R Z6838 u119 119),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2431,Z7653,Z2431,Z2431⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6890,Z1746,Z1746⟩,⟨Z2459,Z7701,Z2459,Z2459⟩⟩,⟨⟨Z293,Z4619,Z293,Z293⟩,⟨Z1025,Z5420,Z1025,Z1025⟩,⟨Z1931,Z7074,Z1931,Z1931⟩,Z2671⟩,⟨⟨Z436,Z5043,Z436,Z436⟩,⟨Z1224,Z5734,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z7278,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z649 u69 69),(R Z5153 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5838,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2281 76),(R Z7481 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z5317,Z895,Z895⟩,⟨(R Z1789 u36 36),Z6923,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2505 u128 128),Z7724,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4914 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1074 u69 69),Z5466,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7156 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z482 76),(R Z5066 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1277 121),Z5758,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7301,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u94 Z692 94),(R Z5173 u84 84),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1555 32),Z5864,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2334,Z7540,Z2334,Z2334⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,Z5371,Z941,Z941⟩,⟨(R u100 Z1855 100),(R Z6980 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2556,Z7784,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z338 7),Z4944,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1113 94),Z5489,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2032,Z7196,Z2032,Z2032⟩,Z2850⟩,⟨⟨Z545,(R Z5086 u84 84),Z545,Z545⟩,⟨(R u28 Z1350 28),Z5786,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2222,Z7383,Z2222,Z2222⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z739 71),(R Z5191 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u96 96),Z6793,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2411,Z7619,Z2411,Z2411⟩,Z3517⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4361,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z976,Z5393,Z976,Z976⟩,⟨Z1898,(R Z7026 u119 119),Z1898,Z1898⟩,⟨Z2620,(R Z7826 u119 119),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),Z5011,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5564,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z7245,Z2072,Z2072⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5108 u84 84),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5810,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2243,(R Z7443 u119 119),Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u76 Z785 76),Z5233,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z6860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,Z7661,Z2435,Z2435⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1752 100),Z6895,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7706,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z297 u69 69),Z4666,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1047,Z5425,Z1047,Z1047⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7101,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2679⟩,⟨⟨(R Z461 u12 12),Z5047,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1232 u96 96),Z5739,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),(R Z7282 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z653,(R Z5158 u84 84),Z653,Z653⟩,⟨Z1485,Z5844,Z1485,Z1485⟩,⟨(R u100 Z2285 100),(R (R Z7488 u116 116) u119 119),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5323,Z909,Z909⟩,⟨(R u100 Z1794 100),Z6933,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2512 57),(R Z7728 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4918 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5472,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z7162 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨Z506,(R Z5072 u84 84),Z506,Z506⟩,⟨(R u28 Z1302 28),Z5769,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7332,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3071⟩,⟨⟨(R u7 Z707 7),(R Z5178 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1563 32),Z5869,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7555 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4290,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5376,Z958,Z958⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6990 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7788,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z342 7),Z4948,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),Z5497,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u36 36),Z7211,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2885⟩,⟨⟨(R u76 Z577 76),(R Z5092 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z5793,Z1379,Z1379⟩,⟨Z2230,Z7388,Z2230,Z2230⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1614 32),Z6807,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2420,Z7627,Z2420,Z2420⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4403,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,Z5401,Z980,Z980⟩,⟨Z1905,(R Z7032 u116 116),Z1905,Z1905⟩,⟨(R Z2637 u179 179),(R (R Z7832 u116 116) u119 119),(R Z2637 u179 179),(R Z2637 u179 179)⟩⟩,⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5578,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z7259,Z2076,Z2076⟩,(R u57 Z2946 57)⟩,⟨⟨Z609,(R Z5114 u84 84),Z609,Z609⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5815,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7458,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3353⟩,⟨⟨Z799,Z5266,Z799,Z799⟩,⟨(R u65 Z1703 65),Z6870,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z7673,Z2440,Z2440⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32700 ok32700)
