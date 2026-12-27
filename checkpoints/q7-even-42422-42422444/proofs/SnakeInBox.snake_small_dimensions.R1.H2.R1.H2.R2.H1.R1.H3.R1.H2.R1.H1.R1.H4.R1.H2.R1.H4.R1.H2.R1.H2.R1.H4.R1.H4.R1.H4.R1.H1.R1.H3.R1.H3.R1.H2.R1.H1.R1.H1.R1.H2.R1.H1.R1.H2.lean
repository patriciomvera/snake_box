import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s15735 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080980466318524500) (lf 286725) (lf 286725)) (lf 1564735) (lf 925807) (lf 136350985551916)) (node (node (lf 1204243) (lf 1130507969201946632) (lf 1204243) (lf 1204243)) (lf 99740291233317385788735498) (lf 2007277) (lf 16644030584)) (node (node (lf 1297089471455658000) (lf 1130534359763107882) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 53332287348809) (lf 3522869) (lf 8265105214304626065460)) (node (node (lf 1369155862660481040) (lf 82470351667222) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 15369789603) (lf 3449251) (lf 8265096218100487585864))) (node (node (node (lf 1409359877) (lf 9150666042126304673878) (lf 1409359877) (lf 1409359877)) (lf 13624713411) (lf 1666396739890462770) (lf 117660227125306)) (node (node (lf 14295474325) (lf 1103486372243030036) (lf 14295474325) (lf 14295474325)) (lf 909391) (lf 3187075) (lf 8486403088396713525292)) (node (node (lf 1026915284114751620) (lf 1130525565414785092) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16711885015) (lf 3195211) (lf 1080962875072053300)) (node (node (lf 1387139475112869924) (lf 7453367401470543560740) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1892455) (lf 117658213859356) (lf 1026930674659786824))) (node (node (node (lf 145136608681988) (lf 1117012562812010586) (lf 145136608681988) (lf 145136608681988)) (lf 125908377247941) (lf 9224480056518695862450) (lf 125358016593996)) (node (node (lf 14563860617) (lf 137999044624410) (lf 14563860617) (lf 14563860617)) (lf 6107586579) (lf 3227927) (lf 8855446056262632734764)) (node (node (lf 1417261) (lf 1130534363252768862) (lf 1417261) (lf 1417261)) (lf 1126021967331868826) (lf 3359067) (lf 8265123229802647207990)) (node (node (lf 9076653869361651925142) (lf 8781623053369664536624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500755017) (lf 7527091322972686172188) (lf 8412724216084984234060))) (node (node (node (lf 112711552835717) (lf 1080989263351119972) (lf 112711552835717) (lf 112711552835717)) (lf 48933166964805) (lf 16577781975) (lf 15033253984)) (node (node (lf 120409073868947) (lf 1130496976098770982) (lf 120409073868947) (lf 120409073868947)) (lf 9002984002601856041108) (lf 3195179) (lf 7527172400960118521908)) (node (node (lf 8707709976289488486540) (lf 7231862344203410636812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510338137) (lf 3391851) (lf 981886981804605498)) (node (lf 1414164371814629402) (lf 1080994217999302828) (lf 8855446047466539712540) (lf 8265105231896812109908)))) (node (node (node (node (lf 286739) (lf 1080980467258097748) (lf 286739) (lf 286739)) (lf 12819325111) (lf 925745) (lf 126455917625396)) (node (node (lf 12013707411) (lf 1130522262853320712) (lf 12013707411) (lf 12013707411)) (lf 14631395522) (lf 8523735135) (lf 8264952087519248678956)) (node (node (lf 11208532131) (lf 1103500667773452336) (lf 11208532131) (lf 11208532131)) (lf 66526963769429) (lf 3473723) (lf 981883683269722164)) (node (node (lf 1974449) (lf 909809595080851478) (lf 1974449) (lf 1974449)) (lf 57731139264581) (lf 3219847) (lf 8265105225299742343240))) (node (node (node (lf 4630683653) (lf 1008926170412744794) (lf 4630683653) (lf 4630683653)) (lf 1613893) (lf 2007251) (lf 12483117114)) (node (node (lf 7822230220957683957892) (lf 1130496975025029142) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449731143) (lf 3318163) (lf 9150503889449974857772)) (node (node (lf 1368103) (lf 138002265882694) (lf 1368103) (lf 1368103)) (lf 16711885013) (lf 3490125) (lf 837769594705231926)) (node (node (lf 9002857885867424759972) (lf 972870983906541610) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 61029808136231) (lf 136349911810076) (lf 109959619362888))) (node (node (node (lf 13422895236) (lf 9150612004428334268512) (lf 13422895236) (lf 13422895236)) (lf 7822338331541218279556) (lf 2007221) (lf 123159530176596)) (node (node (lf 14564139145) (lf 137999849668640) (lf 14564139145) (lf 14564139145)) (lf 14295916691) (lf 3490077) (lf 9150611975841031946284)) (node (node (lf 1351106279510458404) (lf 828737102924939272) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 53332690034775) (lf 3490139) (lf 1008906380545622070)) (node (node (lf 1515577) (lf 1071967769371164742) (lf 1515577) (lf 1515577)) (lf 66528037642313) (lf 900805695837372444) (lf 9150593979034708475980))) (node (node (node (lf 112161729912964) (lf 136347898544234) (lf 112161729912964) (lf 112161729912964)) (lf 4899528713) (lf 8121147481) (lf 126459138850916)) (node (node (lf 1286173) (lf 1130525563401519142) (lf 1286173) (lf 1286173)) (lf 52232775721031) (lf 3522861) (lf 900818889976905780)) (node (node (lf 1450151) (lf 8781442889593360089100) (lf 1450151) (lf 1450151)) (lf 6510288929) (lf 3539307) (lf 1035930177333149754)) (node (lf 9224227824150620029082) (lf 62129856929871) (lf 1026906485403975708) (lf 963886876946251860)))) (node (node (node (node (lf 1204357) (lf 8412724221582542372950) (lf 1204357) (lf 1204357)) (lf 12752224440) (lf 16175186096) (lf 116560447045686)) (node (node (lf 14161207443) (lf 1103463281961631756) (lf 14161207443) (lf 14161207443)) (lf 112713566560397) (lf 14093884494345342271550) (lf 810742499382820908)) (node (node (lf 1351717) (lf 1130507972423172152) (lf 1351717) (lf 1351717)) (lf 119311441764553) (lf 3277119) (lf 9150593965840568942644)) (node (node (lf 3959857203) (lf 972874282441244704) (lf 3959857203) (lf 3959857203)) (lf 1603336999258325028) (lf 3178881) (lf 981894678385999944))) (node (node (node (lf 13221568645) (lf 1026940570264436826) (lf 13221568645) (lf 13221568645)) (lf 55531042086981) (lf 2023635) (lf 116561655005256)) (node (node (lf 1252047979033059346) (lf 1130525562327777302) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 12396644405983100600336) (lf 3227913) (lf 954857687458938924)) (node (node (lf 1324114369164140578) (lf 138004682096710) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 16711885001) (lf 3342673) (lf 8412634131997808754742)) (node (node (lf 1499191) (lf 972870984980430890) (lf 1499191) (lf 1499191)) (lf 130857387704486) (lf 9150359765465805717532) (lf 8265096220299510841420))) (node (node (node (lf 614411) (lf 1080987063388291168) (lf 614411) (lf 614411)) (lf 8412670172896167501956) (lf 8523800663) (lf 123159664394326)) (node (node (lf 118759605059720) (lf 138004682096672) (lf 118759605059720) (lf 118759605059720)) (lf 14698569875) (lf 3244321) (lf 94566456573996)) (node (node (lf 97318390292621) (lf 6272559594774731063308) (lf 97318390292621) (lf 97318390292621)) (lf 69825364451415) (lf 3391845) (lf 100064014712886)) (node (node (lf 1515703) (lf 8191327257303536304202) (lf 1515703) (lf 1515703)) (lf 1630363545429098538) (lf 9150503880653881835548) (lf 9150611993433217990732))) (node (node (node (lf 3288473613) (lf 137997836353544) (lf 3288473613) (lf 3288473613)) (lf 7047028745) (lf 136905708437720) (lf 131956831289446)) (node (node (lf 1279039888305586188) (lf 1103489672254357546) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 103367511405016791359471638) (lf 3260721) (lf 8486421107193269551156)) (node (node (lf 1564843) (lf 1071933684510949388) (lf 1564843) (lf 1564843)) (lf 1843422) (lf 3359091) (lf 9150666026733141884986)) (node (lf 12685107373) (lf 69826438324303) (lf 85770363551772) (lf 8412724220483030745172)))) (node (node (node (node (lf 1597587) (lf 1008923972731666518) (lf 1597587) (lf 1597587)) (lf 1597507) (lf 974899) (lf 126456051843126)) (node (node (lf 10537312403) (lf 134699570495500) (lf 10537312403) (lf 10537312403)) (lf 129756131000460) (lf 991345) (lf 837764095804915756)) (node (node (lf 99517413499013) (lf 1130514569895690302) (lf 99517413499013) (lf 99517413499013)) (lf 136904298930391) (lf 3227975) (lf 1026919679543509044)) (node (node (lf 12550856883) (lf 6979895328) (lf 12550856883) (lf 12550856883)) (lf 1099008066820260036) (lf 126452293746699) (lf 9150593976835685220424))) (node (node (node (lf 11074183301) (lf 1080983764853407834) (lf 11074183301) (lf 11074183301)) (lf 117111747322053) (lf 2056371) (lf 131954818023496)) (node (node (lf 117659959222418) (lf 1130496975293464602) (lf 117659959222418) (lf 117659959222418)) (lf 5839167571) (lf 3244303) (lf 8486484153190006341676)) (node (node (lf 58827831877675) (lf 1130534361910591562) (lf 58827831877675) (lf 58827831877675)) (lf 1558297154224209946) (lf 3473749) (lf 9150539923744552026166)) (node (node (lf 93696104730989123407855638) (lf 1071953475719970864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 62129454243941) (lf 8412526031313100505116) (lf 9150548943038434689100))) (node (node (node (lf 42334217805837) (lf 1080987064327864416) (lf 42334217805837) (lf 42334217805837)) (lf 12027736550504854519879) (lf 7986667575) (lf 136354072559706)) (node (node (lf 50031738724379) (lf 1103500666968145956) (lf 50031738724379) (lf 50031738724379)) (lf 1531270608053633044) (lf 3162407) (lf 8264961099116549947444)) (node (node (lf 130304007577741) (lf 7453151215494289850380) (lf 130304007577741) (lf 130304007577741)) (lf 15034212566) (lf 3539301) (lf 954865384040333370)) (node (lf 16711622837) (lf 16175177901) (lf 954848891365916700) (lf 112158642618444))) (node (node (node (lf 139273) (lf 1103475376321282056) (lf 139273) (lf 139273)) (lf 118760746287240) (lf 2056411) (lf 16643981418)) (node (node (lf 846763051944411276) (lf 1103500667370799146) (lf 846763051944411276) (lf 846763051944411276)) (lf 1777753) (lf 3391797) (lf 8412670159695316156468)) (node (node (lf 1958079) (lf 765693307493105684) (lf 1958079) (lf 1958079)) (lf 6778806339) (lf 3539315) (lf 8486421118188385828936)) (node (lf 1548445) (lf 16108085478) (lf 123156845821996) (lf 1008922873220038740))))) (node (node (node (node (node (lf 548869) (lf 1117009263874359380) (lf 548869) (lf 548869)) (lf 1432213954964701238) (lf 7584210993) (lf 11543756844)) (node (node (lf 1543675923) (lf 1130511267736879112) (lf 1543675923) (lf 1543675923)) (lf 13691871426) (lf 2007229) (lf 7379508371979579588652)) (node (node (lf 158336117121040) (lf 1130507971886301232) (lf 158336117121040) (lf 158336117121040)) (lf 66526963769431) (lf 3359031) (lf 963869284760207412)) (node (node (lf 167133284016144) (lf 765694407004733462) (lf 167133284016144) (lf 167133284016144)) (lf 15504007363) (lf 3473785) (lf 954873079279550536))) (node (node (node (lf 2483101701) (lf 1080981566769725526) (lf 2483101701) (lf 2483101701)) (lf 14161584323) (lf 2023669) (lf 119859250413626)) (node (node (lf 14295408773) (lf 134700107087892) (lf 14295408773) (lf 14295408773)) (lf 5302214727) (lf 3195139) (lf 8265060173910305767468)) (node (node (lf 1026919682161262724) (lf 134703328591940) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123709622493385) (lf 3375437) (lf 1116991672091082804)) (node (node (lf 1387139475112869908) (lf 8191237164420267802660) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 61029942616135) (lf 123155772080156) (lf 1035937872572366920))) (node (node (node (lf 1188989885118226436) (lf 8486529217773582450784) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 125907840311429) (lf 2040053) (lf 136353133035596)) (node (node (lf 12416360585) (lf 1130514567479771162) (lf 12416360585) (lf 12416360585)) (lf 14430150867) (lf 3277079) (lf 9150593961442522431532)) (node (node (lf 26941055131685) (lf 138004682096744) (lf 26941055131685) (lf 26941055131685)) (lf 1126021967331803290) (lf 3391835) (lf 981884782781349942)) (node (node (lf 9076626847213796245654) (lf 8781650074967428808752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642341) (lf 819740902544556060) (lf 8486511192379956658252))) (node (node (node (lf 112711552966797) (lf 1117018060370149476) (lf 112711552966797) (lf 112711552966797)) (lf 40136939708425) (lf 16577781943) (lf 131956428636256)) (node (node (lf 102265051635858) (lf 1130507971215212582) (lf 102265051635858) (lf 102265051635858)) (lf 1098995421161226388) (lf 3375405) (lf 7822320306140008218676)) (node (node (lf 8707709974640019669132) (lf 8191093036038052151308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 794719) (lf 3441003) (lf 1008908579568877626)) (node (lf 1414162721943142426) (lf 1957999) (lf 9150593952646429409308) (lf 963886875604074580)))) (node (node (node (node (lf 548883) (lf 1117009264277127252) (lf 548883) (lf 548883)) (lf 1564859) (lf 16175186156) (lf 12080463924)) (node (node (lf 14161191059) (lf 134699302060040) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 8523735103) (lf 8412526040109193527340)) (node (node (lf 11476967587) (lf 1130525564072607792) (lf 11476967587) (lf 11476967587)) (lf 66526426865737) (lf 3506491) (lf 8412724202890844700724)) (node (node (lf 16174686381) (lf 972859989864153110) (lf 16174686381) (lf 16174686381)) (lf 57731139018789) (lf 3416479) (lf 963880278534307912))) (node (node (node (lf 9463472261) (lf 8855446081551400173658) (lf 9463472261) (lf 9463472261)) (lf 46734412161093) (lf 2007219) (lf 136351925076026)) (node (node (lf 1237015) (lf 1130507970141470742) (lf 1237015) (lf 1237015)) (lf 7449862223) (lf 3350935) (lf 918828890439909420)) (node (node (lf 161631833481250) (lf 138003205521478) (lf 161631833481250) (lf 161631833481250)) (lf 136904298930377) (lf 3539277) (lf 7527172402059630149686)) (node (node (lf 9002857885867424759956) (lf 93465468256298) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 108203214755541699262988326) (lf 10470015004) (lf 9150666034429723279432))) (node (node (node (lf 106507) (lf 1026943868799320160) (lf 106507) (lf 106507)) (lf 8412634141899923931268) (lf 8523817079) (lf 125358553464916)) (node (node (lf 101165137297544) (lf 138000118136864) (lf 101165137297544) (lf 101165137297544)) (lf 14698602707) (lf 3522845) (lf 1026915281496997932)) (node (node (lf 1351104630041640972) (lf 882780300735184904) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 69825498701915) (lf 3318163) (lf 1026920779055136822)) (node (node (lf 66524279136309) (lf 118754235842630) (lf 66524279136309) (lf 66524279136309)) (lf 108807751488355205487820872) (lf 7896125283639350624284) (lf 1008918475173527628))) (node (node (node (lf 918828892453707908) (lf 1117024657439916144) (lf 918828892453707908) (lf 918828892453707908)) (lf 57729259986953) (lf 8121032793) (lf 131956697071716)) (node (node (lf 15944730714125) (lf 1130534359494672422) (lf 15944730714125) (lf 15944730714125)) (lf 48934106488855) (lf 3178801) (lf 7822338320538517733428)) (node (node (lf 1564849) (lf 8191237151226128269324) (lf 1564849) (lf 1564849)) (lf 794657) (lf 3285391) (lf 1080966172667363386)) (node (lf 9224227824150619963546) (lf 69826572574823) (lf 1035913683316555804) (lf 8265123246295321624660)))) (node (node (node (node (lf 1335429) (lf 1008923971389489238) (lf 1335429) (lf 1335429)) (lf 12752224432) (lf 16175169712) (lf 117659958689846)) (node (node (lf 14161240211) (lf 1103472078054785036) (lf 14161240211) (lf 14161240211)) (lf 130305886871693) (lf 1040505) (lf 8264961094718503436332)) (node (node (lf 55528894341157) (lf 134702523285560) (lf 55528894341157) (lf 55528894341157)) (lf 136903762043093) (lf 3350935) (lf 1008905281033994292)) (node (node (lf 12282405043) (lf 1071953475719790624) (lf 12282405043) (lf 12282405043)) (lf 1603338648727093284) (lf 15435874315) (lf 8412724213885960978504))) (node (node (node (lf 10000375941) (lf 1035947768177016922) (lf 10000375941) (lf 10000375941)) (lf 125907571876035) (lf 2023603) (lf 123158724870216)) (node (node (lf 1252047979033059346) (lf 1130534358420930582) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 12396716463577138528272) (lf 3195149) (lf 8412679162496524402732)) (node (node (lf 127005875298467) (lf 1130525565817438282) (lf 127005875298467) (lf 127005875298467)) (lf 52232909840411) (lf 3375445) (lf 9150503894947532996662)) (node (node (lf 31339772698647) (lf 8781623050071129653290) (lf 31339772698647) (lf 31339772698647)) (lf 135255434215590) (lf 774704906270769180) (lf 9150539935839179931724))) (node (node (node (lf 1155085) (lf 1117015860944126048) (lf 1155085) (lf 1155085)) (lf 56630687899719) (lf 8523800631) (lf 136353804124246)) (node (node (lf 118759605043336) (lf 1130494776941264932) (lf 118759605043336) (lf 118759605043336)) (lf 48933972369477) (lf 3277089) (lf 9150666019036560490540)) (node (node (lf 95119232770189) (lf 6493920523659648335884) (lf 95119232770189) (lf 95119232770189)) (lf 123710025195735) (lf 3424613) (lf 1080963974583681078)) (node (node (lf 16711622839) (lf 972888577166475338) (lf 16711622839) (lf 16711622839)) (lf 1630361895557480490) (lf 918820094346887196) (lf 1026932873683042380))) (node (node (node (lf 139277) (lf 1103472077786349576) (lf 139277) (lf 139277)) (lf 119310502109321) (lf 136905708437688) (lf 136354877866086)) (node (node (lf 86322065875085) (lf 134701583482922) (lf 86322065875085) (lf 86322065875085)) (lf 122610110881943) (lf 3309873) (lf 9150503893848021368884)) (node (node (lf 1958059) (lf 7231862348601457147924) (lf 1958059) (lf 1958059)) (lf 1843416) (lf 3424627) (lf 1080966173606936634)) (node (lf 12685107357) (lf 69826438291535) (lf 1080949680932519964) (lf 1008922871877861460)))) (node (node (node (node (lf 1597603) (lf 1026938371241181270) (lf 1597603) (lf 1597603)) (lf 4765294659) (lf 811091) (lf 136351656640566)) (node (node (lf 14295408787) (lf 1130534357749841932) (lf 14295408787) (lf 14295408787)) (lf 647243) (lf 991329) (lf 837764097147093036)) (node (node (lf 125905692565637) (lf 1130525565012131902) (lf 125905692565637) (lf 125905692565637)) (lf 15101272279) (lf 3260743) (lf 1116991671688314932)) (node (node (lf 12282388643) (lf 972888576092618784) (lf 12282388643) (lf 12282388643)) (lf 1099008066820260004) (lf 94568469331996) (lf 1008916276150272072))) (node (node (node (lf 13221666949) (lf 119855224012890) (lf 13221666949) (lf 13221666949)) (lf 125907840344261) (lf 1859795) (lf 136352864600136)) (node (node (lf 10134659209) (lf 1130500273828397082) (lf 10134659209) (lf 10134659209)) (lf 6107603027) (lf 3260687) (lf 981879285223211052)) (node (node (lf 58827831861283) (lf 134704670769240) (lf 58827831861283) (lf 58827831861283)) (lf 1558295504352788506) (lf 3490133) (lf 954863185017077814)) (node (node (lf 135802102669479) (lf 909823888732012592) (lf 135802102669479) (lf 135802102669479)) (lf 66527500755045) (lf 8486313007608072929308) (lf 963882478899740748))) (node (node (node (lf 80999653353768227677749252) (lf 1117015861346893920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12027736550504854511682) (lf 16712130791) (lf 14630764634)) (node (node (lf 10404369013426299748362) (lf 1103503965503078436) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 1531272257522401300) (lf 3227943) (lf 9150404814656219037748)) (node (node (lf 103915460010125) (lf 7969660049559096819724) (lf 103915460010125) (lf 103915460010125)) (lf 14967062742) (lf 3457383) (lf 8265123232001670463546)) (node (lf 2039993) (lf 15906676941) (lf 8412724189696705167388) (lf 9150666036628746534988))) (node (node (node (lf 3288604689) (lf 1130496974085505032) (lf 3288604689) (lf 3288604689)) (lf 1663051) (lf 2056379) (lf 1032298)) (node (node (lf 103364630315148) (lf 1130522265135022122) (lf 103364630315148) (lf 103364630315148)) (lf 53332287348821) (lf 3424565) (lf 954862084163272756)) (node (node (lf 1450033) (lf 792714905257377812) (lf 1450033) (lf 1450033)) (lf 7181492323) (lf 3252619) (lf 9150503904843137646664)) (node (lf 12685058221) (lf 1974385) (lf 126455380754476) (lf 9150611997831264501844))))) (node (node (node (node (node (lf 155659) (lf 116556689129556) (lf 155659) (lf 155659)) (lf 174830805049402) (lf 925801) (lf 123157382692916)) (node (node (lf 1812127763) (lf 137997836664840) (lf 1812127763) (lf 1812127763)) (lf 14631403723) (lf 1941693) (lf 7527082324569524437036)) (node (node (lf 2617548835) (lf 138000521019440) (lf 2617548835) (lf 2617548835)) (lf 66526426882121) (lf 3359035) (lf 8265123228703135580212)) (node (node (lf 1450157) (lf 792716004769005590) (lf 1450157) (lf 1450157)) (lf 15504007331) (lf 3539321) (lf 9150539933640156676168))) (node (node (node (lf 4630585349) (lf 1117010363788755030) (lf 4630585349) (lf 4630585349)) (lf 14161633475) (lf 2056437) (lf 123157785346106)) (node (node (lf 14295670933) (lf 1103503964429336596) (lf 14295670933) (lf 14295670933)) (lf 7449731147) (lf 3252619) (lf 8412634126500250615852)) (node (node (lf 8412526040113556504708) (lf 138001863475268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15101272277) (lf 3440973) (lf 8486340043499488362550)) (node (node (lf 1387137825643986964) (lf 882795693897973796) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61029942616103) (lf 125354795368476) (lf 1035937873914544200))) (node (node (node (lf 1188989885118226436) (lf 1026943867457142880) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 125908377182341) (lf 2007269) (lf 13691240524)) (node (node (lf 14563844233) (lf 1130525562596212762) (lf 14563844233) (lf 14563844233)) (lf 14698586323) (lf 3326231) (lf 1008900882987483180)) (node (node (lf 26941055131661) (lf 5460866824533992112136) (lf 26941055131661) (lf 26941055131661)) (lf 1126020317460381850) (lf 3440987) (lf 8412724203990356328502)) (node (node (lf 9076653869361651826838) (lf 882806686732550200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129454227529) (lf 837755301054070812) (lf 1008918473831350348))) (node (node (node (lf 94568470126724) (lf 1117024657037197418) (lf 94568470126724) (lf 94568470126724)) (lf 5973286983) (lf 16577650871) (lf 136354475212896)) (node (node (lf 119857237680274) (lf 137999849930790) (lf 119857237680274) (lf 119857237680274)) (lf 1098997070629994644) (lf 3440941) (lf 8412616116499787612212)) (node (node (lf 8707709976289488437388) (lf 765688907164893196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510338081) (lf 3457387) (lf 1035930175990972474)) (node (lf 105015911211163) (lf 62129856929895) (lf 1008892086894460956) (lf 8855401042256591503444)))) (node (node (node (node (lf 548899) (lf 8265123247394833252438) (lf 548899) (lf 548899)) (lf 12819308721) (lf 132507124990128) (lf 136351522422836)) (node (node (lf 10403111059) (lf 137997836943368) (lf 10403111059) (lf 10403111059)) (lf 1495237412451287052) (lf 8523604031) (lf 8486313016404165951532)) (node (node (lf 12013887651) (lf 134701986414640) (lf 12013887651) (lf 12013887651)) (lf 66526963769417) (lf 3522875) (lf 1008905279691817012)) (node (node (lf 1466419) (lf 1071939182069088278) (lf 1466419) (lf 1466419)) (lf 1603338648727339076) (lf 3383707) (lf 9150548940839411433544))) (node (node (node (lf 10000343173) (lf 9150593986731289870426) (lf 10000343173) (lf 10000343173)) (lf 55530505183301) (lf 2056439) (lf 12483280954)) (node (node (lf 152835740327954) (lf 137998776188950) (lf 152835740327954) (lf 152835740327954)) (lf 7583948873) (lf 3383707) (lf 8265096202707324796972)) (node (node (lf 161635054706722) (lf 138003608223814) (lf 161635054706722) (lf 161635054706722)) (lf 15101272265) (lf 3178833) (lf 900819989488533558)) (node (node (lf 9002857884217955877012) (lf 7969903260431649685546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135255904018658) (lf 8412490002516081475612) (lf 1080973870188331080))) (node (node (node (lf 221195) (lf 9150621011627589025888) (lf 221195) (lf 221195)) (lf 8412670170696942895236) (lf 8121147479) (lf 136353669906516)) (node (node (lf 118757323341960) (lf 16844898336) (lf 118757323341960) (lf 118757323341960)) (lf 14430134419) (lf 3178785) (lf 9150620983040286703660)) (node (node (lf 1351106279510409228) (lf 666609712812425228) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 69825498701911) (lf 3514795) (lf 1035927976967716918)) (node (node (lf 12416639157) (lf 1071975465952673862) (lf 12416639157) (lf 12416639157)) (lf 61030076604459) (lf 8265060165114212745244) (lf 8486529206778466173004))) (node (node (node (lf 148439304372234) (lf 1130480481410842632) (lf 148439304372234) (lf 148439304372234)) (lf 4899512329) (lf 8121032761) (lf 136354743648356)) (node (node (lf 1279039888305635348) (lf 1130500274902138922) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 52232641372183) (lf 3211569) (lf 8265060178308352278580)) (node (node (lf 1958065) (lf 882782499758440460) (lf 1958065) (lf 1958065)) (lf 15101313240) (lf 3309935) (lf 1116994970223198266)) (node (lf 9224218816401005428890) (lf 69826438324327) (lf 1035913684658733084) (lf 9150566961834990714964)))) (node (node (node (node (lf 1597573) (lf 8855446079352376918102) (lf 1597573) (lf 1597573)) (lf 12752191664) (lf 974947) (lf 123157516910646)) (node (node (lf 1220629) (lf 1130494775330652172) (lf 1220629) (lf 1220629)) (lf 129756131049668) (lf 1040497) (lf 9150404810258172526636)) (node (node (lf 99517413499043) (lf 1130511271360757822) (lf 99517413499043) (lf 99517413499043)) (lf 14564384981) (lf 3547567) (lf 8486529193584326639668)) (node (node (lf 12550840499) (lf 107759119400992) (lf 12550840499) (lf 12550840499)) (lf 125909316706469) (lf 94566456066059) (lf 1008916274808094792))) (node (node (node (lf 11074117765) (lf 8855473103149164445786) (lf 11074117765) (lf 11074117765)) (lf 125907840311491) (lf 2056419) (lf 125357748158536)) (node (node (lf 12282159251) (lf 1130493676758532122) (lf 12282159251) (lf 12282159251)) (lf 12396716473472877395984) (lf 3162383) (lf 963864886713696300)) (node (node (lf 126456052375714) (lf 134703731245130) (lf 126456052375714) (lf 126456052375714)) (lf 1558297154224275530) (lf 3391829) (lf 918834387998048310)) (node (node (lf 34638307581975) (lf 882802290967740464) (lf 34638307581975) (lf 34638307581975)) (lf 135255904018598) (lf 7527082315773431414812) (lf 954875279644983372))) (node (node (node (lf 42333143965709) (lf 123153758896224) (lf 42333143965709) (lf 42333143965709)) (lf 12027664488512367419458) (lf 7986798679) (lf 14362329174)) (node (node (lf 1269787) (lf 1103489671851704356) (lf 1269787) (lf 1269787)) (lf 1531272257522516036) (lf 3293473) (lf 1080958477025542188)) (node (node (lf 103915728511141) (lf 7231790286609372577804) (lf 103915728511141) (lf 103915728511141)) (lf 123160269373654) (lf 3457381) (lf 918836587021303866)) (node (node (lf 16711622839) (lf 8781623067663315697738) (lf 16711622839) (lf 16711622839)) (lf 16175177957) (lf 8265096193911231774748) (lf 9150621000632472748108))) (node (node (node (lf 2214731785) (lf 1130493675550572552) (lf 2214731785) (lf 2214731785)) (lf 14497161412) (lf 1121531563521802424) (lf 15436071014)) (node (node (lf 103364630364308) (lf 138000118366250) (lf 103364630364308) (lf 103364630364308)) (lf 1108007568621101266) (lf 3326257) (lf 918833288486420532)) (node (node (lf 1564839) (lf 738671707447132180) (lf 1564839) (lf 1564839)) (lf 6913040483) (lf 3473779) (lf 1116994970625966138)) (node (lf 1548469) (lf 13503521126143666995278) (lf 1116978477951549468) (lf 8855446078252865290324)))) (node (node (node (node (lf 106663500726404) (lf 1080981565830152278) (lf 106663500726404) (lf 106663500726404)) (lf 5033730115) (lf 811059) (lf 12214845494)) (node (node (lf 10537312389) (lf 1130493676355878932) (lf 10537312389) (lf 10537312389)) (lf 647239) (lf 925793) (lf 7527172396562072010796)) (node (node (lf 810742502000967812) (lf 1130534361105285182) (lf 810742502000967812) (lf 810742502000967812)) (lf 136903762043081) (lf 3293511) (lf 98964503085108)) (node (node (lf 12282388627) (lf 118754235842592) (lf 12282388627) (lf 12282388627)) (lf 9003074083391570215076) (lf 98966515908636) (lf 1026930673317609544))) (node (node (node (lf 13221798021) (lf 9150666044325327929434) (lf 13221798021) (lf 13221798021)) (lf 125908377215173) (lf 1859763) (lf 13422805064)) (node (node (lf 12416376981) (lf 1130507970409906202) (lf 12416376981) (lf 12416376981)) (lf 6107619411) (lf 3293455) (lf 8412724198492798189612)) (node (node (lf 10994736873683535806474) (lf 1103512765085892696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 122610245001371) (lf 3539285) (lf 8265105215404137693238)) (node (node (lf 7010591510958326464662) (lf 8781560002974881234992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731273498697) (lf 9150395794262824747036) (lf 8265123241897275113548))) (node (node (node (lf 95118293049477) (lf 1117018059967381604) (lf 95118293049477) (lf 95118293049477)) (lf 1646665) (lf 16712130775) (lf 125359358771296)) (node (node (lf 120407060603027) (lf 134701181108260) (lf 120407060603027) (lf 120407060603027)) (lf 1098997070630109380) (lf 3260711) (lf 819754096684089396)) (node (node (lf 130303739076749) (lf 666609717644263436) (lf 130303739076749) (lf 130303739076749)) (lf 1843297) (lf 3228009) (lf 8486484160886587736122)) (node (lf 1531963) (lf 15906676909) (lf 8486511165991677591580) (lf 1080976069211586636))) (node (node (node (lf 270353) (lf 1130500272620437512) (lf 270353) (lf 270353)) (lf 58829979623499) (lf 2056429) (lf 136355548954736)) (node (node (lf 158331889221648) (lf 1130525563669954602) (lf 158331889221648) (lf 158331889221648)) (lf 48934106603593) (lf 3473717) (lf 9150539922645040398388)) (node (node (lf 167129056116752) (lf 828743699994705940) (lf 167129056116752) (lf 167129056116752)) (lf 15504023779) (lf 3375481) (lf 918844283602698312)) (node (lf 12685058205) (lf 7584211049) (lf 11543593004) (lf 1026937271729553492))))) (node (node (node (node (node (lf 548875) (lf 9150666041026793046100) (lf 548875) (lf 548875)) (lf 174830805049398) (lf 7584161841) (lf 125356405981236)) (node (node (lf 10403094675) (lf 1130514566271811592) (lf 10403094675) (lf 10403094675)) (lf 119860459299010) (lf 137455329968316) (lf 7822230229749414133804)) (node (node (lf 2886000675) (lf 1130514568956166192) (lf 2886000675) (lf 2886000675)) (lf 53332287332425) (lf 3391803) (lf 9150566944242804670516)) (node (node (lf 16174686381) (lf 8781442895090918227990) (lf 16174686381) (lf 16174686381)) (lf 1876069) (lf 3187075) (lf 954873080621727816))) (node (node (node (lf 2483134469) (lf 8412724223781565628506) (lf 2483134469) (lf 2483134469)) (lf 15235375299) (lf 2007267) (lf 126456320278586)) (node (node (lf 117110136348821) (lf 1130534358286712852) (lf 117110136348821) (lf 117110136348821)) (lf 6375989319) (lf 3285391) (lf 8486421102795223040044)) (node (node (lf 1026919682631049348) (lf 1130534361507938372) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14564368585) (lf 3457357) (lf 837769593363054646)) (node (node (lf 1387139475112755220) (lf 8191264186018032074788) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 57731273252903) (lf 126454307012636) (lf 1117002666804592712))) (node (node (node (lf 145140366835721) (lf 8855464099248444571744) (lf 145140366835721) (lf 145140366835721)) (lf 8412670172896167502018) (lf 2007253) (lf 117661971955796)) (node (node (lf 14564139157) (lf 1130534358689366042) (lf 14564139157) (lf 14564139157)) (lf 14295916739) (lf 3195163) (lf 8486529189186280128556)) (node (node (lf 24741897609229) (lf 7231952413996934955016) (lf 24741897609229) (lf 24741897609229)) (lf 1826911) (lf 3473755) (lf 8855446061760190873654)) (node (node (lf 9076653868811560468630) (lf 972888576092618822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500738633) (lf 7527172387765978988572) (lf 8855446073854818779212))) (node (node (node (lf 112160656171140) (lf 131949851967594) (lf 112160656171140) (lf 112160656171140)) (lf 7047028807) (lf 2039929) (lf 15033417824)) (node (node (lf 119859250946194) (lf 1130514568285077542) (lf 119859250946194) (lf 119859250946194)) (lf 1761367) (lf 3457325) (lf 9150485879449511854132)) (node (node (lf 1450155) (lf 8191147079233580695564) (lf 1450155) (lf 1450155)) (lf 6510338081) (lf 3506539) (lf 8855473085556978401338)) (node (lf 9224227824150620029098) (lf 69826572574827) (lf 9150611967044938924060) (lf 9150548947436481200212)))) (node (node (node (node (lf 9518817198302440800260) (lf 981902374967394390) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 12685090993) (lf 132507124990128) (lf 12080627764)) (node (node (lf 12013723795) (lf 1130534357481406472) (lf 12013723795) (lf 12013723795)) (lf 130305886871749) (lf 69826438225983) (lf 9150395803058917769260)) (node (node (lf 15235113123) (lf 1130534360165761072) (lf 15235113123) (lf 15235113123)) (lf 123709622509781) (lf 3211583) (lf 8855446060660679245876)) (node (node (lf 3691421747) (lf 96761721258016) (lf 3691421747) (lf 3691421747)) (lf 1603338648727339044) (lf 3441023) (lf 963880279876485192))) (node (node (node (lf 11074084997) (lf 1008926171754922074) (lf 11074084997) (lf 11074084997)) (lf 55531042054213) (lf 2023651) (lf 112163608428616)) (node (node (lf 152837887811602) (lf 1130514567211335702) (lf 152837887811602) (lf 152837887811602)) (lf 6510190665) (lf 3178761) (lf 9150539918246993887276)) (node (node (lf 161635054829607) (lf 16442523718) (lf 161635054829607) (lf 161635054829607)) (lf 16711950553) (lf 3244369) (lf 8265060179407863906358)) (node (node (lf 9002857885867424645268) (lf 909820590197129258) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108016365720846502) (lf 8486276978811053899804) (lf 1117002667207360584))) (node (node (node (lf 352267) (lf 1035951068054077536) (lf 352267) (lf 352267)) (lf 8412670172895966150788) (lf 8121147447) (lf 14228111444)) (node (node (lf 118759605059732) (lf 138002265882656) (lf 118759605059732) (lf 118759605059732)) (lf 14698569923) (lf 3211553) (lf 1116987273641803820)) (node (node (lf 97318390292645) (lf 6124985642184786214924) (lf 97318390292645) (lf 97318390292645)) (lf 52232909938767) (lf 3375461) (lf 1035927978309894198)) (node (node (lf 12416639157) (lf 130849266532422) (lf 12416639157) (lf 12416639157)) (lf 1630363545429098570) (lf 8412634117704157593628) (lf 1026932872340865100))) (node (node (node (lf 2214731789) (lf 1130484879457419272) (lf 2214731789) (lf 2214731789)) (lf 5973286921) (lf 13872496543862660726840) (lf 15301853284)) (node (node (lf 1279038238836817932) (lf 1130507971483648042) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 103367511432038939215151174) (lf 3244337) (lf 8412634130898297126964)) (node (node (lf 1400999) (lf 972854492306014220) (lf 1400999) (lf 1400999)) (lf 15101313240) (lf 3482023) (lf 102263037968442)) (node (lf 1548475) (lf 61030076833871) (lf 1116978477548781596) (lf 981901275455766612)))) (node (node (node (node (lf 1335443) (lf 9150593984532266614870) (lf 1335443) (lf 1335443)) (lf 12617973936) (lf 974931) (lf 125356540198966)) (node (node (lf 46732801187861) (lf 1103503963892465676) (lf 46732801187861) (lf 46732801187861)) (lf 129756131049612) (lf 1040481) (lf 819749698637578284)) (node (node (lf 125905692565667) (lf 138001460543550) (lf 125905692565667) (lf 125905692565667)) (lf 123709622509769) (lf 3162439) (lf 9150611980239078457396)) (node (node (lf 12148170915) (lf 118753161953312) (lf 12148170915) (lf 12148170915)) (lf 130307497435301) (lf 125352782102539) (lf 8855446071655795523656))) (node (node (node (lf 13221601413) (lf 1035947769519194202) (lf 13221601413) (lf 13221601413)) (lf 125908377182403) (lf 2056403) (lf 126457259802696)) (node (node (lf 14429905047) (lf 1130494776270176282) (lf 14429905047) (lf 14429905047)) (lf 1728595) (lf 3211535) (lf 8265123224305089069100)) (node (node (lf 1400875) (lf 138002266128458) (lf 1400875) (lf 1400875)) (lf 1558297154224275482) (lf 3424597) (lf 8265096208204882935862)) (node (node (lf 93696104730989123407855654) (lf 96764003139632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1108016365720846502) (lf 7822230220953321111580) (lf 8412679180088710447180))) (node (node (node (lf 42333143932933) (lf 9150666047623862812768) (lf 42333143932933) (lf 42333143932933)) (lf 12027736546106405347394) (lf 7986798647) (lf 123159932829786)) (node (node (lf 50029725442067) (lf 134701180829732) (lf 50029725442067) (lf 50029725442067)) (lf 1531272257522515988) (lf 3326241) (lf 1116987274044571692)) (node (node (lf 97318390243469) (lf 666609715362562060) (lf 97318390243469) (lf 97318390243469)) (lf 15034212570) (lf 3506533) (lf 9150539925943575281722)) (node (node (lf 1515701) (lf 1071975465952804952) (lf 1515701) (lf 1515701)) (lf 16175177933) (lf 9150539909450900865052) (lf 1117004865827848268))) (node (node (node (lf 3288473609) (lf 1130494775062216712) (lf 3288473609) (lf 3288473609)) (lf 13490487432) (lf 136905573990584) (lf 16107044970)) (node (node (lf 103364630364300) (lf 1130514568553513002) (lf 103364630364300) (lf 103364630364300)) (lf 1108004270019068054) (lf 3375413) (lf 8265096207105371308084)) (node (node (lf 1958055) (lf 8191093040436098662420) (lf 1958055) (lf 1958055)) (lf 7181475939) (lf 3506547) (lf 8265060189303468556360)) (node (lf 1548461) (lf 16175194343) (lf 98967589650476) (lf 9150593983432754987092)))) (node (node (node (node (lf 872488965) (lf 1117010363385987158) (lf 872488965) (lf 872488965)) (lf 5033746499) (lf 679987) (lf 109963645616186)) (node (node (lf 12147990677) (lf 1130496974890811412) (lf 12147990677) (lf 12147990677)) (lf 778319) (lf 1729451534196801632) (lf 8412616112101741101100)) (node (node (lf 1026919682631049378) (lf 138001863196740) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14564384969) (lf 3342663) (lf 9150666023434607001652)) (node (node (lf 1482805) (lf 1071975465952673824) (lf 1482805) (lf 1482805)) (lf 1099008066820014244) (lf 100066027552796) (lf 9150611991234194735176))) (node (node (node (lf 1122313) (lf 1080983765792981082) (lf 1122313) (lf 1122313)) (lf 125907571875973) (lf 1728691) (lf 116561923440716)) (node (node (lf 12416376969) (lf 1130511268944838682) (lf 12416376969) (lf 12416376969)) (lf 6107586627) (lf 3326223) (lf 1008900881645305900)) (node (node (lf 102266125508770) (lf 138003608305758) (lf 102266125508770) (lf 102266125508770)) (lf 120410684874907) (lf 3359063) (lf 9150548930943806783542)) (node (node (lf 9076653869361651925158) (lf 972874283515314224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642343) (lf 810733703289798684) (lf 981896877409255500))) (node (node (node (lf 112710479093893) (lf 125352782151780) (lf 112710479093893) (lf 112710479093893)) (lf 4899528773) (lf 16712130743) (lf 126458870415456)) (node (node (lf 120409073885339) (lf 1130534359360454692) (lf 120409073885339) (lf 120409073885339)) (lf 1098997070630109332) (lf 3309863) (lf 837768495193604148)) (node (node (lf 8707709976289488486564) (lf 8781316788803793485836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510338137) (lf 3359083) (lf 8855419042361449857082)) (node (lf 34638576050203) (lf 15906480301) (lf 1008892085552283676) (lf 1117004866230616140))) (node (node (node (lf 401425) (lf 1130504670667014152) (lf 401425) (lf 401425)) (lf 99740291179273090748661770) (lf 2056381) (lf 16107159664)) (node (node (lf 158336117121052) (lf 138000118644778) (lf 158336117121052) (lf 158336117121052)) (lf 66526426882133) (lf 3506485) (lf 954862085505450036)) (node (node (lf 1369155862660481040) (lf 792716001010778134) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 15369789635) (lf 3408249) (lf 7896161336625625464904)) (node (lf 12684992669) (lf 62129856913457) (lf 131952938975276) (lf 1035944470984310868))))))
set_option maxRecDepth 524288 in
private def p15735 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17b41028a13009a11e42f9817102ce0a2448b88e3120608841d4807714fe24522f6c2ad123914461028479050a0a2414582190a2205bc2f64511840a11e4144801b08f617cc0b3813f00f2247c2168479040a10d41db828904420a14509804d00da12d42c384af1136123c23e847b0532103c031851101b21dbc3b483e50ee5226e4988927004a098c02245f3840a11e41448219050a0a2c2f6c89b11e914462f985f107ca17b2102c91f066624e4509804d00f201b425d856b0a2224cc47b8205123205d40b588e702fa241a499ca13009a01e403684b50b0e13ac49c8167120e24862018182840b0ccc1028938923f11e448f8933051224b41108921004a098c0268079112b0a7444a4933923e24cc0268079053605b40bb8173121623a453d88fc94e70a6c10f8a6184d2095a48fc17702da0ccc026847914e629f41428289051608641108a6107420fe41fd804d00f20a7c44d806d123e12d41368a818b0e14b41594a7f84c628f2530c04d00f20a7c44d8a6111c929f648388e700f20a7c53dc10700da286425a83a10b0e0fe42758a7894e705cc53988f494f30fec0c14a77828601c253ac3a1143129ce199847914e60a14144828b0432226e026807904d2226a539c17311ed000e0018042897f12fc0364a6b83be11ec5354a7185160ac2250c4250942231a537c3cd050129b61b289e294d70f34245876e94d309ac51e4a41948224c4151893894cf11f42094a65896a01b2531ca25117229860838a1894bf077c3ad4a5d86ca1d8a102c48f03be081250cca190259288621a842d08f60edc3b245ff8bfe01b2020c0230081011e510804694b7031c1b948df9202042c46f4a5980f201b252bc365056928be23f821294270aac509412f945e04ba2ffc4bb0ad61442278c06d09e2040a0a7c00f00da17fc251410b8216053a52ac10b02c1147e289851e82a700d40a9810b0239278e03682b513c612d20a7c47b029e04fa529c49b0f35162e505808701f5141e2c5850694a328cc2684a4f88f20dcc1aa4a4582ae291250bc4930e39234e2528868912b01b450b80428a87162c2a144bd897a01b2212c67b084a076c44a45358b1614d2212c67b084a22562498678884b19ec212842d08ea0cbc24b86608c4f06440d145fd83220782270c4930cf5136e24c8866896306440d044a7802e282a252c49b10a9128645c83cd118501c6250817900e112860bc84a087e7129c25d84dd00da0fcc09844a1855a04a421a842d076e17f209ec13d00da17fc270417d80da12e425284db096a12842758a3702fa0e84313867b07d6060a07ec57b096101c60ba807102e22382038c175055a0a8402788c900f601b425a84a1099a01c40be88950282050c469803501fa0192059c06d146202ca282c58d0a0929364738a4b875224a2259c5890965292645b83a91181286e2108a1b0a9d291e1f583e51075291601a8064945f28bc26d417f91ce221c51b807702fd290e23d876907ce1d92520c2a5055224a226cc21f147512ae28f806d095612fa254c4d909be128425484af0a3a28a251fc4b900d928f603684b50972128425284af0a3228a65148044947701b412b84b9147315ec28c4a37820e04b251ac21f04ad01c6027814500e205f2515ca2b00d928b6516806c946715ec2604a31898228be2bd84b8945b129c25d4a2b897a0604279c4a909e528a60018256944f0f344574a25809a013c45c4a2387da1a32510c06d142f285c257462788f604e431683ed0c4d17f62fe860307da17ea07ec0e901f90ab6156816b121d285603e88d0894f129c26180ac855b2854156847f08fa05ec0b8815e942b28841568157121e054c480804f02822852010c02100812886156816b143f11fc23e817102c128762c3851691370a7403684b509721284252852d0a320ac41a482548bff162425b44f1942e133205dc0bb01e90ab615684d388fe05ac10b42ad855a083448742ad82e224042ff814311be051444d803503ae2344269888f055a03a403242ad809e0ab2269c03508fe047403280170186282c07a42ad80f603f426684d109a6128425284a7096a12c4278806d008e0ab40c14a1b8b1a15c22b0c58b0ac1286626f806d095212f2093c47b08f2286208fc11f0026049a095c1070255286604680e682fb05f403684eb142f161c25a4a1580fe05f427584a1096a01b414e893094270a9c49845ff8bfe284630084930c0517fe23e842d084a250c239820d121e103420385fe941f005400d811c941b1b5c24a86d2941711ec504c47901cd15ce2b98504838702dc0e144f98b1613e2503c449032606aa0ecc1f3013e0762281c58d0a050766221819503b206aa502c44705860c5405082de8ae7163427b45418ae6108229bc5810a6d12b625685410669280e106841094030cbc1b9450b8a92153428549ff8a6627f62c6854093f7110c23849f9884215142c0857293ef0bbc299853f8b1a14fa27dc58109f527d615e833693e70bf44f8c2b905a927be0088019049127b60f4817103d905fe0bf89eb89b2161c27541ed88f607b24f4c1f7090d279e2b584c293cb102c0b6841288ef110c23b49e38b0e14b208ac115003927860ff84868aa3162c2a849df84fa0cea4eec43b08620ecc0bb83ac8fcb1f943fa82ff10291f9618183090fc9276e16382c9003927661a482bd0669) (q (ReplayFast.packedGroup 6 0x42c03a8425007e11ec09582ad01620aa415283ef07d20fc447a862d027205fa095c17900e9008603a81710042013c02888f6804310940858075025605c40bc80b1055a01b425a8587095e00841e6817d11cd04ae03a817102f213aa085c16b00e9041620182b2804b000c0b987690032088450588bf11762304512802504c601dc44a40db898e22ca058c90711da0f34487402188f211ec07380870042227a03aca2f0006109423c847b02da01d445e85ed01ce006405883cd05122462058c8df00eb05a4001847908f6036c03a828911820064073407581b605b42128479087210b423d84cd024e039c0e3808102ce04141ad82e7021601d41e688e7115e041c0da80b1098615ac26e8a4b026101d603a88f6821722cc48088eb036a12dc261856b09ba04aa082c16708f211ec0738081024e1094082807511ea24b447388af020e123c0da8729015a04e426186970ad6061c26e875307ca04c203ac47908f6039c0408127084a014415283cd11c222a40da80ad098615ac25d806d00ea232a082c47908f6039c04081271202250425b804f1426130c2b584bb14b1036e0b6800308f2036c1ad82e7020a0a2400c82191416231c45b8a490552096c28e854b09be059c0018a371171041623c80db06b60b9c1ab816d085a10dc0828127119904165208003118e22dc46184eb0752087c085825b116a1474082854b09be04b206dc42d02da10d41db800308f2036c14480190432088450588bf118e231452482630552123c12b85990a3215ec25c8a5881b705b4520842508f210e4216847b00f2036c09380e7038e02040b382b107e6013c03684b90af6146426088c9096e0bb451340db80f2290400188c7116e230c1d480da89d7000c25042b1885a10d41db88fd06920ac225bc8b3096e23aa266c0031181131e1e688a8896f06d405643f3885a10d41db894111fa23a4458804f0752041c0da83f30e9d0d2648083a911c10ac648088e11152123c0da874e840b287425740db80a212ac539404591c617b423c8435085a0edc48b83a91065000e03c800280130cb41b6400380060a74150893102f20a8414e8931040a11e423d891702e60ac42884003899a000c004804502ea19dc1564045808a133406d891702de000c23e8009081e1334102847908f624c447a840303be1d7a06dc045000611f4004840f099a081421a842d12620edc1a4404580061334482400982f205dc2668917000611f4209804d099a01b425b8589098e08141fc804503be036c0048a7511c9011626684eb02e6011413888fe89d7000c482434988060d22266c269009a011a022c04d00da12d42c384eb11c217cc022434988f220fc41c83ed10690ac60ef8622850311e423d81df091e1d82001c16902d6000a097c12f00d902162f688e308f210d4216847b07520edc419875d106e0f9c0b3883511de061c09c86b88007021400188e30502081423c835b06ae05b4173835d0bda245c23c8435085a09a446483a9076e145c41b88330b0e0f9c1a4426f8b121482001c003010b0a74150816d1261000e140847906b60b9c0b6804d00da12e42bd8519119212dc2c48521096a161c29684af06ae0d744728931010a22b4179892b04de0ac41458003050a24a2001c205009a000c53784cc919309a448142818502245c140820502da11e423d892d1262123c3b081df099b059c47a404580da12d42c384af008a000450c4281840a013423c8435085a0a74134816d076e0a0448d88e30bda0ea40368837106612d425c83e70b0e15ec2968519056a0d344814281853a0134036829d04d205b425c857b0a3212dc2c48521096a161c29684af040a11e42668281050a0a2414582190566291c530428184d20a74102804d0006298452683a9050223a446483e514ad13361b8820508f211ec4a088d1099a0d9452f490384aa096410c821f0ed2293449c48df82ce23ba466c31b05ed19de23e840f086a10b433b8904913701b451880ae840b11e4102835706b61dce18d83728ed70c5c1b9476988f20a2233bc403076e19c433b83ed0cfd1d9e23d8a430ecd021602680848be70e8453c83f88a230a7447a44cd896a161c257804111bd0d2629682b481670a7414d8928810b02140da80b2840b247c102892d0a2201e4266891b12820d24154804d020e0ea450c44cd80f201340ef8941125a0aa4266890b0be611f423d8403081e1dcc1f6876a8be729a449f44cd899a250449682a900da12d42c384af097215ec28c8169128224b415488e9075228a2288c91f040a250449682a9009a23f40b788e9075201e42668a3d12591336134892c880323a44a08435085a11ec49683b706970ea43b2434982ea23a2102c079123e284c0268511040a1da42f6806d097215ec28c84b50b0e14b4266840108f60d2c3b785f308f209a444d83e50691226e13484791199100602680d900da12d42c384cd113601b425a85870a5a12e42bd851908f209a42008349856a0acc1a4828b04aa086414348cd94c2096410c834914e20a1a2f9c8cd06e229721a5c34b0be6040c466489b91360d94466489b820223323b4c04d03be226c2478768913701e4509806d096a12e42c3857b0a5a14644988a130ed217ce13485f28ed311ec31645f388f20d441a582550562086414582868a2314442f9816f02ea23ba2f9c91f0a22) (ReplayFast.packedGroup 6 0xf943d443e787d60f9c3d1488f88c60df41d6488d8c6a0f261e4866c8c5f08c4117862e91130b141a0459b8b361694089859c8a3707fc28d488780fe101c4f14885806e0192441c2bb05a92206106841290ff0474176400f809e041c007487d88760b8a43dc63f0725146e1ec848689bb29dc0ad40058a3628e44f38a3f000a02ba217c37d06890ed627c81a687630ed421783b0801b044c1c94001801a000426e487787aa0c7243ac1f70316085a438c45f03a60aca437c3dd090d07160e281a08563117c158458183fe1602254c37d076504b6254812c90db07cc243483987e60f3a41bc39f09ed161e0f785868b0b09ec1e7438989ee123c1a48585071211ba41ac37706f61f32419c47b03de121a3b7c22f0be70ddc1c64417882e10642f94767845a0f1c1c64553845e154a3b2c37d06391d8621085568abf0d1418e803d0abd1d7e1cf83ce847f08cc11f801c8ebb00dc035475b86ee0e3c2aec55d0ab11d3e19884768e9b0ca415844a188b60aca1ccc4a107311ca6118872786ae1c9623882d48d730f5424344b98972040a33bc32305b9192e1c7863f87d213f2318c18f0345152623082f6861f0c3c2a4462386ee0e3a2f9c2d70bdb068c2f5c48f0a790cde1a383368a8311242a0432188ba0c841584599806e01a2087c64b0c7e08b4318410d821a043c22044bd809e12f22c8c49909261eb2165c2cb0a4d16361bb839087070e0c23184408b130aa41d182568b0f08240cc81e68b03018c07d457b86ea0e3a2bcc2b905f60b5a2bbc09f035515d605281d7035515c622f82b28adf0b1416e456d895e158a2b5c3d5082514a61c0811706890946294828c848f091c00a82508acb00dc148855f844209222aec48f0341156e1f7828c8aab0b1416f45538a6a15441c6841b05a915360eb81ae838311940e0454b87e60f4a2a4c2c305bd15060fa848689c70e7c271453b84820bb2298c465016e0702296c2f906d914a61cf85228a4f037c1a045218702007228ec32506d9146605082de8a1301b428445178802145604b80ee8a27122c0a54511818e03d2286c18b081d14060c881e289d70ddc1e944e985760cea273c0110239137e142828904420a6226ec257040a010a266c02b00cd065e08f81fd023e04840cb81aa8997151419a41a9832606a2264c1f90421083e1078486898f0f5c24344c3807a0922260c2b9038912ee22184868973294405741c5869213da060c15d018106f60de8433038912de23d89ec80b7012c02d427f80a209fa01fc443007d12d62c08540895f16042a944a38af61572250c58714c9127e28a850c891f1454280448b8a2a13a223ac515099511ce2a6854888e3153429d44218a9a14a2200c54d09910fce2b7856487e315bc2ad43ef8ade149a1f4c56f0aa90d262c68348873f16342af439d8a2614c21cdc54b0ad9003e2c4800e8733164424f43658af210821abc57708410d2e2ba8420869315c4210400f8946003a1a2c445073506b622481ac83d311ec0f442df888e0b7a1a0c47906810d0e23c8342866711e41a2431d888a0e62179c445073d0bb6222839c85cb111c17242e1888e0b8216ec44705b90b8e22382e2835711240d541af889206ba0d4c44903510ace22184728563110c23a41eb88f607aa0f3c47b03cd0ab622d89fa850300bc02440038006223a12dc0031111071e0018886836b000c44241878006220a0bfc00310fd05f6001887c82b7000c43d4131800621da097c00310e904ae0018870824f000c437410b800621b206dc003111903060ad8486817713f4036c56f09cd00fe18e845d08e1008623f821302d2008448c8167084a23bc1e6816d0bd900860b3802102da11fc1088085084a030c093806d11ce23dc01f8939126e041c02782a1074a2862036c05101b60a6c05d83cd114e2854041806c81772384465890111fe06d403e83a5025d01b602880db053601b425c857b098202b40da88e1079a23aa058c06d150212d2042c4250006221c0b6888f079a059c43d402188fe008410940798212048203ac267147500860b48021145d011619683728043059c03a816d094210e42168021038e000c21a8437076e01e4440891911c6245c2f688ab07520f34022874d066606cc48d891101920bdc5274079885a05b421a83b700ea128421c8021038e11ec0ef807911ce22bc49c8a4d036a1c9203cc07502da128421c842d0042071c0ef8079010a29ac4754085836a22b445980db0752288203cc42d086a0edc23d87270e4a0f344758931074e250a03ac16d087210b401081c711de238445481b5120210d421688f5076e0d24245874e804300840b684a1085a10d41db807508fe11ec03c891911c6245c2f6808507520f343b280d9017617aa03cc42d086a0edc0ef807911ce24a449c83a903121d9a03cc47900f20d5c1ad82f306e501e60ef847b00f20f343b7848f080101e64a0833306e211e423d81df05021d6c1b288d080eb000c21a842d08f621dc4408887111e077c1e683b70696221201fc07d119d0096001807d10e100860b68a25119623dc48082a5004201f4036402192020a94001887b097215ec28c88f5043e0d2412b8265018223ea001c07500f205d4010847908f6000c07380190511000e010810b00ea000c45b88c1004a0ab415483a902e2298a010c07502ea01e403a81710042))) (q (q (ReplayFast.packedGroup 6 0x153a488c4bb0bcd233e25d85d08b6311ec29585b0912b156c24985870b66174c2f485c30226063c0e588898aba0f9a3a5c4930b791b362df847b092614ac2de455b83e6225228bc8e1121e238407685170d9a11ec13d855b0e96222402c81ef119e08c428a48cf89762172444c47b0a561b3a3a5c5130fad156e04b84930fb2217c2c382310ab51b3638e84930a261c6a28bc8e1121e145a361c6d7092e1b0a2fac6d707da1b3228bc8e101da244444485f504f6145c04b847b119e01643a581ef0976240e1b882a6919f03b423d827b119e0ddc089858703de20cc25d8423084e1ccc0c781a509fa0fcc1f683cf122e1f52467c47b0a561f421b5c36b01e122262fa827b11c203b44888517111201643a5851310c5222628987de8beb2384076891104f6145c23d81ef09761802295c1ef0975145604b828d0a4a14ac29b847505b2145415b80d50681145e24985f50c8a016428b874b822608c44814517812e161c0f7874b1112233c06a851709fd17d624980970d961aac2c3837704621a5c46784fd09fe0fa423885f492232384487891090ff006c00a887e87db0dec1f683ce9223244423d81ef0976183248cc059051922de24d88b6922f0f8c1d6491191c209ec454837709261a4437a805904620a3429188b9873e24141e748a989261c62128c8a903e6037c07b40ed81da22e423d891104a224560f784bb0bad244624982510bb122e607688e1121e04dc13d81dd117224442898802922304dc23d827b122213ac2b4848b03de12ec48a46ad8d62125c35649158d5e1ecc0a5c11300b2052a488c5130ff522e613d88e1026e243c07681dd114b1bf4289c443106507760ee85131123124c402451389261ed435885130ff9077624986fe81db2384487813708f609ec0f780ed04a2077444884bb0bdd228624b85de912309440f7847b112212ec450459b8b360f9a2e6c5d3092e1732451c5e9092e176a450c5d10bce24542d8489183de11ec25d85bc83bb094407688e1121e05bc0ee84930be1094606f883308520d020eec13704f609440ee43d3893622e2128c83308520d0406f84930b66174c48a85e883bb04dc41984290846109c1a080df0b720f4c1dd83b30b7503b60f788e11222243c45388a9026e11ec07480a903ba094404b80ed1121156e368839900b2156c27e47c58f8a125c3ec489183de11ec25d88330d9e245c3eb43998da20e643a84849891e0692076c09707f609ec076448d891a125c39783990d45123635587350733044c0c781a486cf1f2424b87de854f218c24b884883cb1f0424b87d281db04dc41989190852228c452889109d60d04153804b0ad203540f2847501da22841b3806f091a0e6248cc1ef08f612ec41986c90fa2245e02c889084a3094425d871a84a309ec25d82508bff1a4424b86888bef1bd424b86ec8b2b1c6424b870a84a31a3c38b82510de50776454813704f617dc04b81dd09261b4448b87d883d307bc0cc820903d1077604b81370926246427585630ad213ec23a848b119e16540ee420382260f9a0eec1dd106610a445188a511220d0415380d503ca03b4450806f0bfe080a48cc6cb0fa6245e02c8891106517de50b85f709261bd438c825180b208c412884ea922b0ddc11884eb022615b41c845138226016428984ea92230064141490f914e0a0c00d887f844e088443f4067806a019a485c63f0349241e2ab8559091e11c40d2841f05b124161f1840a92070f9c480c761051922ee45d84970936202a45ac49710a514b62b185370a5a0b6a2fac38d08d60b6a2f1c5f5092e178a2dac723092e1c42070c2d101c20d021e9c5b50b7208c41e9420b88f606641c141f1916a07c423d89e90856082c0f348ff92d2101c4b848fd878219a247dc22106520b7247bc30d060a204a285c50b03c523d647a84950926201a47ac8090932202a3fac8f5092a125c3fa48f5901212743fc48eb91d623be47684950926215a476c8eb10b2126442d48eb892e127424d886a9187230c433c497093a219a474c8e90e1f1c3c24a871291d3125c24e872091cf122419a48e5857212d218cc31905eb117417a40e588e2155a046c08d01c9238e2bf84f90a6a068c3bfc41f05ad165e4ec89ff0af1152e1be859689d30c0c186877e85ab0aec27489ff05a90f4e1bb83d30719151e2a5854691c3062c20945738a0215cc25843d38ada0f4a46fc0970af1234611789f286570cac1b648cf839618c2466c48f0c61136e26d84950926219226dc4db10d1232e25a856291930cbc1b648c789261264390478d8f1a125424c8722918b212c2498848908f212c24a88469187215424a88509183033c13980ca917f1bfc24986fc8f1b1c84249871e860f0c1c18482fb0f1922d60fb88b4917b176424985d6916b059c45a48bb8fee124c3fc48b98926179245bc4930e2522d60b882129167112c22786dc916301fc49048af87ae104a0c1c07b030515de0fe85768e9b076c3a6457583ea15d2456c02b00910c860ed832091570f641eb88a980d2229e00a8282913f0ea4000434381be0d0a44ac0df11130d0421f81ec809b013402785008b2f116c1d645958096013c2ca85970f53044c0a547a586460db23d1c0df1111144e289856887d706640df413582f6085a096c10902690006000812c87cf08c42c643c9878a0f221f2c3e70f4a) (ReplayFast.packedGroup 6 0x124c362809704f6212c1bb846c826b00fc076840b08f609ec1f18289044a089c09a8377079e158c2b3847306e216d422181bf0286125c36c870508a60aec19a84b506a20634380845d0881050e384871313b20c84381413583de11ec25d88970e2d03b6249860e807f00fc07688050926125c40188c90fe503b607683d907ae094401f81350bb2124c24b85d71192175209ac14301da00fc13d813503460ddc0db811303ba0164295822d041606fc18c849705ea23243c042f580b20cac159873709fa063c17a431980b21e1c39d818f056613f417ac1a103921d3a159c06d07e605341e7817b07c61042105c785001222ea0eec3d70f6a1ecc24b88c90f6106de1ec86ad11921aba0d1c3d50ffa1fec24b88c90fe104d60a1803f01da0f5c1ea83d9090a09ec24987b50ffa1ac402c83770226068c2c3873b031e072c09a81a1079e13f41f1806d036d068e09b81dc828703b41ec83d704a200fc1ea88ab04f61a1c37586fb0b6e1bfc37c805906ee124c37e84970dee0cac12386e3045a0a344b5852309121d7a094c13709d500fe07683d707b209ec128803f025217c424985ef092e23242ef412987ae04a40a181a30a2e1f643e2849311921f5a0d1c3d707aa1f3c42f80590926125c28a885d108a08ac195879c82870f643688493092e1b3c46486be82531c7424984970e362324386403f81da0f641eb825104f6050c0d18129007e044c11883e703a6153c1cf82b3092e0fb410588c90b2a1772159c20b1192179415785c9055b076c3a7420b86e2178a01fc0ed07b20f5c12883d5007e17a445184931192179a0f2c5ed05b500fe0948143034603b413d80590a2a08ac0f28493092e082c0df859507aa00fc1958634807f0f543a288430f26063c229837b07da00fc2b188e51021082e1ea890283cb03b40a181a3025209ec02c85150456025c1ea87a103ca218c195803f1096206c2bc853d08ea0daa0f2c0ed07aa126c36641298346050c07683d907ae09441ea81290b9e174c1bb8113092617342e8832b037e171c2e0822f031e114c2c6854f06920adc15c83190b9504a60a181a301da0f5c1ea848104f6025c10581e506ee044c0e9822f0252165424980e106ce1dec086873306da063c2298317034a13043dc412987ae0f6415681bf05660cac3958779031e04a41f642b3892e1f0c246883707d90ab624983d70faa0d9c1f6856306da13ec29b82f90efd079604b827b03ca124c3e881bf0e62063c22982f5067e0ab422d82f905660b5c0e488cd0a790cfe41a88950f990bd615b82b906321eda105c3d70c89074e04b89070b19068e07683d907ae09440a181a303a6124c2ca83d90c01074e0e980ec83470f541ec827b04160bd40d185af0ada16ca0d1c23107b209ec04b81d309260cfc11883d90346158c1f685fa834713ec29b82db05b20be420f84770392068a19fc5f50a5a1b0a0e9c3d90c0506fe0cc85870412117c0e9816f037d0bd61eb83d90d4e1aac1f685630926125c25786a90d460cac2d8869c84170f5c1ea83d90d4a1b2c2d686c7012e0fb42b185370926125c36486bd06561a7c11589f305b60b6435982f9056e0bd20a1c0ed07b20f5c128859d04f603b41ec88ab07aa0f5c128855b04160cfc271823106ee016414685250a4612bc1cf83e709d60f3c0a183e30762183c244816912cd138e13d820b07ae1bd424985950de50cfe38c84930b2a1c5a105c3d507b2082c19f84e30b7e16ec2b6c3ed0ac612bc2cd44e3846201641468523073e183c1f68608867f082c1eb86f50de20fb42b18567095e10842fb856d065616c4370420b87ae0f5437787190e2a16e41f680590ace1084271410d88c611ec0f48587067e229c086820b0039156e07683d907ae0f5413d868b0d0a1a44118855b09261a3c2cac45b03b60aca2adc3d907aa1a2c1bb855b0d1a0f3c2b184af071a0ef41dd86830d1e0cac2ff456d86f615b4118838d051a0eec02c85bc8adb0f5c290c6f509261bca271c28d09261654115871706561b9222bc37702260f3c2b684e285e7063c22b834884870bcc1a282430a4122960c781a0912f1114419489591960fb22f1c3d30bc5138e1bb858d04520a64205841300a60f8c0bd83cf09c60532429c49706e2214a41cc49b0fff0dc442a477f8efe0692076c0ed0edf062445747618ffe069a236c11308160f8c1e7856309f612bc0d3846d071d1b361b8884a8b630ef43b7455b94461a42295c28d0ec20e4228bc23100b214521dbc1a507c620e427e41298ac613ec0d240ed81da156c23d85170252176424989148253145c094880508f6124c2958802874b0be413a412991c2243c28b80ed11c211ec13d8129114a0e940f783b706ee16c408984bb0d991ffe0e482b28d9b11ec0f785b10d9a01642c3855b0e72063c2438135079e122444b88db006a01aa09ac5630ad213ec24581a1029a072409a46cd89761eca2d8c4bb0d5d0ede25d87fa874b145c13d88e101da04a423d852b101506de2d8814c825311ec249858703de1bfc35887fd0e76121c1bb8113031e113c0e5842b0846109c0d081e709fa13dc10083e907e6140c0db838f079e04a41d283e3076e1ffa2d8c17b0821145e076855b0a2e16c42f884930a2617ba2d8c8e1121e2384076855b0a2e1b3423d827b112a16c40f788cf12220ddc08983e71172)) (q (ReplayFast.packedGroup 6 0x215441787130ff20af421844578e1e230c3fa845706ee0aec21884950f8e20543a3827d098110c61bb88190d8a1d243e584590226063c50d83e686cb12ec42a434383e206fc0f9847b091a230c3fa83770862115c15d81d911d2076c1088217040205ec1a184950d8220543a3811308b20d4425a84e50a8a163c0a48335079a12421a1c8190d8a1d241a184590226063c2728365029a123c02981a5012a03ea218c1f301be122421f84b683e30ca40f8442f8226180a0f8c321092e06fc0f9847b03b2145424683070a3a0ab40f88517085e063c2184517892e19ea218c49706ee145c21887bb055e1e3a218c2bb06ee125c22c82fb08621c9c13e822f0ef914763df8709101e1d0c41d87ef0462063c22c82fb05720ddc3934517892e1fa43da827d0861145624e849711d2219c41188090ea6063c1bb845905f60ae4393822f055a1eb21a3c2bb046209f42c6854f13fa0cd41a3803f046209f408f89a08a2711c4441450d86a2269a275c63f0b1913a6089860489830d4426044e3846208bc3bb44cb81ca1632218c459057a10c2256c4ad0a9d0fae221838510660f84190830684071c1410187bc83cf06640f383ea898312d426544bb905e1f2c09487f886871d2440c84bb0e25017e02f80fa860f0c1c1ac834289770af425ac18f08b212d2218c9f913b10ca63a68431065112be0c78a1a8653028419482de891b0f5c25d43d186ee0f42244c3590a4d0a4e14980f688eb044c3ad42d5817a03d20f6c113114904a613e823111060b5429c80d507e604a40f6445f81ca0e4a1c2c45f070911b60ca8420865720bc249832a88bf07cc0ed845b842e05ac1084457905e1254415442f8e6a0abc39641f1892e07c42fb442183ae15da13dc27b04520a521f6c23f06390e1647581f308f60e121dbc3d5085d0e960e8820903e608421cfc01300360922183c359007d0c061cf830709d20c021cfc3b7074a0e7a1dbc7e10fee0c143c043a585fe0c2c3c4439f8f320bf440b43018fce0c043c24399889a113c39e4385888a1ae21b5c24104420a0a1b3c0a101f50a1e110828686c7112c227875086c310642ae40e188ce050a01fc03f0a3a00fc070830d86520ace0ed847681c303840a1422586060c343c540e1856600fc0708125050e089447d42b3807e0b1407082b311f60a0a1a5c1130bf10d060b4840c81c303841598284865720b424b88408567049401f428d88c60e1422041e782de079a128c1cb0c2d049622383d710650436182881081c30384306803f0f4604942f1844710660f541eb810c824b038401f844710660f6409282510f4a1b0a128c44710660f641eb83d506960c943614125807e0384223883307b222ac1ea83d7058a0d0412882b306ee035413d811306c21e941b38059051a0fb41e7849707c6122442689630656049408483b086c3044c1bb844710660f5c1ea827b06960d8402c852b092e08b4192879886c30c941b342b3888e20cc1eb83d505661e9415342b386960c94153428d8ad2159c23a842105190946162827b0dae1f7c431811300b20ddc2958229045a0b7419387ae81c300fc3d180e104a2124c2df425181c200fc223883307aa09ec454849306ee0f5c1ec86f50d22016412886e90f4a068a128c22d12021d9a070c03f01c2111c41983d707aa1e8c08683d281c300fc223883307ae0f5424980e1021b1e94192834a81c30b141a0844710660f5c1ea83d901aa038413d825106ee0d84086849b0f961b143a480590226063c0e581a1056613f21b0c377088e20cc1eb83d909361f2c362884f00b2044c1dd852b0af608a42ab82e308020254077434b858a0b742aa82210076092a19fc3d50ec90a3602c828d01de08a404a82e286570b1401e803905c500fe01f864f092e0dc43244319888a0f5441942f587b2143209ac5f30e4a155a01fc135007e0f5c14242e994361632128c863036f126c425413586e206dc1288443026a0ba411388a085d3110c11385f084a30dc40a181b78a2606da113c47b10d907c615786e8836f225c09a803f03e20dc40db41d38e9616fa0dbc5e303e611ec2438285034609ec0e9811f04161b0c1538113036e236a105c49303bb126c33341d383a61b0c22b82a683a7124c24d884b08ae1b120dbc3630912216a0d1c8b70b6904d601f81f1034604d20a1c8d3092622d209ac1f1026a00fc0a181bf036e125c1b88660836f09ec41d885f0e3a0aec04b839909ee13fc4fe8471066a0b5c1b087fe828704d40a1849310a5050e09a883910d104d601f81f1034600fc0f88371028604d40db8497012e03a413d81d3037e077408f865d06ee044c10582bb08160f8c1e782890ac6159c00c801509f614dc23980a9034a1d8416b833512ea063c22e82e90e79082e3a0840b031e0eda0eec4970d6e1a4c35e82bb031e114c1bb834b096a0fcc2a288e7079d074e24b80970d860a9c416837702260aec0e98229045e1e6420583e3079e158c29b83a505ad06de01f80e903e20dc40a18135012e09ec0db81bf03ba082c1bb811308160f8c1e782890ac6006c00c801509f6049405481a512ee063c1b18748841709ec42588310b2e0c8440d41dd84f61aec362859706421ad20dbc09704f6210436182a710b6044c2cb81d3104a08a411787af063e09d20a1c135007e07c41b88143034721fc14441438936) (ReplayFast.packedGroup 6 0x28aa012c44507aa07e424388ad004a072401a8479018d009622283d503f2003c24388ad02fe0094106856a804b11141ea81f9090e054c0ad804f08f20fec0108285036a0a2c120829d030e097c01280b0818f21d410b811d00360a2404240bd90ea01a2007c44507aa07e4243800f039207e42698210801f003c1ea81f9115a0fec0748445090e10d40bf812f05da1594010820d02fa04ac03f80f301ea02f4063835d02021354279812702820602093c17109b9031e2168437018e0872079c5650042282c14989ef00c604fc26e400f83f222b41ea844501e6121c093817f14b6003a079c8ad01e6049e2b281f907aa1114243817f11020082079c1f9115a0f54222812701e6121c0bf842d086e07e406382d5043b096c17b8300824f22b4007402982f20bd2007c153006a07e41ea83fb088a121c23c818702b6049c01482af023a0504031818b050a05f401081c702ea087409880f500fe282c0c08081001e13b2157c1f901ea0a4e00b8a0883871da401041c1816e070c0ba81c081bb0b4406e8283066507ce24b863283e30c941b9419b8336067400e41e788ca0b340ce8440838711940e141af813e06ba0ecc1d906160bfc3c541d98f060c143f141c588c20eba0cac2f906e5063643d81a0826b112c22688228253044c300412586ee0f3a072c3c7078618e206fc0df007e0dcc192803e81bf0e94094846d01be0394092889106c6124c38e86d10ea220ec089818f03960aec0f840df81be00fa094c0e5024a119c26d40e5807e049424981e70252063421581950332076406f81c5026a1a5c3a186dd01ca1cd209ac293057604d4157412983ce049424983a5007e108417481c502521a5c3a186dd02260d84117837105961cb2094c03f03e60a4c09482bb026a1dbc37a42cb8ed60d6a149c6bb0e1204d408981cb031e0d1c15c822f101e1dac3c841c586ee1bfc39d86b10fde044c0e5818f08ea113c0e283c7057a1e1c3b587e883cf049424c849303ce0e943a941e7824a119c47a8499092607cc23d81e7087e10ac0ca84870e420f8409a8293057620fa0f3c12508ce23d424c849308420ba439081e7107d0abe15d83770dba0abc37a40e582260392157c44f0e5107c60d084ff0712144a0f3c2bb026b0ddc0f84125807e0d0c0c6842b032a0664157813503b2049406f81e70cf20ddc32c82bb05961dac10183610e4e044c36b84530d29080e118820285970aec1bb82cb06c21c9c08983290dad0b2e118822f008a1dea0f3c6f30e361b6c383872304620ddc15d84530e4d049601f81f30d5e200c3d986fd0e72202c089837701be1fb413e81250ed61e14116832b0a5602540f341258fce049426040df83e6037c1a58306826b0d0c157842b03e611ec1c58195065a23d426d803f05961dac19a836505760dec117813506c2044c36943358e361c7c38383510dcd0cb60cc842b031a10fc0f9847b090e23d414984db007e07cc1bb833506520cb4092834906ae14cc23982d7012a03d406a833706e10a4e0f980df05260cca1c5c3e1090d0b2e1a982ca86870d0c1c2c773007d0dee3d784950f550d96196884086c3132c441435584e221ca1a8c2bb02690d2e2888372868700fc174835b06e10cb624a883c84f30cb413c4335807e2094405886b057204d402287ae86531144229873e8623137c14b42af940200fa09ac22f078a04d2101c22f0ef5049615d82bd0fcd00fe0928385055e00fc46241e780a603ea092c03f0286080c1a18377055e079c0cc818d087e00fc19a849311de1b143a481250226072c3e58347045208b416e879b06221224194434789d606821a1c33504060abc0f381990856063401f8493117623b4362874903b2044c0e588890f950cd60f38195007e068a195c11312161632183c189042d079e0f3803f0285079e0f38a050406124c1bb82af03ce0ba419583070d890cae01f858703d204dc06a88ef10320cac09282bd0f9609f42a389de860f0c1c089820306ee0abc174803f06530e64249881906561d2415e81c4844f0d841c741e7807e050c1018307055e00fc0f98377044e0ba424988bb065611a436283290576044c0e281e70e91089e1bb8203060e0abc01f81f305d2124c45d88ef06560d940ec82bb044e1d240f8c44f03e10ca63fc82ff10310c1e183849306510a36146801c86530abc2108712860f0abc01f84210e21079e104846503cd0ba60f980df096d0abe24d8203807e080c33242278412108c0f34203807e125c34040e584620f9c072888283e3063c0e583490e4e0e242be81a1071611ba0e2c18f039607120f3c1d103cd07661eb8226807f0c84194803f037e0e140f9847b03e221143a288111096211c3f882b9091a1f040ec870b060e209c13e8351066a151425a837b0b2a210a0f8c03f070a07cc23d8497093a218424687d3055e0ab43d0403f86520c840f881bf070a0d0c0ec83eb06aa10c401f87c50d7e1fcc409870d105208c40898351055a091c08f89a2807f06fc0f8834303b20fac2188203007e1cbc34986d90e7a1cdc13e823102260d4415e84ad0b1900fe0df81f1068607641f5820306ee10c41aa8457007e0e1422982ad023e0d1c0c7834b09220aec27182e889231ec43f0827d0a190d1e12386890dda1bdc274834684070ddc35b880d0fd61d04382820308b20ae425744319032)))) (q (q (ReplayFast.packedGroup 6 0x26044c480ad80a20d8451a40ab821200bc110816f010601e409181fb05060a4414781608107088411d82828103272c4cc807d06d2040c26b839d133201f40b489b702ee273c15084030569001e18f827304ba001c040816f02d204b44cc83a1053a02b44ce82eb04b228e40418979015625ea056c29d098a28cc28f814505d60962040c1b1063e09cc12e8109005e05a40b78177024208cc11d823f0506020405689cf136e26ac150807f065502b6056829d098a28cc28f814505d60a8c4d780ab137505164df89b1015701fc1c6400784ba09cc00380ab063e0e62003c07d02de05a4096817707420eb41dc89cb1362275c14e804f080609545158a39028205141d8800712dd0ee603e8369000a26ac4e7804f054213c21d8c259146a0bac4e943ad936e00144df431f818605a40ba8214852b1f9442b882105f6201a0e0c42f0c1d012e027804b12c9034614b8885052902de19282dc81130c9c0b6402d863e02dc067802d01120702054c019002a02a2016c0b7019e034401680a887531b7c2e280970eb10e8e20383fd1325067621e819d07d90e7e34084970cc90b6e16d85eb05610e6e2f581a48173126c24c8814811f023c05c40e381c60cca10cc49d0fb5028e24d84931031026e04d80a30039001603e800481bf0e1c06f41d583aa0862038ca1f00e10b0e18a82c2804b0f640124383885a10d41d983f8804b07dc0124359878e23f215dc45d05750cd61ec806a84d70f640c5826b00490cc61cd83f4861f111c24342e1812e0b6a09ec04f02790ac60c881a4833308240cc85308553044c2a884f9051b0cd41c7426b823e048c1ec8a5484cf19f4132c4930cfd064e24a8680831b06440c6410f8326043c3204017802e006c1cf82430499043e0878193045618d20c9c62f021d049e0c981270519087e0fb83d9061d086e09b85870ec5086619882b084230f6447041e383ea15320c1c1ef04210606222886e81d7064408981e302721ea407581a482e711240c0416d84720b92082c23d05c210ec43b409981aa140203bc0990b01011e2498666801707e4109400785221662000c9570002002c4a78007128a087c4af83ad009e0a74003894504d2000403f8046801705dc4af82190003254c4ae800b00020e9c4ab40018002002e0b4894e800305b44af8007128a01dc4ab82a904d60002003c00b000e257c08283b9129e25744ab83a7000e257c4a6817312a228dc4f58182820b2574082840712a5041600383a880170d64003c95d000e0e8c4ab400792ae257413380070c6e002c4ad895712ba04144a982730435002e003859312ae25741fe8077055225341c1839d097d001e4ab895d020a254c1f181690761001614e826505d60014003800a800b09941758004877305b44a943ad82e6254210cc21912ad0ea60b6895e86b305dc4af425786ba0d6212ac2a1147d086e4aa895704360a7412e807702da257c0b48167129e25441d4825707190016002825480ef01f44a6404180ee01021ccc1d1019d0a7e14f8a6c871b013c51f42ef80fe101c15a421f80fe09a4177421992ba04164588267053a13bc27a8a39073a16240828219043e0a2c14189588717126c3624389888a1124084812287070a741b4826505690cae0278a2c806f00dc222844704420caa005c89b000a002c12a437b892e16aa1b2c03100910c8e191837286c70f5c205410b87be278205dc433087a0eb203ac0bb021501ce10f807300e9095e51c825686c3147c0f5424387b6090a18ec3db063908de120887d046d045e1c08117046d0d5e241821686a3072410b434b868e222a1a1c3430df90d1e134892e868708c437943378926193a19ac41d03410cb650d838c86570a4412742f386ea0bca194c0970b450c6624089e486270fdc20641e3832204e40f1406b888e2782019c03300d5040623f847d02be0402161c2c308ca02dc17b430f888e11e4243402b805601a20e1c1c304420082180c2b913ed0bbe154889e83d701f425f41df826e03540ef81eb0ead0ba6174866d0cfa0ee433942ed8cda04a430642e985d219ac1df866885d30eec1e1867081a707e407b40cd89261952048c30f064a034c06682df03a2024405c42d5805e048c08e83dd06390b3624284128597025c31840d1816e0342113c415044d0aee18989fa824f112409341a983ea06a20e6c1d1042906a60e681a8850b0ddc1f483f3050a0e3a082c07f02090a8e151821f04a9010e03b8042855f0ae41774293847a21da12dc32704b50a260c88348850b0f44088813702bd096e11e856e839f0a141eb84de8243048c09081fb0326073c0d541af83fa06ba11bc3db0a7508761ee8528830b025c313418183f6121a0bfc18502c9054e1bf82370639052641287af05fa202a09fc1f901f504be15d82d882570b1416480e6824f064c1c1410b82720522038c17d00e2042a080c17d0042049c09740f3878219d2038c17100e205140ad40b183f202c2063c1390ae502f600b84e6801f07e400783d5088a121c058c58b01ed02be110801c8107020c057402583160592007c00f03f20f54222848708721082007c319088a0f540fc800f090e11e421a80250a760a1405840b38c1e124c30640b1888a0f540fc8487086a0bb401b853b017a11141ea81f9090e22b40e38051004204bc1fd820d02fa01fc09381410166) (q (ReplayFast.packedGroup 6 0x19bc0f6860e842705e410941e986360dba0b5c8f702d506f615e8288811b161c0f4816f011904b624c812c82af08cc025402d83a200b2028c0510aaa15bc1108156811b02340de40bb818a0852043c0870175041624d8105060a206211bc21111d501ce0ff8072846b025c20b88e308dd08ce1ea89e4826703b40e581328457025c2e140b98936126405c83050f2d0896185888284471ecc02c86ae83fb0f0c33f41e38b52190c02c860080d312643e3403583fa027c0eb81e3042e03ec01a80688433011c332865305f61932106c2190f91024e1068092842b00ac07d420d841a1fec115822f0fa10836116822f0f65080e105839e83f700641264067850e00840338a1e83eb012c0c9c1930cf907ce270867883d718f4249863a83b3076440f880305fa1e9a0f3c1f503ae116a0f2c49909261b520efc18704be06d208bc22f08be2342039c4790301019611b824107b60a6401a8073022e0192092c5510ac217cc13d812483ab1ff417f881a838b0ddc19641bb85a617ca052c1a1083211ba040c0a5010105ce093824282c700bc153412786fe049a00bc20103bd004e009801680c309c41a3403b80c200ec14c41578506058a0aac03b049d04b6233849311ea0bfc411411d823a1e3c17f8786823b0c1418587e8810f04fc04380d280d3055c03440dd88f60372079c74906121cea071c41b0721034611c8274801f003c249849b008a199a05ec09703c9003e00780f280a3058c2aa400f80960844096800f07aa05ca007c3b702aa111c1ea8833067e119c007837d01a201441b580bd000a04cc249860f0b5618b433d86450cb6180c0dd8654817b111c41982c5017a038a028c33f048a0fdc1db83d506fa0714028811c839f035402980d282ab012c108812d07aa05540b9c173095210b42a041c383e618f20ddc18f01c906b623388ba8337064408c417382d20c4a0aac12d076e0df4507876f0359001e0c88006828b183c24b86048267124c30e4127846a0c7201cc035007203ea068c241063901c623388f4800b0014025c49904c9011e0238144800b082c022820b03e2001402580f302e60f541be855f0ad605cc44783b702aa05e401081808097062c457400588ce05cc00780f3088a118c19f83b7007a012c00c823504460884507875d0952049c002847f004201c4106830680970cfc1db803d06fa118c1ea8445076606b40cd8133115e03440258a45039d06de0bb8340835b0f5443b84c30689026e1c0809a81e7124c079863c83570d8c1eb81ab01a102d623d80b483570f8c2c2419d892619ba0c1c1f906cd02961ac80a506b218d20b9c20b008a04b20b5c2250f29058e16280e3010e0cca0b0c1f704d504b6249812c828b191c181864881cf057c0738160825b18f41e3866e824308240c141198572025c1cd82d6822b023c0b584c8820b124c52940f783fe018c07b4103892e1e5a072c13901c9039e01a812281cb09f415e80d90a160cea06ec335007d020e0fd82e301060b2416381190229033e0c88474819718e424c863a8177039c06940ab83fe02aa05ac51b01bd02b61ef817281570f7c0318162814b0eec31b40938f0a080c3cf408f83f2085a041c0830359022e02c814c810710fc17140818c7619b41de867280fb075c05281e300fa0c9c0fa8a070aea0c540478281019501f60528575087e0b7a03cc327020901461c08109068900be24981b680130024072888d0cd5002633e83c90c75001e1708097073500160178049000a09d40628051000a042400381d7001101ce4ed82e2800f0014084802f0012001c0bb80ba80a305d409681690399013e24984990fb9012e23c844105a20b3c00e4009805e048c1be82d4800f01e40d584850ec900160848007000a04b40ea817702d21044174823f005e0e541c481750106024c139804b0386079c0ea8411009e022c00488ea809f0744460404b810e0202023c2ff06121942002c00502d205d4084802f0246075c10a4005812609cc08489dd0a9205dc0b4816f0742001c12e823f0106001402383fd00f9011e05689b3139a27544e0804f0155001604180ad0a9608f411d8233070e10441398549074209740028047016a1334039835d0096033c4de805112d1033e20380ce80970d7426683fd0096033e177852f094611ac1e5404b86ba012c4bf4073815a10440398294816b03741ad836d07460a52023c4110a920e8405a80dd06b60db414a8047080e0ff41af89c2808f011c40b40b5815a104426680b500e7101c1fe89bd11fe01464dc805100e502d64118493104100162a5823d082209cc2a4800506e60a52056c29d05420a6c4e4404b85d6263c025888680fb01f44cf899b1322265c1508051015728d403f84aa80fb02ac150807d015a271c4d484bd079a0cc2056c0b5015a26b205ac07d009e0e3414f81eb14720e7451a82b504ae2742055c07d136627344ea804f053a1362002c40707fa261c00289b8812705d405f816904290026004833306b501e60848079024607ec0d540818712042409080cf072a0e5c11d819d047e06ec049844108f20a1c010400782ee05a40558007063e09cc017838902121044040816f02ea070c09081d5072a08f411f81e7016a262c4c48985131a260c1e6840310ca207417f8800810305a4055825d04e6001c0408175042a04b41d0829d017e) (ReplayFast.packedGroup 6 0x1e62f080551055019e033809b0f81005600a825b005d019617c80db010a032c17c800f093611a43028625032201e40b682e500ca0b7c0b582290106031a03cc0850936189407080890196124c003810500f2047a044c0cb093618140c8849905f2155423380b9102a1784428882b0d820224072806681c3126c249849910b2037e0e88874810b0be428c81f90109036e2c3820901b600fc0c181510399036e2aa8014819701f402340c7821a18d2057c6270c4902ae305800f0c45026624a80918cfe0264048406780ce0832053c1d1033102665008266811b07ac046832f0385023615981ea80af08cc2c8405584fa036431384fd09ee13fc1f989fd0a0a10044ef83390a0203bc20d82bf058204ec02b8055079e0aac0a74085825603d2041c2b7038901fe0e0866e804b07fc0318025015501d630086790c560bb4063860c809307dc0c0402b899a146c015403980ea12c2014c0590052067a012c0f9026e0262010c0a70105006e0fc80250072058200cc11f05da237200ac20903a20232001c0150092032c00180df004202140bc847d0819000e06d83830196005402480190036000c05780848007005402480db0262000c065817d01be00840e38171054a079c0ad810100fe041c1e68a0f028204f206fc0150032006c05740db819600540248019003605d401080af815e077a065c0150092037c0658435085a036c070838300060ebc1f240e182d205f40bb83ff0005037e23d861f002a012406f80e1026210d42168a6702ce056c0da83b3074e062c21281390d41038623e81b681bf005402480da8197032c0ed84770f5a0cbc08140dd892e1952069c375075501de08e8148802300440fd401d824e01dc10e801d023605ca02cc0590466012c069405981a601640ce40d381ba08cc06940dd90e2064a069c059039215c4336409b87aa0a4c03c81530135027e057829680b3079c02c88710c1a21c402c81c9013e21d40c9409f81ba21c402c81c9013e03840228773025204841c381f101be0ddc07581ab01260e442a785590a0a122c24780d281d7158c2b484fb0916127c06940e190e201640c9409f8242023c26481f902f60804183809e81bf07643b685ef103e066c40140d381a616a206ec05910e20e7a069c6010c5603ac33c40b1812e1932056c4970c9d017e02f849d092a199a04fc1f90f1a283404f8113032202b41588095027e03d402980d5029a14240f040ad89fa13dc0368505029a073c2fe409f8eea12543b8405983ce0164105804503e21dcc00284930c1e10bc31e864f022e195202fc0910cfd0166108804a806b0164014805f0069027603180b10159017e1c38059005207e404f81d7035e017c2c081968053003c09980290415017e04e805e8053016401480dd00c60f7c1b8831100c6034c1ef833d052d03760ca80dd01be037446340df81c215fc15481e481bb01641b982f904220374070857f0aa213e415480df01e6188c258869881e7124c21740e1892611bc22781ad0d2d0376014837305f222cc237857f07ae182c48281248053012c06e818b00b200a400540dd870e047c006405983ce124c06e800f00b1033e02288ea80b3079c24981dd03e2033c02c846702ae22ec24980f301c20f4a0abc8b7019f0cdc0ab8059092616ac24980cf01c3063c2278377059608d427e84f707d206ec1a4405980b203841ef818d088e10944f4418d8926182c2528493100a17c40ca823481e7170c07982350e75038607081f1031906b60898226831b038424981570ea21b4422782a90afe08f2067c73b019e01143964157892622cc0ca86ff08de15fc2a980450dd102de0fb83df005b062c0164059870e0162048c4970cc501a6117822480b3079c02c4067893601a202cc059000e013c108811e80b3019c0038059023d019e24980dd0926055c0ee80070122012c08f81f70316087c1ec830f086e019c05b4091800e0444048864e82af001c08f846704221e32076c23105b1001e105804b02ae06740ab818d001a07240f880ed10ea1dcc0908045021e124c2d5862d085e0474003864e81db03b40c6419f84a2181a0c6c00d03ce04ca06ec60f03961872067c30b046901662498058801b124c0068499042219fa048c19f04620e4c2ac848f114a088411581a680b308440fe866e805b0bd41f18284801b055c00681a9000a07b4249802d031a10bc02c86ab055215fc24d87cb035a156424781a1034e106404a846f008a024202cc49303da063400681a9005a001423382390716126c475805901ba1d8c067885480b306340f6800d000a124c21782390716126c2f2805904761564245848f0f5212c410d423b88ce10bc3118142847300340d481ed092607c4016409185f20b7c16382e5049600c4048418d801a03b60d480ec805b0014307842f005a06340d68559091e12c41d28754835b188c3ec418d805a183c2178005047206b424d8231031a0e943b14239805a183c217800504760aa42bf82390ab2123c0d08419047b0654237423b800a1ac4118818d074a1a6a016c60f000a08ec3da85d3046a0c2c17f877d005a1eea11dc005085e088427e83e904730e4c118864e844312c40d383a90243074409041ed8926055c337400d801e082c0f3815703e2124c32786030cde191430e860f046207b431f800c842b08c41c941ed8c06))) (q (q (ReplayFast.packedGroup 6 0x14089800b06ba009c1738019034a22f400e801f005a13f427b84ff08a601b428184010296022c07880ef02f601ec00b80d706a212e40dc40198462069448384ff08e20062011c02b000100360f3847b004e00340e988bf03de1e340d1800b00c200442908023025e14e41f780351231009e0f88026806b09f40f940278576080a001c003007e01e40024003800608da008c01103d1002e0f8800b03ce280401a80208017002c50081f4801707e40c48217001605e450140238a4208cc0028023004d0106136808c807b094c046401186a60042014c059005100ee483812f072214f420e8848800b00143364035800a019a017c00500e900b60028222805700140f14027800a0d0a012c0050125005e0028016804300142d4401f800a1ce200ec0051015006e002862a802b0014321400d800a1a3a004c0050c99001e1de808c800b07b4032801f00fa00d400280150afe154400d800d000e0444004400d806a00542bf8551000a007c00e81ff004a009c1c98229004202ac1da8095001a057407d402782220032012c01d004a10dc035801e801b006c0064025806a007c03e801b003e00340138005002a15fc2a88111072608a4116808d0cee0e3c20e8050801313e4004401f806a009400f80150afe1544002801b003a119c01382150222001c00188ea804f007c00d804e804b01c400fc2110039006e00d847b0055006e00d801d07be11e4025401b803e00d400a857f0a86141c27c857d03620a2c00e8011005a0094013801b057a0ddc1bc84930be203644fa85fd06760d3c103827f04de143a013c027092600d41618654804f00d400a857f0a6a009c046801100d20cda016c629006a00b400280150afe15442f98229005e0b7424d83250c4900be21b802a805b00d400a857f0a6a009c046801100d200ba015c02b0039009e0138035002a160c002801d08ce011405b8142804f119c067401f83ce00d400a8583000a00741ef860b003e00b4463401f83ee0076249801d0da2079c01a801d000a016400a857f0552182a00ec035002a15fc2a88005070e188c08881a900ad006e22681bc80130a34055400383e20114001803b021e000c02281f10076091c0f38a0106ba0504074801b0012265449280ff0096134426780fd096600744b6806f00b6009c00f89a50502252a00ec925115a00f40ac894b134a01044da4003808a02340f883dd009200740398043010e017445680030492077a00dc063003622b40c3408185fa023203cc37305f201e40fa407f8392045201dc09d007500ae1ef804a804b12c431381110049003e007802a80f3003c05a4063801e146a030c00f098d014e007820e8097003c4f44043801e20ca01ec00f018100ee00781f707be1604085806301ee00ec253812302fd008e1168022806f08bc04640198462038c07640118022006432c40238646023200cc2b3065e01e432b40118926196a007c0110032003c17c803c801f00dc0078481081e008c01b893d001e242449d83ff012100f62118429017e0dcc17b8084806f003c24182128047006406480108033003c1ab4013819a194a008c3190026004421384230765004e007844508860ba4486840904cd004600784450906110c240844900260ba40b7801111ba057c02582ec8023003c22284830902112408480108027004c01184450892047c00c40238026222c009892f00a6004c1d0800f090612041a5808d04ee00f40b288dd006e008c0218935040a29ca029c013001e2432009c405002500f601e83888027110c133401181ce047a007c011002601fc22284430012062c00786008023014c03f892f111622b4140801080a701fc030808c806309a40464013888a11240a0811f0026050403f808d00622264456834a806301fc04684450886112400782ed112622b41aa40138282014c00984450892006646e80570031004e03f8445084e108c221808102de0eca008c08d088a111c240888b04be248c1238011002600c404f405380fe014c04d808d06ca09a443c814710e5014e04d808900a6120414c807f011a09841318141088a120c22184470126001c050814711b202ec43940a1890623e405d88788137235c0a388f2811323540a388f0810b110c223821880ff01fc0228443010a199203fc07f000a01640e88912810b125c22186808033111422184490031020e02b82ec80ff011401a84450886058a028c4f90936014202bc49300fd00be2498758802b119c00a88eb002a1264002805903e21dcc09a812d08dd0056105801506360dcc10540158936001402c8493005e2064226801508dd00be06f8059000a020c249802f08de113435a805703ce1c0a02bc11300ad020e11984931036113423781d5060a0c8c31a4079892e196a03bc25f011900a6014861a80cf02c43064025812a0092032c0590069015e002805908de029420a864a80ab02bc302405183421812026c45508b21862023c0dd0ca100be01781f1002900be00a84670926011403b4015808e005401a802f01460c0c24c8493009a026c42c404d81460c1402b40158926041417c80d108ce050c065849b0c0a016403280950142001c08881a709fa0fa40078623002a119c24d80cb0c0a016403280950142001c08881a709fa0fa4007862300ce13dc282849905f20144312804d00f2026c2ed8055104d) (ReplayFast.packedGroup 4 0x191c309809700b206fc310862709fe11c416b8001055a002415982f9083e02f4114801100ee25f2008c001055a0acc0628010801f1284000400b80160454004800306521922006c9f111be00dc2d240098002079c5008144800b08cc02f4003861a000600081f10405000610181f504660064001801303de11ec03081e7001a0004054815504f1000600c81ef03ea11ec03082330006079c108811f010600140058009002a00ac11880010eba25ca006c1f5001608cc006801903de11ec03080030422003c0618022803300640fa81f90466079c108800d0392006c07a80d5005d006e52d800c80330114009c1f50466079c108800d023e020c005801307ae296c44e806100a60b32009c1f50466079c108811f0106002c012824712e600cc0158960801b07d400e8233040607d410881e701060014009800d00360024059800b05b6006418b8036803b0be400cc3730405004e0f380b303ea08440048013040608cc0058083003a00640228080803b08cc1088a11011e000c03f817b003600e40f94019857202cc01082d7023214f40c7848f0052069a00bc2d70bd60152008c011128e00c44e2401180ee01044a4400d870a07d400683d7008500360fa8203014e00340f78011002a08cc508800b000a009c0898017031e007c118803a802f)) (q (ReplayFast.packedGroup 3 0x16ac2d3834d007a0aba003c0010a6614fc29c83f10572002c0028459055a003c15982f9092e19d401e82f10366127404882330cde001c069400b800200140018a01001e002415982f90cbe002c324866705720b5c29982f30cba08cc04c40058002000c50082b305f2079c00880050016192430a82b900b206fc00b400580020044156800f022a002415982f900060014308861d0c32167c026834d007a0c0446f4005800200140df8059022a002400684970b560614316400d800602b2002c001022a000c15684ff08e20014056800100120acc17c800c800b00045008004802300040018321022a002415982f90b42) (ReplayFast.packedGroup 1 0x40ed8001064228040238003001602b400581150012001446f837a800b0004005800508b20ab4007811500120acc17c85330a7a14fc24780070596)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15735 : (runProg 6 (evenMask 217) (s15735,get4 s15735 0) p15735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h20 h40 h64 h76 h80 h84 h87 h96 h99 h104 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15735 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5783 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1553,(R u64 (R u40 Z2886 40) 64),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z387,Z5996,Z387,Z387⟩,Z1897,(R u126 Z3204 126),(R (R (R Z5192 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6492,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,Z2247,Z3570,Z5383⟩,⟨⟨(R (R Z1206 u23 23) u32 32),(R (R Z7200 u80 80) u116 116),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,(R u121 Z2542 121),Z3861,Z5665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5814,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z1692 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5106 u20 20) u84 84)⟩,⟨⟨(R u76 Z479 76),Z6134,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u40 (R u7 Z1987 7) 40),Z3318,Z5253⟩,⟨⟨(R Z913 u84 84),Z6620,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u76 Z2278 76),Z3663,(R Z5416 u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),Z7540,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2613,(R (R Z4912 u20 20) u84 84),(R Z5697 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z5837 u127 127),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1755,(R u121 Z2964 121),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u76 Z581 76),(R Z6268 u99 99),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u57 Z2102 57),Z3425,Z5295⟩,⟨⟨Z1076,Z6708,Z1076,Z1076⟩,(R Z2344 u110 110),Z3733,Z5481⟩,⟨⟨Z1390,Z7729,Z1390,Z1390⟩,Z2674,Z4955,Z5732⟩⟩,⟨⟨⟨Z292,(R Z5861 u127 127),Z292,Z292⟩,Z1820,(R u121 Z3058 121),(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨⟨Z644,Z6404,Z644,Z644⟩,Z2186,Z3519,Z5352⟩,⟨⟨Z1126,Z6951,Z1126,Z1126⟩,(R u64 Z2460 64),Z3803,(R Z5565 u127 127)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z2821 u117 117),Z5039,Z5754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5787 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1580 96),(R u64 (R u40 Z2898 40) 64),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),Z6016,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),(R u64 Z3219 64),Z5201⟩,⟨⟨(R u65 Z840 65),Z6518,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2254,Z3594,(R Z5396 u127 127)⟩,⟨⟨(R u96 (R u87 Z1217 87) 96),(R Z7281 u116 116),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,Z2563,Z3868,Z5673⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5819 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1712,(R u121 Z2952 121),(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨Z491,Z6188,Z491,Z491⟩,(R u7 Z1996 7),Z3326,Z5266⟩,⟨⟨Z917,(R Z6632 u99 99),Z917,Z917⟩,(R u76 Z2284 76),Z3677,(R Z5430 u127 127)⟩,⟨⟨Z1336,(R Z7669 u99 99),Z1336,Z1336⟩,Z2632,(R (R Z4919 u20 20) u84 84),(R (R Z5704 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5841,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1760,(R u126 (R u121 Z2998 121) 126),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u76 Z592 76),(R Z6300 u80 80),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u121 Z2119 121),Z3456,Z5301⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6841 u99 99),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2402,Z3739,(R Z5493 u127 127)⟩,⟨⟨Z1394,(R Z7822 u99 99),Z1394,Z1394⟩,Z2683,(R Z5001 u127 127),Z5736⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5871 u117 117) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u40 Z1825 40),(R u64 Z3077 64),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z652,Z6440,Z652,Z652⟩,Z2194,Z3534,(R Z5362 u127 127)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6991,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u40 Z2472 40),Z3809,(R Z5580 u127 127)⟩,⟨Z1496,Z2828,(R Z5046 u127 127),(R Z5760 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5796,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),Z6030,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1957,(R Z3237 u61 61),(R Z5207 u127 127)⟩,⟨⟨Z864,Z6536,Z864,Z864⟩,Z2270,Z3610,Z5401⟩,⟨⟨(R u57 Z1242 57),(R Z7440 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2585 u54 54) u58 58),Z3887,(R Z5686 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5827 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1729,(R u121 Z2956 121),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z6224,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,(R u40 Z2052 40),Z3353,(R Z5276 u127 127)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z6652 u99 99),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,(R u76 Z2288 76),Z3696,Z5458⟩,⟨⟨Z1341,(R Z7683 u116 116),Z1341,Z1341⟩,(R (R Z2662 u99 99) u116 116),Z4935,Z5710⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5847 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1764,(R u57 Z3030 57),(R (R Z5158 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z6348 u80 80),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u121 Z2128 121),Z3471,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1105,Z6889,Z1105,Z1105⟩,Z2413,Z3776,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨(R u96 (R u76 Z1426 76) 96),Z7837,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,(R (R Z2741 u54 54) u61 61),Z5010,Z5741⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5972 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u40 Z1837 40),(R (R Z3118 u116 116) u128 128),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6462,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2213,Z3548,Z5368⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z7036 u116 116),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z3833,Z5584⟩,⟨(R u126 Z1535 126),Z2839,(R (R Z5053 u117 117) u127 127),Z5768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5801 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1659,(R u57 Z2941 57),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u76 Z467 76),(R Z6094 u116 116),(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R Z1976 u104 104) u110 110),(R u64 (R u62 Z3275 62) 64),(R Z5231 u117 117)⟩,⟨⟨Z907,Z6580,Z907,Z907⟩,Z2274,Z3645,(R Z5407 u127 127)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z7472 u80 80) u99 99) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2607 u116 116),(R Z4707 u127 127),Z5691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5832 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1749,(R u121 Z2960 121),(R (R Z5135 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6248,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u57 Z2086 57),Z3385,Z5287⟩,⟨⟨Z1032,Z6672,Z1032,Z1032⟩,(R (R Z2319 u46 46) u61 61),Z3712,Z5471⟩,⟨⟨Z1364,(R Z7717 u99 99),Z1364,Z1364⟩,Z2667,Z4946,Z5723⟩⟩,⟨⟨⟨Z267,(R Z5851 u127 127),Z267,Z267⟩,(R Z1790 u3 3),(R u57 Z3034 57),(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z609,Z6386,Z609,Z609⟩,(R (R Z2161 u46 46) u58 58),Z3498,Z5320⟩,⟨⟨Z1118,Z6895,Z1118,Z1118⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3783,(R Z5550 u127 127)⟩,⟨(R u76 Z1436 76),(R u126 Z2813 126),(R Z5020 u127 127),(R (R Z5749 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),Z5982,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,(R (R Z1870 u104 104) u116 116),(R u126 (R u121 Z3156 121) 126),(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z703 u110 110),Z6478,(R Z703 u110 110),(R Z703 u110 110)⟩,Z2242,Z3564,Z5376⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z7116 u116 116),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u57 Z2515 57),Z3841,Z5658⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z5066 u20 20) u84 84),(R Z5773 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5784 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1576 u15 15) u32 32),(R u40 Z2888 40),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩,⟨⟨(R u1 Z389 1),Z6000,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u126 Z3206 126),Z5196⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z6500,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,Z2248,Z3572,(R Z5389 u127 127)⟩,⟨⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R Z7236 u116 116),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,(R u121 Z2547 121),Z3862,(R Z5668 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5815 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1694 65),(R u121 Z2949 121),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z6142 u99 99),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u7 Z1990 7),Z3319,Z5261⟩,⟨⟨(R Z914 u84 84),(R Z6622 u116 116),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2279,Z3671,(R Z5417 u127 127)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z7543,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2619,(R (R Z4914 u20 20) u84 84),(R Z5698 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5838,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1757,(R u126 (R u121 Z2992 121) 126),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u76 Z586 76),Z6272,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u121 Z2112 121),Z3427,Z5296⟩,⟨⟨Z1077,(R Z6712 u116 116),Z1077,Z1077⟩,(R Z2345 u110 110),Z3735,(R Z5487 u127 127)⟩,⟨⟨Z1391,Z7731,Z1391,Z1391⟩,Z2677,(R Z4965 u127 127),Z5733⟩⟩,⟨⟨⟨Z293,(R Z5862 u127 127),Z293,Z293⟩,Z1822,(R u121 Z3059 121),(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6416,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R Z2187 u110 110),Z3527,Z5353⟩,⟨⟨Z1127,Z6956,Z1127,Z1127⟩,(R u64 (R u40 Z2462 40) 64),Z3805,(R Z5571 u127 127)⟩,⟨(R (R Z1472 u30 30) u61 61),Z2825,Z5040,(R Z5757 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5788 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 (R u87 Z1581 87) 96),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z5084 u20 20) u84 84) u117 117)⟩,⟨⟨(R u65 Z422 65),(R Z6022 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1924,(R u64 Z3220 64),Z5202⟩,⟨⟨(R u65 Z843 65),Z6524,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2256,Z3595,Z5397⟩,⟨⟨(R u96 Z1223 96),(R Z7288 u116 116),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2576,Z3875,(R Z5676 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1723,(R u121 Z2953 121),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z493,Z6200,Z493,Z493⟩,(R u7 Z1997 7),Z3328,(R Z5267 u127 127)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6640 u99 99),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2285,Z3679,Z5443⟩,⟨⟨Z1337,(R (R Z7671 u99 99) u116 116),Z1337,Z1337⟩,Z2637,(R (R (R Z4920 u20 20) u84 84) u127 127),Z5705⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5842 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1761,(R u57 Z3019 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z6304 u80 80),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R u121 Z2121 121),Z3458,(R Z5302 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6861 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2404,Z3756,(R Z5498 u127 127)⟩,⟨⟨Z1398,(R (R Z7828 u99 99) u116 116),Z1398,Z1398⟩,Z2687,Z5003,(R Z5737 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5872 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1828,(R u64 Z3088 64),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨Z657,Z6448,Z657,Z657⟩,Z2198,Z3545,Z5363⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z7013,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u64 (R u40 Z2474 40) 64),Z3823,(R Z5581 u117 117)⟩,⟨Z1497,Z2830,(R Z5047 u117 117),Z5761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5798 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),Z6046,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1960,(R u64 (R u62 Z3265 62) 64),Z5215⟩,⟨⟨Z882,(R Z6562 u116 116),Z882,Z882⟩,Z2271,Z3613,(R Z5402 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R Z7443 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4171 u20 20) u84 84),Z5687⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5828 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1741,(R u121 Z2957 121),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6232,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,(R u40 Z2053 40),Z3373,Z5279⟩,⟨⟨Z958,Z6664,Z958,Z958⟩,Z2310,Z3707,Z5462⟩,⟨⟨Z1349,Z7684,Z1349,Z1349⟩,(R (R Z2663 u99 99) u116 116),(R Z4936 u127 127),Z5715⟩⟩,⟨⟨⟨Z247,(R Z5848 u117 117),Z247,Z247⟩,Z1773,(R u57 Z3031 57),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6352,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z2138,Z3472,Z5310⟩,⟨⟨Z1108,Z6890,Z1108,Z1108⟩,Z2428,Z3778,(R Z5507 u127 127)⟩,⟨⟨(R u96 Z1427 96),(R Z7838 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2744 u54 54) u61 61),(R Z5011 u127 127),(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),Z5974,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,Z1859,(R (R Z3119 u116 116) u128 128),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z683,(R Z6466 u99 99),Z683,Z683⟩,Z2222,Z3550,Z5371⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z7087,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z3837,(R Z5585 u127 127)⟩,⟨(R u126 Z1536 126),Z2842,(R Z5055 u127 127),(R Z5770 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5806 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z1663 1),(R u57 Z2945 57),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u76 Z470 76),Z6100,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u40 (R u7 Z1981 7) 40),(R u64 (R u62 Z3276 62) 64),(R Z5234 u127 127)⟩,⟨⟨Z909,Z6592,Z909,Z909⟩,(R u76 Z2275 76),Z3647,(R Z5413 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R Z7475 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2608 u116 116),(R (R Z4904 u20 20) u84 84),(R Z5692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5834 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1750,(R u121 Z2961 121),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u76 Z574 76),Z6252,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u57 Z2089 57),Z3386,(R Z5291 u127 127)⟩,⟨⟨Z1041,(R Z6694 u116 116),Z1041,Z1041⟩,(R (R Z2320 u46 46) u61 61),Z3713,(R Z5472 u127 127)⟩,⟨⟨Z1376,(R Z7721 u116 116),Z1376,Z1376⟩,Z2668,Z4947,(R Z5724 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5852 u127 127),Z268,Z268⟩,(R Z1791 u3 3),(R u121 Z3046 121),(R (R (R Z5171 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z625 u15 15),Z6390,(R Z625 u15 15),(R Z625 u15 15)⟩,(R (R Z2162 u46 46) u58 58),Z3501,Z5325⟩,⟨⟨Z1119,Z6897,Z1119,Z1119⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3789,Z5559⟩,⟨(R u96 (R u76 Z1439 76) 96),(R u126 Z2815 126),Z5036,Z5750⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5984,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1871,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6480,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,Z2243,Z3566,(R Z5378 u117 117)⟩,⟨⟨Z1182,(R Z7126 u116 116),Z1182,Z1182⟩,(R u57 Z2518 57),Z3854,Z5661⟩,⟨(R u126 Z1544 126),Z2878,(R (R Z5068 u20 20) u84 84),Z5777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5785 u117 117) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1577 u15 15) u23 23) u32 32),(R u64 (R u40 Z2895 40) 64),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6004 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u126 Z3208 126),Z5197⟩,⟨⟨(R u1 Z814 1),(R Z6508 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2250,Z3589,Z5390⟩,⟨⟨(R u96 (R u87 Z1210 87) 96),(R Z7246 u116 116),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,(R u121 Z2548 121),Z3864,Z5670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5816 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1703 65),(R u121 Z2950 121),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R u76 Z482 76),Z6158,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u7 Z1993 7),Z3322,Z5262⟩,⟨⟨Z915,(R Z6624 u116 116),Z915,Z915⟩,(R u76 Z2281 76),Z3674,Z5426⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z7544 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2620,(R (R Z4915 u20 20) u84 84),(R Z5701 u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z5839 u117 117),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1758,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5147 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z587 76),Z6284,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u121 Z2115 121),Z3430,(R Z5297 u127 127)⟩,⟨⟨Z1079,Z6713,Z1079,Z1079⟩,(R Z2346 u110 110),Z3737,Z5488⟩,⟨⟨Z1392,(R Z7741 u99 99),Z1392,Z1392⟩,Z2678,(R Z4978 u127 127),(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5869 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u40 Z1823 40),(R u121 Z3060 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6424 u99 99),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R Z2188 u110 110),Z3530,Z5357⟩,⟨⟨Z1128,(R Z6975 u99 99),Z1128,Z1128⟩,(R u40 Z2463 40),Z3806,(R Z5577 u117 117)⟩,⟨Z1487,Z2826,(R Z5041 u127 127),Z5758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5789,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u96 Z1637 96),(R (R Z2926 u116 116) u128 128),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z6024 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1949 u46 46) u54 54),(R u64 Z3221 64),Z5203⟩,⟨⟨(R u65 Z854 65),(R Z6526 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2259,Z3596,(R Z5399 u117 117)⟩,⟨⟨Z1235,(R Z7292 u116 116),Z1235,Z1235⟩,(R (R Z2581 u54 54) u58 58),Z3881,Z5678⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5821,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1724,(R u121 Z2954 121),(R (R (R Z5114 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z6208 u99 99),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,(R u40 Z2036 40),Z3341,Z5270⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z6644 u99 99),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R u76 Z2286 76),Z3689,(R Z5453 u127 127)⟩,⟨⟨Z1339,Z7674,Z1339,Z1339⟩,(R (R Z2660 u99 99) u116 116),Z4931,(R Z5706 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5845,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1762,(R u57 Z3021 57),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z6324 u80 80) u99 99),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R u121 Z2125 121),Z3469,Z5305⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6886 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2407,Z3763,(R Z5499 u117 117)⟩,⟨⟨(R u96 Z1421 96),(R Z7829 u99 99),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2735,Z5005,Z5738⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),Z5956,(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u15 15) u23 23)⟩,(R u40 Z1831 40),(R u64 Z3089 64),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6452,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2207,Z3546,Z5366⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z7014 u116 116),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3824,(R Z5582 u117 117)⟩,⟨Z1498,Z2836,(R Z5050 u127 127),Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5799,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u57 Z2939 57),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z440,Z6052,Z440,Z440⟩,(R (R Z1971 u104 104) u110 110),(R u64 (R u62 Z3266 62) 64),Z5220⟩,⟨⟨Z895,Z6572,Z895,Z895⟩,(R u76 Z2272 76),Z3620,Z5403⟩,⟨⟨(R u121 Z1268 121),(R (R Z7466 u80 80) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2596,(R Z4251 u127 127),(R Z5689 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1744,(R u121 Z2958 121),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u76 Z522 76),Z6240,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u40 Z2055 40),Z3382,(R Z5284 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6666 u116 116),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3708,(R Z5463 u127 127)⟩,⟨⟨Z1358,(R Z7710 u116 116),Z1358,Z1358⟩,(R (R Z2664 u99 99) u116 116),Z4941,(R Z5716 u127 127)⟩⟩,⟨⟨⟨Z262,(R (R Z5849 u117 117) u127 127),Z262,Z262⟩,(R Z1787 u3 3),(R u57 Z3032 57),(R (R (R Z5164 u20 20) u84 84) u127 127)⟩,⟨⟨Z599,Z6370,Z599,Z599⟩,(R (R Z2157 u46 46) u58 58),Z3473,(R Z5311 u127 127)⟩,⟨⟨Z1113,Z6893,Z1113,Z1113⟩,(R (R Z2450 u79 79) u127 127),Z3780,(R Z5541 u127 127)⟩,⟨⟨(R u76 Z1430 76),Z7839,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2809 126),Z5014,Z5745⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5976,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z3120 u128 128),(R (R (R Z5186 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6468 u99 99),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R Z2236 u99 99),Z3551,(R Z5372 u127 127)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z7088 u99 99),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u57 Z2509 57),Z3839,(R Z5586 u127 127)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z2848 u23 23),(R Z5056 u127 127),Z5771⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5811 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u1 Z1666 1),(R u57 Z2946 57),(R (R (R Z5101 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z477 76),Z6116,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u40 (R u7 Z1984 7) 40),(R u64 (R u62 Z3278 62) 64),Z5247⟩,⟨⟨(R Z911 u84 84),Z6600,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2276,Z3649,(R (R Z5414 u117 117) u127 127)⟩,⟨⟨(R u121 Z1277 121),(R (R Z7484 u80 80) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2611,(R (R Z4905 u20 20) u84 84),(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5835,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1752,(R u121 Z2962 121),(R (R (R Z5137 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z575 76),Z6260,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u57 Z2095 57),Z3388,Z5292⟩,⟨⟨(R Z1046 u23 23),Z6698,(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2336,Z3715,Z5474⟩,⟨⟨Z1388,Z7722,Z1388,Z1388⟩,Z2669,Z4950,Z5725⟩⟩,⟨⟨⟨Z290,(R Z5858 u117 117),Z290,Z290⟩,Z1818,(R u121 Z3047 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨Z632,(R Z6394 u116 116),Z632,Z632⟩,(R Z2183 u110 110),Z3503,(R Z5326 u127 127)⟩,⟨⟨Z1121,(R Z6899 u116 116),Z1121,Z1121⟩,Z2454,Z3795,Z5561⟩,⟨Z1447,(R u126 Z2816 126),Z5037,(R Z5751 u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z343 7) 40),Z5988,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1879,(R u126 Z3197 126),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z6484,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,Z2244,Z3568,Z5380⟩,⟨⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R Z7130 u99 99),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,(R u121 Z2535 121),Z3858,(R Z5662 u127 127)⟩,⟨(R u126 Z1545 126),(R u40 Z2884 40),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z5778 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5786,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R Z1578 u15 15) u23 23) u32 32),(R u40 Z2897 40),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),Z6008,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1922 u69 69) u117 117),(R (R u126 (R Z3210 u110 110) 126) u128 128),Z5198⟩,⟨⟨(R u1 Z823 1),Z6512,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2253,Z3591,Z5395⟩,⟨⟨(R u87 Z1212 87),Z7247,(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2560,Z3866,(R Z5671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5817,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z1704 65),(R u121 Z2951 121),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨Z485,Z6168,Z485,Z485⟩,(R u7 Z1995 7),Z3324,Z5263⟩,⟨⟨(R Z916 u84 84),Z6628,(R Z916 u84 84),(R Z916 u84 84)⟩,(R u76 Z2283 76),Z3675,(R Z5427 u117 117)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z7554,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2623,(R (R Z4916 u20 20) u84 84),(R Z5703 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5840,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,Z1759,(R u126 (R u121 Z2997 121) 126),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u76 Z588 76),Z6292,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u121 Z2117 121),Z3443,Z5298⟩,⟨⟨Z1082,Z6840,Z1082,Z1082⟩,Z2401,Z3738,Z5491⟩,⟨⟨Z1393,(R Z7819 u99 99),Z1393,Z1393⟩,Z2680,Z4991,Z5735⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5870 u117 117) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u40 Z1824 40),Z3071,(R (R (R Z5177 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6428,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2189,Z3531,Z5361⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6989,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u64 Z2464 64),Z3808,Z5578⟩,⟨Z1495,Z2827,Z5045,Z5759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5795 u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R u96 Z1643 96),(R (R Z2928 u104 104) u128 128),(R (R (R Z5087 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z427 65),Z6028,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1956,Z3231,Z5206⟩,⟨⟨(R u65 Z856 65),Z6532,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2269,Z3608,Z5400⟩,⟨⟨(R u57 Z1239 57),(R (R Z7437 u80 80) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2582 u54 54) u58 58),Z3883,(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5822 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1726,(R u121 Z2955 121),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z6212,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,(R u40 Z2041 40),Z3351,Z5275⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z6646 u99 99) u116 116),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,(R u76 Z2287 76),Z3691,Z5457⟩,⟨⟨Z1340,(R Z7676 u116 116),Z1340,Z1340⟩,(R Z2661 u116 116),Z4932,(R Z5707 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5846 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1763,(R u57 Z3022 57),(R (R (R Z5156 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z6328 u80 80),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u121 Z2126 121),Z3470,(R Z5308 u117 117)⟩,⟨⟨Z1103,Z6888,Z1103,Z1103⟩,Z2412,Z3775,(R Z5502 u127 127)⟩,⟨⟨(R u76 Z1423 76),(R (R Z7832 u99 99) u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R Z2740 u54 54) u61 61),Z5006,(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5960,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u40 Z1836 40),(R Z3095 u58 58),(R (R (R Z5182 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6460,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2210,Z3547,Z5367⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z7032 u116 116),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),Z3830,(R (R Z5583 u117 117) u127 127)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z2837,(R Z5052 u117 117),(R Z5767 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5800,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u57 Z2940 57),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z459,Z6090,Z459,Z459⟩,(R (R Z1974 u104 104) u110 110),(R u64 (R u62 Z3267 62) 64),(R Z5221 u127 127)⟩,⟨⟨Z897,(R Z6576 u99 99),Z897,Z897⟩,Z2273,Z3642,Z5406⟩,⟨⟨(R u121 Z1270 121),(R (R Z7470 u80 80) u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2605,(R Z4691 u127 127),Z5690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5831 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1746,(R u121 Z2959 121),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u76 Z529 76),Z6244,(R u76 Z529 76),(R u76 Z529 76)⟩,Z2083,Z3384,Z5285⟩,⟨⟨Z1023,(R Z6668 u116 116),Z1023,Z1023⟩,(R (R Z2318 u46 46) u61 61),Z3710,Z5466⟩,⟨⟨Z1363,(R (R Z7716 u99 99) u116 116),Z1363,Z1363⟩,(R Z2665 u99 99),Z4942,Z5719⟩⟩,⟨⟨⟨Z265,Z5850,Z265,Z265⟩,(R Z1788 u3 3),(R u57 Z3033 57),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z606,(R Z6374 u99 99),Z606,Z606⟩,(R (R Z2159 u46 46) u58 58),Z3475,(R Z5312 u127 127)⟩,⟨⟨Z1114,(R Z6894 u99 99),Z1114,Z1114⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3782,Z5549⟩,⟨⟨(R u96 (R u76 Z1432 76) 96),(R Z7851 u116 116),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,(R u126 Z2812 126),Z5019,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5980,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z3123 u116 116) u128 128),(R (R (R Z5187 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6472,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R Z2239 u99 99),Z3563,Z5375⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z7092,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u57 Z2512 57),Z3840,Z5656⟩,⟨(R u126 (R u96 Z1541 96) 126),(R u87 Z2858 87),(R (R Z5057 u20 20) u84 84),Z5772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5812 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z1672 1),(R u57 Z2947 57),(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u76 Z478 76),Z6124,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u40 (R u7 Z1986 7) 40),(R u64 (R Z3289 u32 32) 64),Z5252⟩,⟨⟨(R Z912 u84 84),(R Z6604 u99 99),(R Z912 u84 84),(R Z912 u84 84)⟩,(R u76 Z2277 76),Z3651,Z5415⟩,⟨⟨Z1288,(R Z7485 u80 80),Z1288,Z1288⟩,(R Z2612 u116 116),(R (R Z4906 u20 20) u84 84),Z5696⟩⟩,⟨⟨⟨Z141,(R Z5836 u127 127),Z141,Z141⟩,Z1754,(R u121 Z2963 121),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u76 Z580 76),Z6264,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u57 Z2100 57),Z3390,(R Z5294 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6704 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2339,Z3716,Z5479⟩,⟨⟨Z1389,(R Z7728 u116 116),Z1389,Z1389⟩,Z2671,(R Z4951 u127 127),(R Z5731 u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5859 u117 117) u127 127),Z291,Z291⟩,(R u40 Z1819 40),(R u121 Z3048 121),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨Z635,Z6400,Z635,Z635⟩,(R Z2185 u110 110),Z3505,(R Z5339 u127 127)⟩,⟨⟨Z1124,Z6900,Z1124,Z1124⟩,(R u40 Z2459 40),Z3801,Z5563⟩,⟨Z1461,(R u126 Z2818 126),(R Z5038 u117 117),(R Z5752 u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z344 7) 40),Z5992,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,Z1894,(R u126 Z3199 126),(R (R (R Z5191 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),(R Z6488 u116 116),(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,Z2245,Z3569,(R Z5381 u127 127)⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R Z7191 u80 80),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u121 Z2541 121),Z3859,Z5663⟩,⟨(R u126 Z1546 126),Z2885,(R (R Z5070 u20 20) u84 84),(R Z5782 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15735 ok15735)
