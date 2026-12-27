import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s15471 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 855785095410728998) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12282388627) (lf 974947) (lf 126456320278586)) (node (lf 14295474325) (lf 106115691389105) (lf 3162371) (lf 134704671146006)) (node (lf 6936696433977169445004) (lf 6375989319) (lf 3539301) (lf 16443572440)) (node (lf 126455515504802) (lf 193520355475488) (lf 1409068) (lf 891813890684928012))) (node (node (node (lf 10000343173) (lf 127555698294832) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651925158) (lf 1859795) (lf 136354072559706)) (node (lf 14563860617) (lf 15235326147) (lf 3227925) (lf 1130514567882424352)) (node (lf 10805829787) (lf 119311307530389) (lf 3449251) (lf 828752500516749320)) (node (lf 12550791331) (lf 59930162520133) (lf 119858981978166) (lf 972885281584218132))) (node (node (node (lf 11610988677) (lf 127556637884486) (lf 11610988677) (lf 11610988677)) (lf 12819325083) (lf 16712130791) (lf 1130514566271811592)) (node (lf 1269787) (lf 1026937276495052932) (lf 3522857) (lf 1130514568285077542)) (node (lf 106113677910173) (lf 104576584825608357357961242) (lf 94568469331996) (lf 1071957875511640072)) (node (lf 12684992653) (lf 131407277777063) (lf 126456722931776) (lf 828753601639006240))) (node (node (lf 10134659219) (lf 106115691405471) (lf 1121530463204868280) (lf 134704671064076)) (node (lf 981886983952621714) (lf 1486246156383641666) (lf 3424597) (lf 16846094520)) (node (lf 6778363941) (lf 14832853205) (lf 8486367050803601473564) (lf 8191020978444014092300)) (node (lf 1564847) (lf 7315742821) (lf 2031736) (lf 1044931881579446308)))) (node (node (node (node (lf 1335443) (lf 118759605190694) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 111830139851395718072385586) (lf 119859653066816)) (node (lf 1237015) (lf 869299194305118384) (lf 3318163) (lf 1130494776270176282)) (node (lf 8117414155484147122316) (lf 696403) (lf 3391851) (lf 5460866824533992112136)) (node (lf 3288653861) (lf 7181475939) (lf 100067101294636) (lf 828747003763834900))) (node (node (node (lf 11074117765) (lf 972888581998198832) (lf 11074117765) (lf 11074117765)) (lf 9076653868811560468630) (lf 991349) (lf 1130480481410842632)) (node (lf 14563844233) (lf 14161633475) (lf 3162395) (lf 1130500274499485732)) (node (lf 10671579287) (lf 9003002018649834406036) (lf 3187075) (lf 7231871349203642138632)) (node (lf 128654538801314) (lf 13134604257418382180388) (lf 136351656640566) (lf 972874286601994262))) (node (node (node (lf 1433759) (lf 127558248497246) (lf 1433759) (lf 1433759)) (lf 12685107357) (lf 2039929) (lf 1130534357481406472)) (node (lf 102815008792731) (lf 843847) (lf 3359035) (lf 1130534359494672422)) (node (lf 1335331) (lf 9224371956933029675210) (lf 119857237147676) (lf 127557845450760)) (node (lf 846773498580074636) (lf 8781695141208057757862) (lf 125358553464916) (lf 882806692772347936))) (node (node (lf 10403111059) (lf 105015911309471) (lf 2056427) (lf 1130494775867523092)) (node (lf 15944730714125) (lf 128657491845314) (lf 3359067) (lf 138004280098878)) (node (lf 125355869642914) (lf 14832803997) (lf 8486457122796149047324) (lf 7231817308207136849932)) (node (lf 16040583343) (lf 61030076833871) (lf 116560447045686) (lf 999900283352629284)))) (node (node (node (node (lf 1089541) (lf 972881984257245222) (lf 1089541) (lf 1089541)) (lf 101717107957927) (lf 2007219) (lf 128655746220096)) (node (lf 12282224791) (lf 869298094524989600) (lf 3195149) (lf 138003206062106)) (node (lf 2214846487) (lf 14295916739) (lf 3309935) (lf 5682263782215928414216)) (node (lf 162730942447652) (lf 15369789635) (lf 8486457131592242069548) (lf 828750302298767380))) (node (node (node (lf 1122313) (lf 891817192172601406) (lf 1122313) (lf 1122313)) (lf 16711688377) (lf 2007269) (lf 1130491476527284232)) (node (lf 14564139169) (lf 6778691653) (lf 3440925) (lf 1130525563267301412)) (node (lf 14966579351) (lf 6375923735) (lf 3416479) (lf 972874285662470152)) (node (lf 1417261) (lf 1099005867797004452) (lf 119859250413626) (lf 7231844337501482516506))) (node (node (node (lf 3288473613) (lf 999917877283504190) (lf 3288473613) (lf 3288473613)) (lf 864795044787617948) (lf 25233924212) (lf 1130491476795719692)) (node (lf 120409073885339) (lf 15436669122) (lf 3440961) (lf 134704671359024)) (node (lf 12013838499) (lf 9224371956382669815962) (lf 136349911810076) (lf 6051198665889813790732)) (node (lf 4228243495) (lf 15638257893) (lf 126458467762266) (lf 972886381901168672))) (node (node (lf 14161240211) (lf 864796144030826654) (lf 893021) (lf 134704671129620)) (node (lf 10478164980977407000588) (lf 13624713357) (lf 3440993) (lf 134704671539270)) (node (lf 1368103) (lf 6376087631) (lf 125354795368476) (lf 7231844329804901122060)) (node (lf 11215908654132681342992) (lf 16040911023) (lf 126456051843126) (lf 972885282657959972)))) (node (node (node (node (lf 1409392645) (lf 127557845696550) (lf 1409392645) (lf 1409392645)) (lf 101717107859607) (lf 2023603) (lf 128657088397396)) (node (lf 14563860629) (lf 5033746499) (lf 3211535) (lf 1130494776672829472)) (node (lf 4228112411) (lf 981901281160872082) (lf 3252619) (lf 828747002958528520)) (node (lf 15772016813) (lf 15504007331) (lf 128654404042796) (lf 828753600833699860))) (node (node (node (lf 1206980094371930116) (lf 127556503666756) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1414197357163462682) (lf 991351) (lf 138001058430984)) (node (lf 972878685320429716) (lf 15369674949) (lf 3244321) (lf 134702523793446)) (node (lf 2214846493) (lf 16644776148) (lf 3383707) (lf 909828288926007304)) (node (lf 12685025453) (lf 61029808136231) (lf 1523770) (lf 882806692369694746))) (node (node (node (lf 1204243) (lf 999917877820375110) (lf 1204243) (lf 1204243)) (lf 35738356211759) (lf 136904835801273) (lf 134702523580428)) (node (lf 837756402579759250) (lf 22012264456) (lf 3162443) (lf 1130534360165761072)) (node (lf 15235080355) (lf 6241869853) (lf 100066027552796) (lf 7010429357724455305228)) (node (lf 11879702695) (lf 136355080093924) (lf 1867876) (lf 1044926384021225508))) (node (node (lf 10537312403) (lf 175926223028272) (lf 2007261) (lf 1130494776001740822)) (node (lf 103914386186389) (lf 120959836651660) (lf 3391845) (lf 1130525565817438282)) (node (lf 30239724199971) (lf 14967062686) (lf 105564659515436) (lf 7305658327697637818380)) (node (lf 105564995961004) (lf 1958065) (lf 105565599039546) (lf 828759099599880230))))) (node (node (node (node (node (lf 1204357) (lf 882806693175001126) (lf 1204357) (lf 1204357)) (lf 12550824099) (lf 974931) (lf 128655343566906)) (node (lf 14295408773) (lf 106115691389089) (lf 3195139) (lf 1130525562327777302)) (node (lf 8117288054694580748428) (lf 7449731143) (lf 3359079) (lf 16846225624)) (node (lf 126456052375714) (lf 23623073824) (lf 7084369473998944649260) (lf 127555697999884))) (node (node (node (lf 11074084997) (lf 972881984928333872) (lf 11074084997) (lf 11074084997)) (lf 9076653869361651925142) (lf 1859763) (lf 126459138850916)) (node (lf 12416458901) (lf 13624729795) (lf 3162391) (lf 134704671227936)) (node (lf 10805829783) (lf 117112149942421) (lf 3473785) (lf 972867688592605192)) (node (lf 15772115119) (lf 13134604257418382426180) (lf 125356540198966) (lf 999917874464931860))) (node (node (node (lf 11611119757) (lf 127556906319946) (lf 11611119757) (lf 11611119757)) (lf 9224227824150620029082) (lf 16712130743) (lf 134704671031304)) (node (lf 50031738724379) (lf 1630279) (lf 3309873) (lf 134704671277094)) (node (lf 12953329823) (lf 122610245066955) (lf 100066027552796) (lf 972881982243979272)) (node (lf 103915728511141) (lf 135805324288199) (lf 128655746220096) (lf 1044926383752790048))) (node (node (lf 10403094675) (lf 106115691372719) (lf 1007723) (lf 1130525561656688652)) (node (lf 1286173) (lf 14698504387) (lf 3473749) (lf 138003608961118)) (node (lf 125905692565667) (lf 1810651) (lf 9150449837458353291292) (lf 1044916486805815308)) (node (lf 1958063) (lf 7315742765) (lf 8043618185729653817398) (lf 882806693040783396)))) (node (node (node (node (lf 1597587) (lf 999900283486847014) (lf 1597587) (lf 1597587)) (lf 30239992635415) (lf 2023669) (lf 8486529200181396406336)) (node (lf 3691175955) (lf 869299194305118368) (lf 3547567) (lf 1130500273828397082)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 3441003) (lf 5682227753418909384712)) (node (lf 2617548809) (lf 7181492323) (lf 102266124582956) (lf 7231817312605183361044))) (node (node (node (lf 11074183301) (lf 999917876343980080) (lf 11074183301) (lf 11074183301)) (lf 12953526455) (lf 958565) (lf 1130484879457419272)) (node (lf 14564139157) (lf 15235375299) (lf 3244315) (lf 134702523777060)) (node (lf 12819095707) (lf 9002984002601856041108) (lf 3219847) (lf 972868788104249352)) (node (lf 128655344124076) (lf 128108474425541) (lf 1490998) (lf 127555698081814))) (node (node (node (lf 1425566) (lf 130857454469230) (lf 1425566) (lf 1425566)) (lf 12953559213) (lf 206716307161204) (lf 1103463281961631756)) (node (lf 120407194837147) (lf 1630402) (lf 3391803) (lf 1130507971886301232)) (node (lf 2617548835) (lf 9224371956933029675162) (lf 125354795368476) (lf 5534689831825006821388)) (node (lf 1433647) (lf 9076843046387410583718) (lf 126458065109076) (lf 891813892027105312))) (node (node (lf 12013723795) (lf 864796144299327662) (lf 2056411) (lf 1130500273425743892)) (node (lf 18143888187405) (lf 1663173) (lf 3391835) (lf 1130534361105285182)) (node (lf 1026915284114751620) (lf 1810589) (lf 116558702215196) (lf 7305604284502109274124)) (node (lf 1450033) (lf 1648378493358686254) (lf 119858981978166) (lf 127555698196516)))) (node (node (node (node (lf 872488965) (lf 972886382303821862) (lf 872488965) (lf 872488965)) (lf 105015777091751) (lf 2056439) (lf 136352327729216)) (node (lf 100066162565266) (lf 1597507) (lf 3244301) (lf 1130525562596212762)) (node (lf 4228128799) (lf 14295916691) (lf 3482023) (lf 5903624711100845686792)) (node (lf 162730271342600) (lf 15369789603) (lf 116559775957036) (lf 7231844334202947633172))) (node (node (node (lf 139273) (lf 127556101013566) (lf 139273) (lf 139273)) (lf 136352328261814) (lf 2007253) (lf 1130493675550572552)) (node (lf 14564139145) (lf 14295802051) (lf 3490077) (lf 138004279885860)) (node (lf 14966841503) (lf 1540295950055653446) (lf 3441021) (lf 1044931879700398088)) (node (lf 26941055082509) (lf 1099004218327990436) (lf 125356808634426) (lf 7305631313796454940698))) (node (node (node (lf 2214731785) (lf 127557845893182) (lf 2214731785) (lf 2214731785)) (lf 1564735) (lf 136905775456473) (lf 1130493675819008012)) (node (lf 102815008776339) (lf 4765294601) (lf 3522881) (lf 138003206242352)) (node (lf 15235063971) (lf 1810525) (lf 1277980) (lf 6124985642184786214924)) (node (lf 7449468967) (lf 136904835916005) (lf 1785946) (lf 999917875270238240))) (node (node (lf 7748434236364146507923) (lf 860289795624386718) (lf 1711434936395595868) (lf 1130488178931875862)) (node (lf 88521223397525) (lf 1810629) (lf 3490145) (lf 1130525565549002822)) (node (lf 3691307043) (lf 6376087583) (lf 128653330300956) (lf 7305631306099873546252)) (node (lf 11879702701) (lf 131407344877742) (lf 128655075131446) (lf 972886382169604132)))) (node (node (node (node (lf 2483134469) (lf 882806693846089776) (lf 2483134469) (lf 2483134469)) (lf 135802102669479) (lf 2056419) (lf 125358956118106)) (node (lf 12416458903) (lf 13356277955) (lf 3244303) (lf 1130500274231050272)) (node (lf 6375596059) (lf 12544308438262509879364) (lf 3375481) (lf 972862191034384392)) (node (lf 12550774947) (lf 15772442819) (lf 102266795671606) (lf 1044926382947483668))) (node (node (node (lf 1206988890464952324) (lf 909835988728627270) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12819341499) (lf 8121147447) (lf 1130507969201946632)) (node (lf 972878684649324680) (lf 14295801989) (lf 3277089) (lf 138001058676774)) (node (lf 4362346525) (lf 1794139) (lf 94568469331996) (lf 118759604944904)) (node (lf 11879686285) (lf 13208400242012121219110) (lf 116561118134336) (lf 891813891624452122))) (node (node (node (lf 1543675923) (lf 127557845958726) (lf 1543675923) (lf 1543675923)) (lf 11732417495893667069982) (lf 1121531563521933528) (lf 138001058463756)) (node (lf 981871590655615122) (lf 1663051) (lf 3195211) (lf 138001461477438)) (node (lf 1466531) (lf 761941) (lf 102265050841116) (lf 7231790286609372577804)) (node (lf 12819243183) (lf 13355992207901063921738) (lf 1884262) (lf 828759099465662500))) (node (node (lf 14295408787) (lf 175926223028256) (lf 2007229) (lf 1130500273559961622)) (node (lf 103914654638221) (lf 5302214727) (lf 3424613) (lf 1130534361910591562)) (node (lf 10847144912193109418018) (lf 1826974) (lf 119858310889516) (lf 1044926382410612748)) (node (lf 3959873587) (lf 1908913) (lf 116560715481146) (lf 7305703377987562766374))))) (node (node (node (node (node (lf 1335429) (lf 891813892429758502) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 1007715) (lf 136351925076026)) (node (lf 117108525670533) (lf 106115691323553) (lf 3227907) (lf 1130491477735243802)) (node (lf 8117414157133615939732) (lf 7449862223) (lf 3457383) (lf 138004280361054)) (node (lf 126456052433063) (lf 1859683) (lf 8412535047308448284716) (lf 972885281047347212))) (node (node (node (lf 13221568645) (lf 972885283463266352) (lf 13221568645) (lf 13221568645)) (lf 9076626847213796245654) (lf 1728691) (lf 128658162139236)) (node (lf 14563942549) (lf 14161600707) (lf 3227927) (lf 1130525562998865952)) (node (lf 12819112095) (lf 119311307415701) (lf 3506553) (lf 1044925282630533128)) (node (lf 15772115107) (lf 13134604257418382426148) (lf 126456051843126) (lf 828752501456273430))) (node (node (node (lf 94568470126724) (lf 15571026104) (lf 94568470126724) (lf 94568470126724)) (lf 12953559227) (lf 16577781943) (lf 138003205914632)) (node (lf 10404224882845128286226) (lf 581699) (lf 3359031) (lf 1130525563401519142)) (node (lf 12953329821) (lf 122610245001371) (lf 102265050841116) (lf 972888579313844232)) (node (lf 97318390243469) (lf 128108608413863) (lf 1572928) (lf 972874287273082912))) (node (node (lf 12013707411) (lf 106115691372703) (lf 1007707) (lf 1130488178797658132)) (node (lf 18143888236565) (lf 15772246211) (lf 3490133) (lf 16443572408)) (node (lf 125905692565637) (lf 14832853149) (lf 105563585773596) (lf 8781316788803793485836)) (node (lf 12819226791) (lf 7315693613) (lf 102266795671606) (lf 891813892295540772)))) (node (node (node (node (lf 1597603) (lf 127555698212902) (lf 1597603) (lf 1597603)) (lf 34638307581975) (lf 2007267) (lf 125357211287616)) (node (lf 1252030385236402194) (lf 869299194305052832) (lf 3383707) (lf 1130507970409906202)) (node (lf 1302559) (lf 745555) (lf 3457387) (lf 5903588682303826657288)) (node (lf 3288653833) (lf 15504023779) (lf 8486367059599694495788) (lf 7305604288900155785236))) (node (node (node (lf 13221666949) (lf 127557845778480) (lf 13221666949) (lf 13221666949)) (lf 136902151184567) (lf 958549) (lf 1130485978969063432)) (node (lf 12416458889) (lf 8338874188302428700867) (lf 3277083) (lf 138001058660388)) (node (lf 14966579355) (lf 9003002017000365523092) (lf 3375485) (lf 1044926382142177288)) (node (lf 128655344107682) (lf 128108474179749) (lf 105565599039546) (lf 972885281718435862))) (node (node (node (lf 1140957193) (lf 972885284402790462) (lf 1140957193) (lf 1140957193)) (lf 12953559197) (lf 206716307161204) (lf 1130484879725854732)) (node (lf 102814874558611) (lf 15436669122) (lf 3277119) (lf 1130512369932877872)) (node (lf 11208532131) (lf 9224371956933029609626) (lf 126454307012636) (lf 5682263784414951669772)) (node (lf 4228259887) (lf 9076870068535266164902) (lf 128657088397396) (lf 127555698163744))) (node (node (lf 14161207443) (lf 864796144299327646) (lf 2056379) (lf 134702523645972)) (node (lf 10478164982626875818004) (lf 1810635) (lf 3318163) (lf 134704671522884)) (node (lf 125355399856260) (lf 1826911) (lf 119857237147676) (lf 972862191302819852)) (node (lf 4362477615) (lf 16040943847) (lf 8634103147273783115830) (lf 1071957877390688292)))) (node (node (node (node (lf 1409359877) (lf 972888581327110182) (lf 1409359877) (lf 1409359877)) (lf 105015777091735) (lf 2023651) (lf 125358553464916)) (node (lf 10805764245) (lf 4765294659) (lf 3260685) (lf 1130534358689366042)) (node (lf 6375612447) (lf 14698569923) (lf 3359091) (lf 1044916486537379848)) (node (lf 162730942447624) (lf 15772475619) (lf 119858310889516) (lf 7305631310497920057364))) (node (node (node (lf 1122436) (lf 909834889216999492) (lf 1122436) (lf 1122436)) (lf 1414197357364863026) (lf 2023543) (lf 1130494775062216712)) (node (lf 828750302433935496) (lf 15369543875) (lf 3178785) (lf 1130534359360454692)) (node (lf 8191210140627843104918) (lf 1540295949250248726) (lf 3473789) (lf 855785093397463048)) (node (lf 59926672416781) (lf 1099005867796758692) (lf 126456320278586) (lf 972865490777276442))) (node (node (node (lf 3288473609) (lf 972886384317087812) (lf 3288473609) (lf 3288473609)) (lf 35738356244535) (lf 136905775456441) (lf 1130494775330652172)) (node (lf 120409073901723) (lf 22012280900) (lf 3547567) (lf 1130525564072607792)) (node (lf 1368227) (lf 761947) (lf 7822239228152575868956) (lf 6493920523659648335884)) (node (lf 7449600047) (lf 16712016103) (lf 126459138850916) (lf 828753601907441700))) (node (node (lf 1220629) (lf 1581121) (lf 2056413) (lf 1130491477466808342)) (node (lf 88521223397517) (lf 1613965) (lf 3514795) (lf 1130534361642156102)) (node (lf 3691372583) (lf 778319) (lf 136349911810076) (lf 972865489837752332)) (node (lf 12953460911) (lf 1958121) (lf 136351656640566) (lf 999917875538673700)))) (node (node (node (node (lf 4630618117) (lf 891813893100847152) (lf 4630618117) (lf 4630618117)) (lf 105015642841239) (lf 2056403) (lf 126458467762266)) (node (lf 14563942551) (lf 13624713411) (lf 3260687) (lf 134702523744288)) (node (lf 4228112407) (lf 12544308438262509879316) (lf 3408249) (lf 828750301493461000)) (node (lf 15772000419) (lf 8634112179769926238370) (lf 105565330604086) (lf 1044931880505704468))) (node (node (node (lf 95118293049477) (lf 118760544862278) (lf 95118293049477) (lf 95118293049477)) (lf 12685107379) (lf 974951) (lf 1130511267736879112)) (node (lf 972878685320429704) (lf 15369543813) (lf 3260711) (lf 1130507971215212582)) (node (lf 10625612834976808796176) (lf 52232909840411) (lf 6715389547731715719196) (lf 999900281473581064)) (node (lf 12684992677) (lf 13208400238163494748198) (lf 119859653066816) (lf 127555698114586))) (node (node (node (lf 1812111379) (lf 127558248759390) (lf 1812111379) (lf 1812111379)) (lf 106115691405495) (lf 1121531563521933496) (lf 1130512367516958732)) (node (lf 981886983952629915) (lf 58829979639883) (lf 3375445) (lf 138002266783818)) (node (lf 1859747) (lf 761885) (lf 7822284264148849655836) (lf 7305577262904345001996)) (node (lf 16040468655) (lf 16040943819) (lf 136355146301546) (lf 7305703376888051138596))) (node (node (lf 117108525670547) (lf 175926222913568) (lf 1810621) (lf 138001058545686)) (node (lf 103914386137229) (lf 6375989323) (lf 3457381) (lf 134705074339934)) (node (lf 127005875298467) (lf 14967062686) (lf 125355869110316) (lf 972874285930905612)) (node (lf 12550856883) (lf 15973810352) (lf 119859250413626) (lf 972874287675736102))))) (node (node (node (node (node (lf 1597573) (lf 909828290939273254) (lf 1597573) (lf 1597573)) (lf 837769598262853778) (lf 811091) (lf 116561118134336)) (node (lf 954848892909928580) (lf 106115557171377) (lf 3285391) (lf 1130493676758532122)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3539303) (lf 1130534363252768862)) (node (lf 1035927981531652258) (lf 6913040483) (lf 8633895976193365557292) (lf 127557845483532))) (node (node (node (lf 10000375941) (lf 972886382974910512) (lf 10000375941) (lf 10000375941)) (lf 9076653869361651826838) (lf 9224480056518695862450) (lf 136354877866086)) (node (lf 12416360585) (lf 15235342531) (lf 3277079) (lf 1130494776941264932)) (node (lf 14966595743) (lf 9003002018649834406084) (lf 3539321) (lf 828753600028393480)) (node (lf 102266259734690) (lf 13134604253569890156580) (lf 128655075131446) (lf 828753600967917590))) (node (node (node (lf 1216014783430770704) (lf 130856380727406) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12685107373) (lf 136356019617974) (lf 1130525561388253192)) (node (lf 10404368998033204142098) (lf 647239) (lf 3522871) (lf 138004279902246)) (node (lf 105563922088092) (lf 120410684874907) (lf 105563585773596) (lf 999917873659625480)) (node (lf 103915460010125) (lf 9076870068535266394310) (lf 119860995244116) (lf 1044931881311010848))) (node (node (lf 14161191059) (lf 105015911309487) (lf 1007675) (lf 1130491477332590612)) (node (lf 18143888236557) (lf 15772377291) (lf 3359063) (lf 1130525565012131902)) (node (lf 94569074278532) (lf 1810645) (lf 8043735265026314502172) (lf 828747003226963980)) (node (lf 16040452263) (lf 1957999) (lf 105565330604086) (lf 118759605174308)))) (node (node (node (node (lf 106663500726404) (lf 1071957877524906022) (lf 106663500726404) (lf 106663500726404)) (lf 11437512784544503578662) (lf 2007251) (lf 126456722931776)) (node (lf 12282159251) (lf 869299194036617376) (lf 3178765) (lf 1130514567479771162)) (node (lf 2214846491) (lf 14698586323) (lf 3285391) (lf 1044912088490803208)) (node (lf 3288637449) (lf 15772459235) (lf 105564659515436) (lf 972862191839690772))) (node (node (node (lf 13221798021) (lf 882809992917844030) (lf 13221798021) (lf 13221798021)) (lf 16711622839) (lf 2040053) (lf 1130488177992351752)) (node (lf 14563942537) (lf 1613893) (lf 3391773) (lf 134704671260708)) (node (lf 12819095703) (lf 9003002018649834291348) (lf 3391869) (lf 828759097586614280)) (node (lf 128655344124066) (lf 1099005867797004484) (lf 116560715481146) (lf 828750302701420570))) (node (node (node (lf 2214731789) (lf 972886383914434622) (lf 2214731789) (lf 2214731789)) (lf 12684992669) (lf 206716307161204) (lf 1130488178260787212)) (node (lf 120407060603027) (lf 1884359) (lf 3375425) (lf 1130514568956166192)) (node (lf 1351843) (lf 9224362949183415074970) (lf 128653330300956) (lf 5903624713299868942348)) (node (lf 7449485359) (lf 9076870067985174806694) (lf 1736788) (lf 972885282389524512))) (node (node (lf 12013756563) (lf 864796144299262110) (lf 1007725) (lf 138001058529300)) (node (lf 10478164982626875817996) (lf 1663117) (lf 3408225) (lf 1130525565414785092)) (node (lf 125355869642884) (lf 778331) (lf 8486529180390187106332) (lf 828750301761896460)) (node (lf 4362477613) (lf 16040943791) (lf 125356540198966) (lf 972881984123027492)))) (node (node (node (node (lf 2483101701) (lf 999917875672891430) (lf 2483101701) (lf 2483101701)) (lf 135802505339063) (lf 2023635) (lf 126458065109076)) (node (lf 12416376981) (lf 5033730115) (lf 3162383) (lf 1130493677161185312)) (node (lf 2080595991) (lf 14698569875) (lf 3391859) (lf 5903651732698609958920)) (node (lf 12550791341) (lf 15504007363) (lf 126455380754476) (lf 972865490374623252))) (node (node (node (lf 9887652997286160605188) (lf 999906881764573252) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11585104751532957909018) (lf 8121147495) (lf 1130500272620437512)) (node (lf 972865490509791368) (lf 125908377182403) (lf 3211553) (lf 1130500274633703462)) (node (lf 1318945) (lf 16711885013) (lf 3506557) (lf 891813890416492552)) (node (lf 11879686309) (lf 1892455) (lf 128655343566906) (lf 828753601236353050))) (node (node (node (lf 3288604689) (lf 999917877686157380) (lf 3288604689) (lf 3288604689)) (lf 35738356244527) (lf 136905775325369) (lf 1130500272888872972)) (node (lf 120409073868947) (lf 180324605132808) (lf 3457353) (lf 138004279984176)) (node (lf 12013854883) (lf 6241869909) (lf 8412535038512355262492) (lf 828743704692031500)) (node (lf 1450159) (lf 16712016101) (lf 136354743648356) (lf 972868789983297572))) (node (node (lf 1243008891726479364) (lf 35738356162593) (lf 2056381) (lf 1130493676490096662)) (node (lf 86322065875085) (lf 1810573) (lf 3375461) (lf 134704671572042)) (node (lf 6912663591) (lf 1827034) (lf 100067101294636) (lf 828753600296828940)) (node (lf 12953460909) (lf 16040927409) (lf 8633941019886220738618) (lf 127557845680164)))) (node (node (node (node (lf 9463472261) (lf 118759605272624) (lf 9463472261) (lf 9463472261)) (lf 7010591510958326464662) (lf 2056371) (lf 128657491050586)) (node (lf 12416376969) (lf 14161584323) (lf 3293455) (lf 1130507970812559392)) (node (lf 6375858207) (lf 119311307530437) (lf 3424633) (lf 1044923083607244808)) (node (lf 15772115117) (lf 1876069) (lf 116560447045686) (lf 127555698065428))) (node (node (node (lf 10537246853) (lf 999907981276201030) (lf 10537246853) (lf 10537246853)) (lf 12685107355) (lf 7986798647) (lf 1130512367248523272)) (node (lf 972878685320413320) (lf 125908377182341) (lf 3457321) (lf 1130512369261789222)) (node (lf 10805829789) (lf 104576584825608357357961290) (lf 7084324429206577840156) (lf 127555697967112)) (node (lf 11611185293) (lf 128108608643271) (lf 125357211287616) (lf 999917874867585050))) (node (node (lf 1812127763) (lf 106115691405487) (lf 1121531563521802424) (lf 1130514566540247052)) (node (lf 981886983818403986) (lf 1486237360290619458) (lf 3391829) (lf 16443441336)) (node (lf 1351717) (lf 6241820701) (lf 8412580074508629049372) (lf 972858892767887372)) (node (lf 1433767) (lf 1126030764498763978) (lf 1917034) (lf 972874287541518372))) (node (node (lf 10537312389) (lf 106115691421857) (lf 137455329837244) (lf 1130514567211335702)) (node (lf 121506572181645) (lf 7449731147) (lf 3506533) (lf 138003609223262)) (node (lf 100067236438178) (lf 23623090268) (lf 126455380754476) (lf 1044931879968833548)) (node (lf 12282388643) (lf 1007735) (lf 125356808634426) (lf 1044931881713664038))))))
set_option maxRecDepth 524288 in
private def p15471 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18443538017031e1adc0fc893903620fa432a4669837e0112308c2590d1209d4029804903da1adc48981f90caa06c4301c01307d115ce024846b083e106c209846911ee23d436486c507e604cc11486bd128a09dc30882dd0d6e1b0449b887f0795052612c818d029212f6345817b831624bc3434149831a05240c586688293043449584a70a1e014c0c5814902f6074c35483f7125e1aca0a4c04908d211b40a443e981ce00da0bdc49d021a011c25e804908d611a4236817b076e0fcc35483e90c3e180c06185728d5324bc35a466980921aa2255c4ab08ee11d409b8259020e062c0c680490d5201240dd44ab88ee11d409b8259020e038c0298089021a1a2402f892b094e12942878519093a12ac06280c70cd20bbc3604669821a107c209833d0d8a04cc11486bd0c22095c16e804684b3107c20988b1025604b44a18259123a08a436284b786de251212cc943025a096448e86c484b3250c090812b021a0124235846908da247447f86bd0d3223d407b8901035e06c4004814f01be1a9c07182590a56124401b86550376063c35b4259893212dc0238259027903de00980150caa03dc33448f588d611a447a4949925e19da4a1c943128f01240c6818b0d511bd618286f49287062c4a1494588d617aa382c3fb0e09250e49783fb0d65250649786968dd31b2c1fd86e8927f1b2c106867a917b11b40ed89028907000402388bd09051aa6234846d117e1aa210ac215120924be0a7892e927b0ba4367493b829e05b249cc1cb037711a423681bb035524de47b83f70d91238e4718046926b00a40df8933829e059a498c499008d23fe029804d0d3223fc32a492f88d211b40db81ac925b038c09e4213829a084a333c02b0ccd24ae02f808c86830d54186836f068124a6236812b03b609ba136c26d00c6042a493c1ef04f924960d88900924711dc234846d1243072448fc1d7035d2476234846d1221132e29884ca9237014c088813d011a130c25c4919804200d248bc29b059524560e281f89227071447344d18a3e1342488c15503be06ba487c1d902fd1136226890d88e61474298852e897f144c25f490b83be05fa484c003003e042c06f490789e20e02482c46d050209aa275c53109d5132623485de891b1234264451f8a42147a43cc49f008d137e29884de8c2309d430888788bef11a423685f70c2311a448282550c21241623485f2920311a42368900920704ac1394901835a06ac004804904d923fe09080f4916304a445840f788d611b403180f701bd21de43b862e91eb0c0417e88f48ceb063c353467380c622da333c14d02cd199633386650c9a0394327466581d6039c33246678cce1a140748650822f045c339810f0ce923f602a80510c5123ee0c4818d0c6518fe23584690c8221fc31f48f9919211b423481e1035e00140a786a7031e00d431a48f788d611a417f830311eb1b0443f86be91e702b431a48ed80b2017c47648f188d60cc41be86c491df015402882ef0c5123b645b86888cbb11ac234887f05de1972475c05700aa18c208bc111022e1a1245cc46d083e104c09288b9044a09ca474c52b0921219e204847310ce1452473c0290089239608780e7008e00e4471c4970a52123a470c01f008905260a481ae91bf11dc236841f08260894148826a91bb11ac1be48db83c200240d748d983c206ba46bc0f50d352356235846905fe0c0c469c6cf10fe1b32468c87f0de5233e46188b4919b008c01a4487890e011a261c5190949121e243849c8913079402541f1808e127c0f884890985232e29484a284270794109817e9193079446444ad8a1e12b2464c46d08d205540d748c7803e00d2243c487094e0232462c117011903d607a88ba918711dc23684690392078445f48c1839222fe0a781ae917b14ac24c4285824a11b40ed828504dd22ee236846b01b922e62368125050609ba45bc12b04d922d6236816f88d205ba459c0ad0c9114262988508916311b423588ae82df07840d5416982d200140b748af80d2038237dc02700891bd6235846906020bf437a887f0df522b60a6817e9157001c00681668a5b009401a44c78a5a11ca136c46d08d60382135c26d009209aa245c48b098d05660ab8159084d22a621b844a912f225c26448a7885e08bc22f48a582660dea451c443085e08b422f4895885e2252267c151001d123624684cf04f5228626784c58a72131244ec2491139227e124842f113b11b4434489b86ca11fa44cc36308fd138629084e089d314e427448978a72146a44ac3d508b5139e29c84e6912711b41218203035122460fa804a911f05740f181a890d7106c206886a911b093423f488b83be06a2444c44b06fe13c628f852109e10ebe21883ae910f10b4184831a904b1e140d98824910b090c0a7888383c206a2440c14f037a069a43fc2a305d10efe125847e859b0b341df83c3084d054e23984fb0a4214ca0a8c15102a6109a43ec06706311186217846090f701240a3487988d211b430148778c820cf4323487585360b32439c12706f121c620e840f10df0dac436c24f08fd21ae126886986d611fa433c5390a5921960aa81a690c7147427cc53109f1113e214843b089d0c4e1888313001d08d623381fb04aa08d20c3c15503be061a430c35508ca0dbc186833e90bf05dc0c8444b8852112a16ac2c905a9) (q (ReplayFast.packedGroup 6 0x231c00b846b0c6221dc25e40f788ee0a3423a810701ee12e423b8475020e03dc352833d02f60fa40538664897309dc25c86550cc503de00b863101ee191a32fc477051a005c31b84b90d59197623b846908da23040d544b9883e104c25c465581ce1592327c64f0c8119461be846903c611b40d7814f000a194401a801711f618d2328c005002e00d431b464f815a1b722f5c0ad0dc515ce24e80468a2f107c20986d509730cf41f48149013e08a21f4c477083e104c110828902910df600b846908da19ac024810d06fa1a34347862f0d1207441fc8695125e06ec0d582ff0d0e193c0d8801b0066013c34280af0d210df63358049002e11a4236837d07d218ea1bec66b0092005c234846d06fa0fa4320437d87f2074c335804908d211b41be8127125e06ec0d7803b002e192431886330c520bfc00d849f809e23921bec41f08260df4114866b009211a423681af0076122600b846b0c6a18b443b820d0bd50df6335804908d211b4091813106fa0fa601a8005035d0df600b847708ea191c31881bb020e03de35386288077001401a403391c600ea00bc03301ee005c2444253925222f4140822481ef00cc00b846b08d211b407b88db01c103de34f8252806700cc07b891d0d7903de34f8033031a1b2a019c91d0d3e00cc234846b002e11b412980e100160ba2019c91d006501561be86f8806700cc00b846b0ae61a7c25c80550ca21ac202ac51703a61a7c1298055093e0bfc32e4055920206c4235846d002e038402c88bb01c601544588047092e126c2948519091e12941f4818d01ee00dc32a81bf0ce90fa633d83e90d6d12e648e846b002e0df434f82531162005c25c869f04a622c40c686a884a700cc1294651831a1b022b9c37d023d015600b805300aa235c2b944b991e219e21f4c20d0119047e08e811f0d0622c43494259813608a2019c03304b105261f4814884b3096434f85170dea127c32e830305fe194423584690971197648e818d0d91127e46a86d884b3005c35a891d04b10b0e1e282ce84b3096408d851703a6011c24f84ed0a22197436486b30d7d096612c85170826106c16183cf08d619da32ec18d0cbd046e08c810f0cba046a32fc0170cbe1ad60f0804a8cbf1a7c36581190a2e1b640ea8047093e13b4288865f0d9a1b2c36c81d50d670fac1db82ce8cbf1a7c28b8259123a197a358c46b08d2234a356c8dd0da9197e161841308360f3c23586b70cbe1b62354c6d5066219ea08dc11902361b9a353c0e702f51a7e00b866a8cef0b2430e44db8a56136a335c1d70095197e1dc861c8cbb11ac439869e8caf11ac23482e884b3194412c4653839a074435b465188d6005c1be425986de0964234846b10fe1bcc16982eb0ddd09661b7825900aa013436a86630377075c0dd425986de1be432886e708d211b448e81e104b21b12328c91d06de1b1428b870705fe04640ea80470ca2063436a4651892e14a4247836f08d211b40eb81bb0356198c0d88611802600ea301c047093e13b428883ea8ae7015402686568a2f005c182c1e300950a4e12a813c82f711ac19e856c802f247400b4173892e011a00bc01702e6005c0c683f907ea1b5a00bc017025e05ec0e9c29303a6075435e42938d920744375417b809211a4236817b0d9206bc0a7818b0d6905ee149817b060a1b1225cc8d10df10c16024846908da09660d7814f03161ac20bdc017024604bc23b846b02f60a3412c84b9128e1a6435e86c1060a1ada25ec2770c110c1613b833d0c11096612c82538d120634345417b84b2094c344825902f5094e00b812304a61a640c5894084a70c14129810d008e12e424b8529091e005c0918259009211a423684bd0a2e0cf40d581bb0362180c32f4517802e048c12c804908ee11d423581bb125e041c2b680e70316194a25ec47708ea11ac360833d0376041c32a80e70ad912e6024846b08d211b42554253802e048c024805300aa0134129869a802f005c024846908da19e40d7814f031619da149c017026219e40c6818b129219ea129c1bb0ca102260fb88b4802f094c1498017011201240c6818b0dd222e425c44b78a62145c20442538526005c044841f0826094c11484b7097a063438286d4897b049c0c6818b0973250434d44b7841a12da149c01701120964024846b083e104c234846d0d121a6445c812704521af4362829307d20cf436084ab85d200340d743e988d611b44a282550bf90a4e00b8699024e1b1447a8049011222e435e82590d120434235846908da06bc0d5800d03620ba4360833d029207dc35b8055039a07c20a4c46b0c11005e00b83e902920a4c2558209120a1aea255c293002e0fa40a488ed04b21a24024891b01ce06ec32a429387d2005c0a488f90d6d05ce1fa86c6829304cc0298259021a11ac2348149095612f425c84bb0a32143c242849d0ae606340ba81730d161b5402f804700020bf4149893c8ae7014c0868013031a05d436a804706620bf432e86ce897b0434029813d08da0524104826b08ee04dc255829104b2063434580e50cd602ac36944ab82920824482892f03161ab20a4c259031a12f402f891b01c60522251c1f70519005e2368275002e082413583e984b204dc044813508d60dda00bc27500a6022412c810d009212ac0a486891256128c25385290a1e123c24e8573008e) (ReplayFast.packedGroup 6 0x642342c43f0716219a1d4c16107511a0e328838088e711cc18d467f8f221e2407387568cfb10c423f467b87120e9233cc467076119de0a2828a880b10a4225851d09f20ec420283a48ceb03a43ba466b83be05540c0466582b60574213466390c20dbc27584ef0701197e0a68180869b052c1a6465b824a012a32ac8630895194e19e82de8ca312041d9464f83ca05fa324c05b00be1d32323c02f075a05b2322c02f001d190622284268c7f04a403480928c7b0dac021810a8c770e1c1d2463986120c7231bc3e909ed18d622183d7041918ce03180d884e30784138463183c62202151c2a305a118be217886c8c5b106c23f440789be13e41d18407063518ae18782528c5311a423f4609861e117615c825286fb0df422e83da8bf30ae415645f786da0cb22f5c38f0429179e1b182e705fd14e61b285388bcb13bc1bf453981a20cb229bc393001d14d61f183da8a67078413745318a3a112a297c08504a514ae1c98391001d14a618e80750216148609b83828a330c3c17f451783e6012a28ac24708fd1346268827a8a2702ac0824511829e06a2285c51f0a1503be09d80ee8a1f0e241ed450d83c2090448145058006059a281c363064d13f6015816c89f7049c02544f58032013c279825984b2232c24744f381d600da276c43102d913961ca821489b3014426bc01d00651356094806901b1134e1ce8426854f0a9c1528426899b12b424a80388993228413c44c1871e0eba25ec35506a107760ee81f88977098402544b98266012a259c061012512be11382c0895300340b644a7885e11fa252c36708fd03ee07d804485ef07a413842a185ee11fa113c2a1053e109a10fc21f0832089a250c46d110909660888258893b00ac0b343db88c60f6a19fc465067d0e9e21583a6863b10b418e423988ce08e211bc467046d11462148450863710b418d43a988560ea21d1c42b07450e9621583a48937148427d43b18a620ec224cc531095d000628c8000892f146425041738a5205ca1a6c5290699124629484d889131354269448589aa1302240c4f509e511ce27a84e488bf13d4259445d8a26143222dc5130a09107e28984d68813144c27e434f8a720d3a1f4c5390a050f7e2768510876b143c25d43b38a6e11ca1d8c52f08e50df629a847286a314cc239434f8a2a1022000c48500010d3624080008697017c462434188ca0d021a4c4310761090e2368242865f10bc22d432988660ca2196c46b06950cae235834c864f11ac1a742ff88d60d2216ec43107690ab621883b2850b10cc197428188660caa12dc433064d094e219832c842b11a41ef420d885e11720f8c42f08bd076e235835080370b6c00d4017802e18fa0e6c441112906ee15182ca8357005c324417b802e191a0a4c0170c89047e00b8640823b005c31e4117802e18da089c0170c55040e00b86288203005c31740f587220ab2079c10308fa0402044c12706f5006e00f841f0826006c45882528037007c236801b011209aa00dc01f03b6107c209801b044a011e097804a8037007c14281db08da0a0410a826f022e04cc023892f037622d40f881b1000a00d400b862f0c6221dc319862900be006c073804f006e031c24780558a5212a2023c017003e0854316803b03e1007e08e86dd003e047436d401f923a007c060841f082622c408e82230992015423b828902920b740bd80f308d611b409080e100b203d4089865310e602bc08f867d011a129c287849d008e1b4c028865a823b015400f801702f602b4320863b01e7048445d80f301c603d4458801708d618dc31688fd0c5218ac0e6811d0032249401b84910a56126402382fd10e6191a0bdc91d003e005c0d5801f002e08340bd8640841b007c02a88b1083e104c1148477051a05ec0a484c905ba194c458801708d611b431a863711d618b4318820d023a09dc0238497093614a428c84b5094a09643158063125a037a12cc05b0119015648e801f08d611b402a812101c200240f8c46908da247a089c1130cf9074600b863880ab007c02a8017035705ec31d4055803e01540bdc035004211dc23a846b08da2422089c20d0d75015600b86350c8218c40e8811307f2192417f8901125e06ec0d886330c52013c00d8032803f247400f868906fa1a2c00b862f03122334343401f80aa0df400b863b08ee11a423688cd006a001400f81c9035903de0f183f280ab11ac02a887300aa03dc00b864e81ef03dc02a837d002e05ec2f5864682f7107c209833d07d209640a440f780aa0df400b8477051203dc056864081ef0df423b828900aa194400b88f301ee05ec13a81ab015a24d447d41ab85fe05ec3298119015a23f4023849d0a1e133412d8209013612220bdc017015a18da07bc01711650156328837d0ca611dc20f8413051a015407b86c10d9e1a8413b805709721be4098822902f619fa07bc055009211dc1be828d08d211b407b8131035619740df81f10d321a6c0c4869683e306c420f8413045205243298119097a09dc02b85f705ba07c225ec41f082608a423686b7127e17940a480c3008615620bdc20d0bcd03de23b837d051a005c07b85170c6d015623b837d051a1944329846b02f61b3c350827700ae015425cc6a1023211ac23686f5008e18242fc8497018614a425a813c82f70df432f88dd01ef11dc1be828d01ee))) (q (q (ReplayFast.packedGroup 6 0xe341e883488baf0c5c06b832c873b0f541ce44358bae10d42ee46cd886214521d2c15307491456236851489e313c42254685853a198a297c367057614ba340c24b094d198e19b825a82bb0c3c1b3832d02ba018c175825282bb0c3c1b3832d06fa2194171800f029e05742fc82db0bbe179621a85d889a30954268437d88d60d9c219851482f70784095826e819713ac2f240018b9e0004065837d049e010c2ef86630ba60c2c21682db0f2205ec2ec868107a222a42ed46638bbe10b416d85e10f22198c2ec4529828a0a321bec37d0195143e1f0850e895705ec22843bf827e012a1bec3bf069f0dac127846d0cf905ee1b5851d0a4a137c24085288227118c1c58437069d032e065800106fa10c40d884ab0092072c0f081d703c60374174800b000e0aac14e8087006a0ab40df81bd05da11fc080811302f6045c08188ef0dea046c00c80328d030ba4155829d075d198e1eb85b7035e075c43345b782ba053c1a4437d85b616dc1be4517844601a6094806901b513be1e9838d07390f1e1e986cc873b11041e341798b8a174c3318552819700041ce817905da032a1dfc2db0b6e13ba065c2e90a2e002c00380870196091c0cb846d094e11fc20880350d4a09a43468047808e0efa1cec00105d2002c0038087048e11b406d812902420e7417684a682f300040cd824708da0bbc0e48681086205e2340c5c305d1198e09d86628b87001c0b643bf846602d2065c247032e07dc174800b01960bb4236804b077e098420886a48197090406d8121051900060658000896712cc05e40cb8086093c17182db0b9a170c06780cb0d0a1a040d7800f03ae07240b284ee8b870d8c2e1468585c61734021824f05b6033c0658681035e003c0eb81c902ca16de2db85de8d03053c28b81c88b9b0d8c06885c390e20cb2000c0010b9d169e1eb8348800300041b1832d0842103c2ef836308d60b6c23f81bd0b4e16de21687910bb116b615888868b4f0bac15644d189a2113a2a7c2bd09eb059415644ef8b92173421ac42b0f21102e09d80ec800300042e7439d867201be01a80b680031ecc43282eb10aa1354177836305c611ac0d880010816105423f824b037a1f1c156806e868f00d405a406f886a10b403783390b8a0d1c10484f5073a04ec158854a873b1dd42db8650868f1dd421685d9068e04ec2a787b50aa101be3ba842d0886110403783470276153c2a2854b0a8615341f08684868f1dd41c1865109de132c2d3406f8b8616b2000c91110ca21543d084d508d60004218847f049606f43e382ad05ba108c1eb86808003244443288550f4213541a3846b0f861f1c1ce800108f61994007806f0d0308a43e74001922211ac23f82cb06721bb433886610de21b0c37e86810d460a54180800090db0ce405b439d885e11fc332839d037206bc1ea886783c60ff23e1c1f70f850e76332839d084e01bc00747c384961f0a432c005000606bc02480d88f9f0ce43e7485580c6021a3e7c23301711f1e09081468f8724ec0e447b587c211323d9c1970f5b035402547a183c204ac025437d8b9217343ba842b06f91e46231837d87c20df2258c51f09610df61c4837c8f1324342284785887616aa2dbc5df07c217622d3c5a707c216cc11a85a28b4f16dc11a85a68b87170c1f085be8eeb119c23185b68ee7118c2ef45ad885a170c2d685c10b3a118c342c1fb06121a12399c13101251c462118710866b10e419a468b86c61a2a279c01909e51c361b287328e0b0d84382415782ae1c321bcc12d06f11b9e09686e68daf006436b42f782660bda31cc35b0c711db609381468c230134308476b88d611b406f800b08d20374174812b003d1b8e0f086e28e9b077c432473381a20caa382c0d10e091cc60fe82208e5b105c197463b82c20f9431d471783b20612389c009000605b2388c243048e223a386c21103051c2e0a681828e0f109411244b3896602fa33ac02b010d0cd61848334811b023433a87b489eb1e843e787ad09ea1e120b5c14f02d51c16187832c8c6704b431946f9884e089c379c399001d1bbe0aa888a86f30d141bc439b87360b9410a453b8a7605842a54693886e0e1c349844a8dd70dac08546e986ce094a18dc35706160c6a328c65107051b9e1a280da8dc708ec44046dd82ce0ab236dc433085e0ce20bcc2ed08fd05ce18c8426811b03ac072876c80b7052423f40018032016c08886d7009e124c24784c3000205cc0bc808c8db30ac442a46d781d6013c01c46d5875e1b4e21082528d9f0ae4366c38d075d0b662918450823f107c16c401b8036047a1a7c44b069e146a365c38907c20e92358c38d06910f36358872c87930f3420a83c88d931b243d980e90ee51b2607580e50ed511761b3845c8d8f0b9c10a46c585320b7a360c6c10e261c2407387108d831b0438680e90e2d1b0607580e50e150ea61f283a88d7f092c0fb8290845b110c116820c8d7b06240c587308d6f0934359c46b11311ac60c487328d5b093c02181c88c7b093c31e46a9831a062c3ed46a7871a0f2a352c24704851a861b2810a8d3f0f1432f469b8f8e06343e1469982b205fa34bc2bf00560ab234ac0f90c651a4e28e84f907451a46236824508fd1a3e1c483a28d1b049435a44078562101a318c38f0c620852345c2e705f11a26393880305a62012343c501090a) (ReplayFast.packedGroup 6 0x177c2c0838b0a6919ee12a85aa84db11fc13681068ce70a740eb81f88ae30e3c1a485710a5300bc1d7449d809207e214ec24d017e10c414e836b08fe12740fb88c30a5112760a2849c835b053c0d6449d849a041c085865709391416004850485e320543a2818d10510a7612680bf08620dac23f841b055a0514141c1070216195c0318673005a007c14e800e829307dc0e440bf8862227405f867b06d60934463843108fe106c0e882ad05e2007c14186dd0292041236ec4690cae010c0d6467b817e093446384310cf603fc23f81d1029302ac0a4467b817e0dac014824d086211fc33d804302cd19ee12688650caf003400488b70cae007a05fc0bf05ea19ec49a8369086218b4156415d861e057233dc0bf06d20bd407e825308421b72302c73b103e063440445f580920dea05fc935017d03ee30282550be902fe1b5843105ea0ab420d803f00860e4c33d88c708fe03f407d8339017e003a36ec935055909e6293848904f207bc2c046a98bd6053c30a467b80860bd436e4625888a0804213461f8b9e0c6c2e944d789ae1c8435487d48c33173c1ad88868c2b0fbc0d34571871e24cc1a4420183fe080205fc0bf0466142e04780b6822710a408944d78a16135a100c201001d14e61bd853780920fca285c18f03121c9a274c73f1042063440644e18216042409f80e08443109411044d78ff21aa4397406580ca019c21344c786d60be204dc2290442024404d809701c203ca22fc431049e11a4434425f84be12ea068c0d1064d0f6e16d83da872f20943f84179896205e4312817909620e5c1aa84c708be186a263c35b02f212c430a4397912a118c0bc84b10a6e198a0bcc89302f10c761cb86f282f305e418e445f861e14e2205c3e110c50c7644a842909620c742e7835b0816135c22f84e10a16187c26384e90ae1142e2c081610cf5138622f835b0df216aa26bc31d0bbe03442e684b1081622542c081610f0a218a205c3e108150c7644a831d08be173c2ef83e10f110c762ef889509ae0d6c12480d106ca10a423183e106a21e4427082db064e1c34183836d0639135e12480d10766090c26b85e904d221c226bc619049203441b2820904e2135c19582db0a15225644f85e09127104444e478986b610ac3c4488f8922123a16cc40905b119ee33d845090c7112c33dc8630cf5222e273851a910b11041ea820c910700fc37547c388821f0a43fc36b094d1a0e04083370651054e23181528a730344124853909ae0dea2e3c35b06aa171a1ddc1770775113615382d081970d54065833e863b0c74226868284e309c412145138162144a43bc1e702fd1906218838d0c81117e231845e90e30684025486185960f22382c3550e09128621d84a08dbb003400383910db91c161a0836f01951be621d80f08d270dbc2e94685824a0412331c4290f11081612182038406081400745d785d20be22ccc1d70351165e19b823108c116361b780cb10c115c62e680c10681152620b831f065d14fe16583ca89af01240998892896310c444e449b82a2059a22fc4650c3d113603a81370209000600085de881716641f2862487330d7420540ed87ca1a4a000c0ed00020e641b382e905521a121ccc00101da0bac1cc443588860cdc453439986c20c3c3314375888a0e6421341798866227209cc421082e04e2076c00101da0dd40bc43b39106090a1bac36705d60ba4154815c82f303b416d800106ea05e41bec35506ba15221bac43306ce1a4216ac36702bb0204129413982fa0f3a078c429089903b6000843306c21a442f080010bae10d4000846301da03c4231842906a2147c15c8551093503c600082b90aa20c3c1b0825300ea1c14196842901820d441d9851f08be102c454854c81db10d400082b90aa20c3c1b0825300ea1c1419680d501820f8c1be815d0a7e1634454851d0a46149424c841f090203c4076804f02720dfc025837505aa072c26b415d80021c140ae437d87c6000418783610e0a0cb421a82b90aa2094c03a80c106fa15041f18597081612c44544551871a0f441d7449b9152183a21ac00109361c1421a450f83760f2221ac2db0aa210d224dc00109360b6c28787050ae1143e228851d0a12143a24dc35d0935175e38285d586ba154a24dc0010e0a154c1be857d0002171421484630766117c1a8849b0a3e0c3c1b0832d0182175c219840b00ea094c15782bb089e1a3c23685a3115207f437c85d48aa30d742a8437d86fa000237cc4450df11bd61b0830f005e00ac129465587c60ec22f2c3e10caa1a3a000c0010b9d13fe1f283b088e71a3c23984fe82a7054c34740018bbe00042f286f50f9d21960a281048bcb0b6c1ad85e48ff70f8c2c047cf85560ba23e3c005121d1ece0bb82c90ff515f61f0853787c615f2250c4370b4910b616e8349057a14da000c5cf00021ecc250842d0aa51286124836301a20cb421084250942090c15682f10d1a041a216c3630f6610c434885c5000210b2328c22f0c6910b63b9835f085a16042ef813b07c619423dac4430f691ece3e3836308da1ecc2a9450b8a1e142c22747c78bbe17641af82db085a1e423e1c3d50f6b08bc10642ab801a001c15547b38492034419687a1881e11fa2e6c24503fa097412142ab85560a7436e456b86b615aa000c0010b9a1bd42b5c35d0ad51bd61ad80008bbb)) (q (ReplayFast.packedGroup 6 0xd74077464985f61b12323c4690d0118ce07286f28a330d8428c4473825222ba13cc24904f10dd61f0847282df11b40b74149849605220ffc1ff06e9183e14d82a504a5180e1228204899f00ac26744f1882e1c1a03ec08500fa0c720f2c1e5030908b61eb822c89df241c22841e7888213bc35386b103ce22b21a8c35d06a11336126877a87df09341f7428984960a2225bc36305c60ad417c422386ce096a0bfc223044a07940bf44af88ce07ec25b448b9122048a243c30f05ce18cc12943ff82ae1a2c014866887830f041ff440381b2037c09682fe87ef00b425743ef845619da1ddc2fd0ca5083e107848b0775031e00e804f01ce133406343b787de012a146c35501960dfc20184f0851307dc144403f86d200fc15d82f883bf07a432d41d592260dac446891482470934146410d821a1d4c33f81230e1105fe0ac818082af0e3c156410d83be043209cc1af0d4a06a2086c10d009504ce35286ee825f072c025412783fe04e41ba410d821a19fc384410d821a1d4c091c763031a0fda086c1230e96183c0864123824e048c0864127809205fc00280350219048e091876307820f143b2875d04121c7c3a787670eb2121c02b83f68247012401d8180821b01243848763021a197c323410d8ec61c2408683b707820f143b2875d0606049c3a5812f02461d643a781d500a6180a093c763078a19243b08133024e055c3a7464986621d720abc7630e1201240ab8209115a191e3a8818f07ef0fec3aa41578ec61c2402987590c9a192c3238751031e1d543ab83f70eca121c3ae83c502ad121e08681d506060cc43b0812d0c92121a323c7630e1201240a6869f0eba0b4c323875a8ed704bc049476783ca12e419887608ebf0a9c1654645844e191239fc7c700691c7e05687568cff1d7c05987568c1f027c3ab46018ece19fa2f8c60f0c0209542f845ff8bde183412a85fe8e2b163c2c482550b151c3e01a800705a1009e01380868d3700b404345fb87f610bc21983390e0117a621782330dc9130e3f5880d03161cfa143c77f0ed61c3a0dcc469085e06e4143847e879b1a6c38f429381660f32143c36306ed06e6149820d050e06e41fe83ed045e0d0a143c293065e083405984c303730a1c1bd81b90939130e1e681bd0ae205a21dac79d0e2a06343cd434b8bd217ec12a86068527105c1bb837b025a1002062c22f043d017e02f8493091e12542618055076a0d2c14980c4889f113c44b8234811b02343c446c98d921dba3f0c36705721a0a3ecc00b062a1ec6281840505fd1ebe1ae855c89eb0afc27a47978726058c2fc450786ba0ec20e2c431038912a601784a9058107160e281688917122c283479581d614ea3c7c00105fd054e1f081528e2f0fc402544db89b60b7a1ddc43f07750d0e1ff871707f90aa6154834305d118ce281863305fd1c961b382b904b506ce09681b2841f05dc10743cd8f1e0f34392478f8f1e06340c587e08f1f1f640c787fe8ef710cc235836108fd1d9e3c7877b0ecd1e4e031806706591e461f684e48f1f03ac3b34221882e08823c6c1e3035d1b3621f81770d991dc63f58821031220323b4c367050903a63b480e901ca1dc23b4c76901d61ec23b7c76f0eb91e2e165800700691e263af878f01ce1e5a3c3c78b01ce1e4a3b7c79501ce1e323b3c76f01ca1d9a3bdc0e90f5d15de2d181610aed1dae0c6877a89fb054427e4749849a041a0d3c665034d1d1617582fe82031dac080423783f608da202c12d01b105560aa890a88030b9c28143ff83ce06120b3c17d02cd0e96215840508020ffc1d244a38496128a386c3b9108111360d1819702f10486090804a843705640c1415782ae0b44226800d0436060a379c05d021e031a13fc27f08fd096612c86d68dc70924121434181860d0236ec3610d21083e0fd820e8da71c9c1dc87368c6f18dc1de46cd83f60954107468f83ee0ff2341c6d305590d9602184c681a30d94068461386d21a0a29ac3e10d1d13ce02784f289ff10ac27f43cb82760d741c04217842e109a05fc391056e0eba04dc4450795016e04d824f017e016c15c86130a6a06b446681d1049e0da433e461386d2020408580b1050916de1c98163069114d61b486cc853b16dc0d7428387da0fc40d740fb81f6184a02dc09b017e0a741418431119a0dac127833900b50a0e1b5824f086206b429a82bd006a2484004847f08d60a0c1a7c1d10146138214ec34f013509e600780cd040906b60e482ad03e60e4c1c781ae82bb1fdc3a4818b103104960928270813706b415581ad06d602fc04d86f302b9026e0d6829d06d602fc2188469071e1bcc156850505f21a2c16d847f049219ac49986e30a5e105c212809b04f218842c6c3550b1909e62e284510dba09e2379c2b9035917f623284670bf919ce15b831104a50aae15c855082bb0be4155815d0bad14d6234867c835b06b42f041b38266090a0d6c5350de605e433980bf0b020ce44168787036606b43fb453586d602fc228851d09be14d417c8619855e186229ac6f308a2147428483d105b614d20b7c16f003d1bce2b886f307ea17aa379c4510a4a120428e84df071e02fc17386f30492171c386861f055e0ab4499802b0a4203ca397c35b07051c36173838f05d60ab4282888100920382379c46906d619f236ec5c50cf719ec2dc45358bb6) (ReplayFast.packedGroup 6 0x19fc3eb4253805a0b02105c2cf05960f0c153411987d21372089c7e105720d9c33985d70052094c3cb804480a3044c02885f28227044c028811904160f4c2aa420b80a2082c1ae854281071f842fc807b010614aa105c2b9010218ac1aa85a08233082c089805108c6114428e851f0b0a0d5408c835b0b3d046604085a309f214d408c85a08417044c028847106a211c421c820b0b45044e089844f00a2114429284810b3a0f4c2cf84d10a85044e02884510a4a1204231844f0cc60f8c22481130b06016c1c1853c8227014422885250902147424c82b906ce1e5c089845b095e0c841c5868286430d9c03a83210a8604ec1bf84ef0b4112be028859c88b70ae41b3808106ca19cc31582e8889f0144231866307c217ba1d0c4df0741014602885de87331f8415c8797071705941294335918e1c9a105c44b0a3a1424105405187320e2c19a843b00a2112c29284810a3a137c224856b067208cc42283d108b6113c3858809095e05dc2a684d182761cba257c1770b95116e1578875107a221c16485ca889f1f9c1e886e108620ab42108415043620241fd8189103d0e0e09d838288170b242b4439987a60cd21c5c33508760144225852308b6112415c855100b60e641ae838b0a990e66231843b0aa603c41f18367086210ec22585250902147424c8399079604ec1b784d10af614542d8439985720d9c187862b00ea0dfe1e585f707310cd6205843b0896149424083350ad6139c329872f0b910cd619a840b0b920c24227837f0af9113e1ad8788866b102c21d805108c60f84078843b08961474284833502f2113c1ad85ae8817146c21d8051089614742318429095e102c3aa85070a95102e231843b07c2102c29d86f8895f05e4257844f0b6512be23183e1095e1be228dc0510a36151c219865306ce134428a85b28a8f146c2ea84e68a371dc42ec44e788c60f8437c44af810210ec225851d08520e242f282af05aa18ac18384af06aa16c208cc2af0c55044e3cb87590e49014608c85470b7a014421d844b0a36139c291845b0a3a137c2dd8113110d16f62a3843b0896148c22d82b90aa20e2c2e045478876118c2a385bf06ba0f840784113855e044c2a885c0823304641e9c44900b50dfe12783d282330dfc08c43d380860f4a08cc5bf0876118c1f081190b750dfe306843b089614942408081057218ac2de836f06fd1836040860d08c610ec1f085e501e20abc1aa87528f1310ec23180f086a3114428f846308520d421c5c38b02ee0b241de477f82ee17023bdc35d0cc515e60b085788ee310ec225851d0a120cd22c2c4290b0a0d4219ac3e10415044e184843b0225082e1c485e5055e0f6a089c38b02260b241de820b06690d461a885428ea718ac2de470785a20a9412d464b84d21d4a255c46d0e0d10f614f843c877f0d8c325421d87220efa035c21d00d50dfe1aa837e87a70d6c255420f887e083a08cc35b01e1017e08c805e83cf0f4c0f3448786c6121a149c2930ee10f6e1ed8364891b105c246476f81aa081419584250365081606a832681a7091c0058003040a065c069804a8bdb000419545878a5a0b722aac35b06ba15522c2c5ed0b0a0f842c345ed87c60f942f6476b8276249a3b3c35d0705029605280ab05151a9e15c82dc877f0ad41d742bf877e042a14dc38d0d4e0a6c29f42b7856e0afa3b2c2b9075d14460248510857f0e3415f875c81770ce405d442d85ba0ad421641df8d1e077c1444675817e0ae433a83af072619323b1c24b05e619f204ac095043d02e605c8919017914ee1ae853a8ec3006c467475d88660c4c312426784ce09a4025475b86ce1d64194825b056619323acc36706220c4c32682bb05091d5e1bd812d064d1d562be85de89df0d54277451783fa097428b85cc80e7033c039426584ca012a287c367049618a21d0c30b0741041e021836b020d13960aa850e879f0f3c272475383fa04c4096813304511d4603482288e9f0d74078474b86260ca2246c421084a1232342c12b0d091cae0b0863b03de1404242885e89df0dbc27743cf83760f3a384c24d10fd0e8625783a1063515762188709082e157238fc30f0e13100406a81a300951576383838f113215741ff47078492226a2aec2bd034a08f42ae460986c21822259c1470965088e1598222877320f440483b9108d1bce3fa87470316205a315c3610c551b561e680eb050d1b1619887a88d3f1a7c3f246b1888207c2350c7e50faa1a7e1dc87ec8cff063c39546778fb611643ef467585720d9c36a4669872605341a446358f0603ac3e645619192007a2afc6b10581094e18982528abb11ac213855b862e0c54007443d864621f220fc6750d360ab216bc2d70f86158216bc22f086a157421e82c90c6a157c2ad82b1070e138c204841f08b60e9c16b818b0779156e2ae80510b5901ce18b80728ab315642ad45198002146210bc1610b010806100821688e703cc35084728993010c2eb448d8ebe0f3a11bc13b018608da12ac25509921b320a9c42b02a508de12a848d046d197e3f3881f0312202232dc247049614ca2b2c00b000e021a2acc5590ac908de12a82368ab309542ac417f884605fa028c35b0f5d00ce02880328ca7152c09d85be8bef03042fb406b80d61daa199c439061a0dbc225888b0665193603d8083001d192e17187d881df)))) (q (q (ReplayFast.packedGroup 6 0x3e400987b6820f0334129829f05d60ddc1bd812d0a05040e1eb880c8203033413686b90d76202419c810100ca0eac106410188a62032068c2eb0a05033e17a8776819b202419280a90d12203416582cf07a20fec1af84d6811f044403cc0a10f4d018e334887680671a1c31d401f81a205e200dc13106f5005e20d854f002e0d241d782f5006a0bac00f87610426074200bc47508d211b400581b11222006c0b181b7075a06fc46c878d05f2074c16d88cd002e04740808117020606ac181801d023600ca00dc46d08d2244423b841b055a14b417a81c905d6006a005c431049e010c005863d020e018c03c889d10de048c32b8049035d01e603c838f0a9e06740074079856a023a005c45f00b60f5c00581a50016016c09f81a300860dac1278079021203340678533021a0bac00f84a68017010c1b5824f0862002c15a8391096e0ab4466847f08da0d3a0d1c1a307ae016a0d1c36b049e146c10e824f034a068c31e8063020d068e021821d02ca16dc22f836b036e068c0f1868e834710c432e829d04fe09e20b7c24f0c51013623583630cf9004e009804d02dd05f614b816f8776059e4478038824f0c7c160410586760dda052c25d07de068c2e687ad04ba08ac082409b878e245c0f34085888a0e3410e86cf075e0af429f81670abd01f646680738a5a0ab201fc5790b7d00f601e8073088a00fa039c0a500a100fe01e8433007e11ac18784cd0a5e0144039809b0c4901ce01f803d099a0144187852f08460c7403e8072807f00fc210807d0dd20abc01e82d90a6a177a01fc03f010a026c29784330c4a030204dc2b305a902162978035010a0bac16a4085803e15843b0804302dd00fe1888425083a00f4219875f05d200fc18984330182049c0be83f5013500f601e843304920da201ec0c1072a0fb43c886c705ca00f43a6830d086614bc042403d872a11a40ce824f007a1d72186c417079d0a4639c873d067a1c62145c3d106a903260b18367019219341cc4281870e0ef2139c81303121fca092c1250d4909b6001837e84bf1cb4140424d89ba036c1d941fb87ba0fca0d2c5b7001e05942164145884213d41894141861e11ac21986f50935048e1b5826c820b14ac2228516811f0b941b24073811e01ca078c35b0b9d02162348554807b00f404240c986ce0acc17281bf05f1030605280510192067c06080c9049e0dac052805108d20e7c07885e908fd03c6021824f06d60fec0ce86ad03f61c4c0b6807f09c1032606080a501e203242f4889c819303040528051019203c607880a504d611241cf823302d220cc3f581610e2903c61cf844901820294028846907ea0f643c8815505d603c4219848d05a903c61fa80a500a20e7c22483d9072a1b1c07840c987ea041409f80c8820b09241b5810481a30dac23482490f420342082c1230282033403c8104814b03040a280c1014a010c1b587490a1a128a078c5ab0b8e10ec07840a5814a16ac10b843b061a14c20a0c39b034a003a091c07f1105034617380d08193113402540a5818202940a2825f06d6093431484110dc6032424540a5818221ac12680a5024607841398141070a0a2c1484385824603040f08273025609341b586850c520e7c053851302d21d341c24123818221ac052812305170fe41778214814b03041b580a503c209cc0a0812b0e910296060836b049a18a40918155014a050444840a5873e05a4060824d0dd60a2c05380a5070b1abc361818b0c850df62a586f086bf00342e1430d89f21b2c2ef42358a8a0d7c2d740c1846a030421c844b0a4a120434985c50796154a11ac0c100a20b9c3c884a108961474265830d033e16e42e282350b550c3606080510f0a112c292848106fa0c342a0858f02761d9a186c44b0a3a13e41f2830d0e3e0e121bec785089614742c083e50b9e0d6c203430d889614741be84ff047311942e940f18896147421585fd01e213fc2c985890b160e842ca40c181820f8423185530f0a1d3a060c5df018210cc287830c83f70d8c17386b3081e103417f85030d8e04b41db40c1861a177c125856b0f0a16ac2e7844b0a3a03040cf85b88183132c215867903f60e842e986b3081e10040608238870b0d9c18782e7090e1ec41578009070a0e8a186c46f0aa61e142c0830d06ba0f94078446f8ad6114428e85510b0211bc27f4555872a18922a8c21707490c36219846508ce174c36e85b884470e1c18641d58622088a087c4690ab9031e08780c6838b07140ea454b85a61bb22a3c1b306f50da61b4862882470514091453d8c9a18aa0bfc421083605fa295c5cd0cd614aa042c36900060214270453b80ca107a295c069043d146e218862d0691141e23284670bc513be3f3873b031e207a273c2c90be1139623e81c889a71d4435244c98cd6135a238c3f505d617aa1e7c395079d0e0e0a884d2861b10fc0bb86370c750c26184830d0acd044e3048112844f02c40598382821b0dac26440e981d21e1c0864173844e05ca1c2c38508e1137602481a8871720c41c5840a895f156c19644718c2a085222dc3bf001d0a3e1b7861a812b0254147444f86f60cb21f4c36f0c390f0e1b7862087170ac441741d983b21a621c1c6d507690dfe00582c086ab0fb4272879086a30e4c15641df83be1afa190c36705f10a9e15386bd0e4606343ef42a78ffa) (q (ReplayFast.packedGroup 6 0x210201cc0350a5a20e40088003118e1e0c14a80810f9a013c01c87bd025a036c373833b10860bec0b382de8073231c3c18035000a14b441c80210f3e02043e6804f052a23343f5801100ba211405087ab04b200e4104848f00be0d34419864f002902060578844807b211405083310f55007e081801f010200f42ed80ed05920abc199862b0ba5040e0818552803f06c4078810307ca154c331846508ce174c00f85b8820705841f2835d07490406131826481fb053c0e440fb8336003a043c81d106209dc3e54079810e01e2077c66d0cde11fa073c285004a1d2a047c231011d008e0e480231275023e23083d701ce1ac445185ab0bb20b240bb8223011e1602075c2cf10b1039e35885da81c70dbc2b6401d803a038a06bc11f09c5034e10e835e81a300243ad826c806707bc0b08032819f0b9c07f85e6819b0e3c3b240638782018a063c29f024d02e620a80b8818702ac11340b9881a05fa02bc68f0b6e030c10e81a500ae02e426080d30f19030e34783f100961a3c06184a30b6e098414140c382861c5a05cc68f03d20fcc23487630981023e14481e5002902363c883ed072a06ec1ce407386ce0e62022c00105d100ee4668586806f14a41a4402783fa134a000c08f06c611ac00081690cfa043c013823f0bd9009e000808f02d2043c288837a8003009c0878363004e10c434884b1008a00dc06a80d7085a0f5c119803b0002146417f8421055a14b419c84b280771774028842d07ae189c119808d02ee00540c1803b00e5023602885a880e708cc0c2818310f60e4c2fc841f0e6602d201bc363004e10c4348804500a2177423585ed00e608cc3138037011a108420a83910172086c1688087002902362ee836308621a4402880730c4e08cc1a482ad056a0b441fa8087030e0052043c18b0d3d00de0138073010600da039c3d70b4e0b7421080d0806f0d8c2f6802708621a4402280510bba08cc313808d059e021c013836308621a44022823300e617741b184b705a210c434880510c4e11ac21084150172086c00a803707f60ce432f408d804e17741b184310d220144046862681730bdc388408d811e009c25888e10bba0b3c043c2c90e6d011602281fd06c6009c04382ad04ce108420a822901220dec3c7408786c611ac013867d05d6021c11f8502810f0d8c23580270cfa0bac04384170c960dea043c23f0655011601385dd0cd500b610b85d8804f0234122847b004e0b9c04380010552011404786ef08d6030c024849d03521994002846b006a00b41ec81ff017100b622984550059030e01382e706f6000205cc23309ad02362358363004e0b9c047808708fe10441d981a1000206cc0254087868a0002022c08f003e009c173836305c6000415480450342056c00286ef08d60bbc175804b097213ec0d9860308f6199405c8441088a218402883f9010e0a4c12d4087801200140438339011a15d205cc0450342056c07b83fd036609140fc4045835216644334027811e0d8c23580b9095611fc348823d047608fc1958503082e0c3c18a802705f21db41fb82c1000a0094061402786c6023c05c84ab08d611fc11f832b0a060c5c187823b047a1a444708027008a00143b680c381860fd40f18305035204c40dc886c8187140c210836306561b1c2fa81388173103c1b182ff040a0dea047c0b906c6091c3b7837b011d02e6047824706c611ac1a2847f048e10440d986b50d49023e0cf800106c611ac12387a105fd022606183cb027603bc1b8837304f609f412b81b509b101e6369874080af005c3b1405381f620ca01bc70d1095005600a82cb054a0b3c01b8013101a20243748052806f245c00ac809002a1f0404e803680ab090446c40378f4e201400a87c106620224405401580ae0dbc03c8807002a200c14b805705fa136c01b8079100e015c17e811501ce24c2029c3d5067100de40683fb07ea033200ac1370026005429680b4802b14b4393880d002a1edc0298079100e015c17e8115122e2014164803710f20f7c1fa83eb101d00de094812e802b1c9c02980130f3200540478079100e015c17e81150d760cf431984ad00aa12542b984b5039604f413a81ed0ff20fec0fc80b9036200dc3bb408f80261e6407580ce80af20244058079100e03f440282fb00261e640638689011e20341fd83f50ff2203c02b81cf126223a436b88c70eed031e4058079100e03f440282fb00261e6417982f50eee013c07581010142031c3d341018d721aec40683fb08fe135c01783ad037a05aa073c04f00a60cd43bb40c781ce031a07ec01301f903fe3ab837681fb0b2c167837706c6183c442833880f306ec07e87c105d601e434440fd85d6202405781bb0d1103e612384a681cf004c3cc80190072127c02f81cb09722002063c0130f321b5c24784910e0a19243c5880480f30b6c17582ef10061ddc06387b7037601e2063c0130f3201742c680c680f30de4402880b066201e440440e381ce05f2066c80f039e1fe205cc1c50985004e05c88090152004c066856505961a2205cc0b90d76038c07e80ff094d038e0098809015202e4406868907aa0a8c26340b99012033419c401380262022016c37b011204c405c40138026033408183388027245c40282eb100e0a6417a877705e603340548727020200b435c86bb020e202c23f808701c6) (ReplayFast.packedGroup 6 0x19e2b8806080c70184036806707a2018c1c785f9075a1284224805b07fe174c03786e9060e112c28e84eb126a0c8416d807101c60a32038c5d306b21a4c19f406f871e1a5c499406d80c2018c03383d10892016c15c81130df60c843e78083088e0502033c03d00c202fc224806300b61a9c28280cd00ce108420d8415099e044a033c76500c1018e030844900a2002c06640618182176202ec8a502560cb202cc03d1139015e01e851480a7002c33a4043829e1414126403d807a233401e85fb08f210c423d88c7006a07240108057016602b402186af0cc2014c35140578bf611ec0e4803d08f210c436f86ab01de1964057869d00a7042c3ca4043807a02cc0538670807b00f402980430db60df2021c04308f2103c023404388f210c4217840f007a010c36d805306fa0abc17582f505fe1bc437b866106020a6414783c3003e1144308851d091e13e4248853505c1014e02986db007a1c04161818d0d85014e36d85fb0da1010e36d86fc807b1b6c321403b815202bc4638600806f0dac127804302de06642fd86ad01fa0afc03f84ec804f067c0284019816600e200bc46b0862000412888988027194400c83d7002e06e4009809b06f6012429b80ec803308c400b80db06ed005e00c808f004e027411683d70c7e165c0098231041a10542d38505075e104c384869b002e07d40e280db0c02038c424402780320f5c2cb80130462083420a85a70a0a0ebc20987090d36005c01d81f5016a050c0254019802e004c1eb81dd03ae03b200bc01307ae0ff43da809b0ae203da009c017071e004c005805c8027004c00bc00b0b6e0d241d7803700a6005c23e824f0386009c00c803d0ab61d1201ec3fd06920bac06e86310ca2012404d83f28033009c0058349002e070c1fe83af0a5a071c23e847700a600dc2db81b1095e01843288063007a0ff4031843109d2030c1438457016202ac21383cd076a081c00c84f300b2015a030c52d07fa10c420b84250a9210f4197820d02e61944058805900c6030c1e68287076a13cc00c80578926125c03b4027802e002c0dc8026807b14b41bb82eb0079005e00583af05e6005c253403d807a0bc42e98747067a1c6a009c38f0025014e0cf801280a30134009823300a2002c1358052804f002c23e802706920b74210804785d603fa013c00b03860ff4013838d0a71009e005847d075e0bac07f800b02ca16dc2ad83768027002c026802706920ebc0238013053611042228233036e14b427440478cd605540058349119a0ebc23685b7086207f42228641056e1914032807100da04cc10988850175009e1c6801381ee002c218851507fa06dc17982dc8017011c1eb8013004e114402b800b0a4a12041d6816302ca01841b183bf0a7a116c46680f10672148421c850b0f260db44444061808e0f44026801300ae002c1d6808906ee058c03981450e4a233416780ab0d261cf441b82d3107d015e00b8013075a0f5c1e882470002233402b80e10671015e1bb86930e8e215c16980ea808f0f5c2f0402787ae013400983d10e1608cc00a804700c2002c0268013075a0f441ff80270b8216942e885b5046e1532013c013009a0f4438583d70466005407a804d0026018401383d7001610dc225851d0a4e12242928481075a0ffc1e8870b046600540bb80c90a0e137c24c842901e20ec42cd859f0a86015c2d04027802601341e8870b07ae08cc013801480c3067c00983d10e160f5c0268233002a011e02880278c4e05dc2d44013809a0f441eb802700de067c009866b04660ab421183910842005c0288627086203dc166810f0771009e005806f00260ab420a83d10cd600041338026802701bc123819f0016005c1eb83d1009a10c41d582b505720af4296820300fa011c20f806710aa018433582430026080408780bc8027014411982710c4e004c29b887500f1011e026800b00de0af415a820300fa14b400083d7008e01a408780b6808f0134005806f048e0af415a820300fa14b41eb824301f6065c023810f0a1501f6123887b0242051c0928269048501be037807d06a101be08a800b07ae0134087807d02ae0ab40d68421072211f42eb81af009221ec227869501b21354001806e80fb0fec1d5807d07ae043c1e8866b054d045600b843103820a82087c08306710226228852709121494240851d09be126407881030ba6173c2e285b90aa6015e044831a809b015c00b810f119a0f44335804d03ee045414484a310e602c42e9836f0e8e20ac0c68816822b10c4125847f07ea045417685ea822b078408784bb117d043e087824b08620524156841b0541043e1d682f50291043646381488213078c0fd404d84960132083c465097903d63bf859c81db07e41fe40d3862203d2042c2ab08920ce41e8884508920ce4078838d088a11442928481069200dc04280d30e06002c0b1853f01da08644668211016e190409b855b0d260e02081c4510a3a10a411c83b081db10c429d40e18862129206dc42f07ae08340ef86b7082e10542d383af0a0a00041b182eb0f61020619b808e8047231c011405f8312207202ec5b7053a1e340f983fc807b20b40c68818807300e4424878b007a210201cc8c70a5a00d4001802100ba00e43728845015e03cc1b5889d025a03841a282f880bb1e7c0408634807300d400380390596))) (q (q (ReplayFast.packedGroup 6 0x10fc164863902320a0203ac04900ea021400ac0150b5605dc2ed4085830a060c0508005068d013e0278734803f017400f83fb0109007e00f80650002181438584ee814f20bc40d82770f9101ce33d802680870eb4039400b8086002a044c7b5001500f601e8088814b00f4273408d811a002a050c03d10f5004601e8010813f00f42ac409b807a17fa049c03d0be1023e01e8714807f00f401f408b8c26002a042c4610015020e117800a80f70cbc005407188aa002a033c45300150196221800a80a311040054035807a09ba015c03d04d5009e01e85c480431164005401f83e2002a007c067001d0076005814d00561c2c007844300c9001e005801d003e001c07c801f002e01c4040804104b6004e03d82eb00a1001e005801300e2007c00e8021004e001a010c081003e005c12d80d10096014401a802106f5001e005803d0102075400384a681030cdc00540718016005c309404586ce21d43834007808a0942000c0010015000e001800701b20b4407486c905a61b02034c7e50fc60b4c390406180aa176201ec00b007a004c2ec403d801600f40788061056201a403886470d02177c00e830b06e901c6158888709c610242c082b1075101a6005823100c20ac402d810505e60dbc41b4061807a173a02fc1530bbd0126442800a807b02040054037830a060c0248009012500c6426884f05a61d0a00cc00b08b200c4148808305a600dc41d883f0f0200643dd40378e3a002c169803d006d01760e6800a80ab004c0054051803e0142025c0170095014e1b7810510b101462018034809f20bc1698830809b0bd4079404b803e026a020c017003e0ca201cc05b004e00e201dc33b063100e619585d2806b0c9c2e9403183b6174a013c2e70ba5008606a85d2803f0d842e9401d88d6174a00cc04f0039004616b801e800314b402180270e1e00641fa83fb006a2334002802100621da429680430002009c387801907ea0fec4668035000a00c40c18011118e004c01c865f013e02b401d86770f8a209c3fe877d0f52052c2bb804f058e0b140ba81110116120a01dc08f007615fc0f783970562182a01dc60703de164201cc2c904e60b243d985770fb900c60c1803108b20cdc00a80390d420b2402f40398026188c07886170b5a0ac406b4027839a02cc44240198002004c4668039016600b43fb4001804e00040ef80b3011d000601380190076091c01381cd065e1c3c20c80010a8e01041f4885c80830b2442d403b804e010c2968013006a23344638005000e0084165803b07f2006412f873f079209ac020885280770ff4272828302120be2013c0430a5a004c1ea83fb006a233438788c7004e001401084e50cd6248c02b862f04d600ec07380410fde208c0c488108083139c1a586d90bfd00ee01a8003000a116419b870f0a5a0054020803b080a0364024804a808309ac2ac838b0081012e05780a104d6231c29681af009604d434580de8087110c3da83d507ea0fec01a8043119a231c0028435045e009c27281c90cd6248c0f880570c5e028405c80c509e2196c46c817b00ba085401d85d30612038c16d80ca8087004c0b4844307aa0fec387822f03e20284021804906f600b43f287a506621fa2021c22f088607c405080af000a0604062822509e2237c0fe80708083155c0bb856e806f1f2c22c87d0805f06fc0b6802b00a9009e466810c8017002c2f0401f8016158a00bc30f0ba5002e020802f002e007c00585b7071e153c228851d09d602ac05d85d2803f007c2ec8017071e114428e84df004e055c2fc8618804f1604013801708a2149c2448037014a154c3b585c4806f005c228851d09d61aa417380a70ba5005e01783d300a2005c01b85d308a2147427580a6806f00dc017804d004e014401b802f03fa09142e6825d0dde01a41148415008617e2028c037005e0134228851d01e210a42ef87730caa160201bc02f006e0104028805308a2149424085cf0aa613442e240518ff6177a020c3d3005d00de228851d085200dc08183b100021dd201bc4510a3e10a407881070ba6005e0178037004e0c3c392845d0572112416a810f0cce19d41fd8051002d00de01382b90f2e0214167853d05c6034a017c01f0bb100961278060803f02a400f839f089200dc173819d0f2202ec020868b07b219ac01780250576112419c815c81770d8c2ad80ce806f02a401b801f0ba6114428e84eb0157067c0534037803e00dc054c4510a3a13e428485df07c2007c1c48535055e0f6c231877b0aa5029e2a983410b71026e17f85d2803f007c2c0405580aa03ca04ac06302d902262c085ab0b8a1cac2ed4083906e20d419e87b880df174c235806e807b00f4105407f807a0e0a03ec03d03b101e601e84ce80ef00f43af4073807a13f2038c03d034d01be01e886e80db00f410d4065807a0192033c03d02b1018e01e815080c300f423f40518456040404a402780c2018c07880270bbe1dcc33183e300a1016e1b185d280a311240288580804f0184224838f00b601340058027075e0a2c119826b10ea20cc273884080b701bc030806707a201b40ab88ab05a2112402d83ff0ba6057c250844b0a4612fc28f81550852041c2ed85810b5605dc0c9819105a606d4473877880df018403383d100da1124031805b07fe1284225851d09be187a036c06108e2) (ReplayFast.packedGroup 4 0x1e8c05b863f0f7e0394026809e80071bfc007800312320c8c3a380430de61fd4036807d031e0f140044015801e0d9c12d8285083a109400b8919020a0dbc3a3885705a601dc42c40138056003400783670026096c142841d084a01dc00a4013801a00ac00c80170082022c0094019820a0dbc4284015923200c2000c3fd000200341534003812e000a008c0830005003e0388002801b0084001400b8146000a004c8270d8a20aa002c00301620172001c04900060024002808907f61322004c00b0009000e02a85d9003e02041cf871306be000c01d81690012016c02b400980060e7c0028009012219ac11081e10069000e3358005073e05a41af801f00ca23340e88089010212a416883fb012a00a400780630012027400d80990122003426a800300220054035807f003200e416d858c802b021c05382b10815003e03281fd033e01fa006c02902d20014032824f08e6067c0178730801300141af88cd03a21c4c00480b50cd61a3410f4009800a02e40328079003a13c2002c049000a00dc00a4005809201d41b5800103a2009402c802b00aa05a400081d1003e02140b8818306860014004800d00ce003c16880c7009e01a4049808f013600cc01f408580aa05a400084d707f6130a03ac01f0102015402480750b56173c2ed85d902ee)) (q (ReplayFast.packedGroup 3 0x2c00385db070e173c1588027002216ac0048535074e177c0c7819f04aa16e2004c003000e176c00885ab0016173c158802709ee131436685b90012067c02f400b800e004401e400980060d4c02b85af046a0d5c0374007800603c404685df02a60ac42e74005870e083a001c005000601541b38057010200b40b487f6800b00341b380550006015c0028017000e096a002c169001a0414016836f0fe9000e0088005000600ac040800b00320102002c003000a0294040800b008a014c02040038102000c03d8051008a00ac42980a510b5000e0018012800f011c175804a8007001c00a852d06de041400a87d30006) (ReplayFast.packedGroup 2 0xc2004400180090016173c15880070bb60e7c01385ab02ee000427b8501098a121436681950b7207ac1238057030e008c17987288003000c2d5800b000e176c1c385cf0562009c29a83a70bbe057c0cf80730b72095400281eb07ce19ac00040098006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15471 : (runProg 6 (evenMask 217) (s15471,get4 s15471 0) p15471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u36 := (R (R (R (R (R Z5362 u26 26) u63 63) u90 90) u100 100) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u48 := (R (R (R (R (R Z5402 u26 26) u63 63) u90 90) u112 112) u127 127)
  have u44 := (R u48 (R u43 (R u36 Z2247 36) 43) 48)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s15471 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7588 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 Z1277 121),(R u57 Z2939 57),(R (R Z5580 u63 63) u127 127)⟩,⟨(R u76 Z479 76),Z1637,Z3317,(R Z6218 u44 44)⟩,⟨Z699,(R u7 Z1995 7),Z3783,(R (R Z6694 u44 44) u52 52)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127),(R Z6994 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7695 u28 28) u52 52),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1389,(R u121 Z2961 121),(R (R Z5837 u63 63) u127 127)⟩,⟨(R u76 Z581 76),(R u65 Z1695 65),Z3415,Z6328⟩,⟨(R u71 Z733 71),Z2166,Z3861,(R Z6796 u28 28)⟩,⟨(R u85 Z1060 85),Z2566,(R (R Z5319 u26 26) u90 90),(R Z7148 u44 44)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z7752 u28 28) u52 52),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u85 Z1487 85),(R u121 Z3046 121),Z6008⟩,⟨Z599,(R Z1762 u100 100),Z3515,Z6428⟩,⟨Z787,Z2318,(R (R Z4936 u63 63) u127 127),(R Z6847 u28 28)⟩,⟨(R u85 Z1110 85),Z2646,(R (R Z5347 u26 26) u90 90),(R Z7413 u28 28)⟩⟩,⟨⟨(R u65 Z415 65),Z1582,(R Z3123 u128 128),(R Z6086 u44 44)⟩,⟨(R Z651 u69 69),(R (R Z1894 u5 5) u38 38),Z3710,(R (R Z6556 u28 28) u44 44)⟩,⟨(R u20 Z877 20),(R u126 Z2380 126),Z4986,Z6898⟩,⟨(R u85 (R u71 Z1169 71) 85),(R u62 Z2777 62),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127),(R Z7520 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7593 u28 28) u44 44),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1341,(R u57 Z2948 57),(R (R Z5631 u63 63) u127 127)⟩,⟨Z493,(R Z1654 u128 128),Z3326,Z6244⟩,⟨Z703,(R u57 (R u43 Z2086 43) 57),Z3803,Z6713⟩,⟨(R u20 Z971 20),(R u57 Z2512 57),(R (R Z5221 u63 63) u127 127),(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7719 u44 44),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1393,(R u62 (R u57 Z2966 57) 62),Z5956⟩,⟨(R u76 Z587 76),(R u65 Z1703 65),Z3441,Z6360⟩,⟨(R u71 Z742 71),Z2185,Z3866,Z6810⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z2586 u52 52),(R (R Z5325 u26 26) u90 90),(R Z7244 u44 44)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7766 u28 28) u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1536 126),Z3071,Z6028⟩,⟨Z628,(R u43 (R u36 Z1773 36) 43),Z3589,Z6448⟩,⟨Z811,Z2342,(R (R Z4944 u26 26) u90 90),(R (R Z6879 u44 44) u52 52)⟩,⟨(R Z1128 u118 118),Z2662,(R (R Z5376 u26 26) u90 90),(R Z7445 u28 28)⟩⟩,⟨⟨(R u65 Z424 65),Z1591,(R u126 (R u121 Z3155 121) 126),Z6120⟩,⟨Z657,(R (R Z1923 u69 69) u103 103),Z3733,(R Z6596 u52 52)⟩,⟨(R (R Z912 u84 84) u90 90),(R u126 Z2393 126),Z5016,Z6924⟩,⟨(R u71 Z1175 71),Z2837,(R (R Z5472 u63 63) u127 127),(R Z7528 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7601 u44 44),Z35,Z35⟩,Z1369,(R u121 Z2953 121),(R (R Z5649 u63 63) u127 127)⟩,⟨(R u76 Z525 76),(R Z1658 u128 128),Z3373,(R Z6280 u44 44)⟩,⟨(R u7 Z710 7),(R u121 Z2117 121),Z3824,Z6732⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R u121 Z2541 121),Z5272,(R Z7072 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z7734 u28 28),Z141,Z141⟩,(R u76 Z1439 76),(R u126 (R u121 Z2996 121) 126),Z5972⟩,⟨(R u76 Z591 76),(R u36 Z1726 36),Z3454,Z6392⟩,⟨(R u71 Z749 71),(R u43 Z2207 43),Z3875,(R Z6835 u44 44)⟩,⟨Z1076,(R Z2608 u118 118),(R (R Z5332 u26 26) u90 90),Z7299⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7791 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1547 u90 90),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6044⟩,⟨Z635,(R (R (R Z1817 u67 67) u103 103) u107 107),Z3616,(R Z6518 u44 44)⟩,⟨(R u65 Z845 65),Z2347,(R (R Z4950 u26 26) u90 90),Z6887⟩,⟨(R u7 Z1146 7),(R u120 Z2693 120),(R (R Z5392 u26 26) u90 90),(R Z7470 u44 44)⟩⟩,⟨⟨(R u65 Z431 65),(R Z1604 u127 127),(R u62 Z3191 62),(R Z6154 u44 44)⟩,⟨(R Z677 u30 30),(R u102 Z1957 102),Z3760,(R Z6638 u44 44)⟩,⟨Z917,(R u48 Z2403 48),(R (R Z5046 u63 63) u127 127),Z6938⟩,⟨(R Z1206 u56 56),(R u120 Z2858 120),(R (R Z5502 u63 63) u127 127),(R Z7542 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7628 u44 44) u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1375,(R u121 Z2957 121),(R (R Z5785 u63 63) u127 127)⟩,⟨(R u76 Z576 76),(R u1 Z1672 1),Z3384,Z6300⟩,⟨(R u7 Z719 7),(R Z2131 u107 107),Z3854,(R Z6769 u28 28)⟩,⟨(R u85 Z1053 85),(R u121 Z2548 121),(R (R Z5309 u63 63) u127 127),(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z7746 u28 28) u52 52),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R Z1472 u21 21) u30 30),(R u57 (R u43 Z3021 43) 57),(R Z5992 u28 28)⟩,⟨(R u76 Z595 76),(R u102 Z1755 102),Z3471,(R Z6410 u28 28)⟩,⟨(R u48 Z762 48),(R (R (R Z2289 u100 100) u107 107) u112 112),Z3881,(R Z6842 u28 28)⟩,⟨(R u85 Z1104 85),Z2632,(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127),(R Z7354 u28 28)⟩⟩,⟨⟨⟨Z387,(R Z7827 u44 44),Z387,Z387⟩,Z1558,Z3117,(R Z6062 u28 28)⟩,⟨(R Z646 u69 69),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3661,Z6532⟩,⟨(R u65 Z853 65),(R u62 Z2358 62),(R (R Z4965 u63 63) u127 127),Z6892⟩,⟨(R u71 Z1161 71),(R (R Z2716 u84 84) u100 100),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127),(R Z7499 u52 52)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3205 126),Z6184⟩,⟨Z684,(R (R u102 Z1975 102) u118 118),Z3776,Z6664⟩,⟨Z928,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R Z5195 u26 26) u90 90),Z6964⟩,⟨(R (R Z1229 u72 72) u84 84),(R u120 (R u104 Z2914 104) 120),(R (R Z5520 u63 63) u127 127),(R Z7578 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7589 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1279 121),(R u57 Z2940 57),(R (R Z5583 u63 63) u127 127)⟩,⟨(R u76 Z481 76),Z1638,Z3319,Z6224⟩,⟨Z700,(R u7 Z1996 7),Z3784,(R (R Z6696 u44 44) u52 52)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R u48 (R (R Z2480 u40 40) u44 44) 48) u64 64),Z5209,(R (R Z6999 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7701 u44 44),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1390,(R u121 Z2962 121),(R (R Z5856 u63 63) u127 127)⟩,⟨(R u76 Z584 76),(R u65 Z1698 65),Z3422,(R Z6334 u44 44)⟩,⟨(R u71 Z736 71),Z2171,Z3862,(R Z6802 u44 44)⟩,⟨(R u85 Z1064 85),(R Z2581 u52 52),(R (R Z5321 u26 26) u90 90),(R Z7167 u44 44)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z7757 u28 28) u52 52),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1496,(R u121 Z3048 121),(R Z6014 u44 44)⟩,⟨Z609,Z1765,Z3550,(R Z6434 u44 44)⟩,⟨(R u76 Z790 76),Z2332,(R (R Z4937 u26 26) u90 90),(R Z6852 u44 44)⟩,⟨Z1113,Z2647,(R (R Z5348 u26 26) u90 90),(R Z7421 u52 52)⟩⟩,⟨⟨(R u65 Z418 65),Z1584,(R u62 (R u57 Z3129 57) 62),Z6092⟩,⟨Z652,(R u102 Z1902 102),Z3712,(R Z6560 u28 28)⟩,⟨Z897,(R u126 (R u102 Z2382 102) 126),Z4989,(R Z6899 u52 52)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R u62 Z2781 62),Z5423,(R Z7523 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7594 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1355,(R u121 Z2949 121),Z5638⟩,⟨(R u43 Z509 43),(R Z1655 u128 128),Z3339,Z6252⟩,⟨Z704,(R u57 Z2089 57),Z3805,Z6715⟩,⟨(R u20 Z973 20),(R u57 Z2518 57),(R (R Z5234 u63 63) u127 127),Z7060⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7727 u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u76 Z1426 76),(R u62 (R u57 Z2970 57) 62),Z5960⟩,⟨(R u76 Z588 76),(R u65 Z1704 65),Z3445,(R Z6362 u28 28)⟩,⟨(R u71 Z745 71),Z2186,Z3868,(R Z6814 u44 44)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z2589,(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127),(R (R Z7255 u28 28) u52 52)⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R Z7768 u28 28) u52 52),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,(R u126 Z1541 126),(R (R (R Z3092 u44 44) u52 52) u64 64),Z6030⟩,⟨Z629,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z3591,Z6500⟩,⟨(R u1 Z814 1),Z2344,(R (R Z4946 u26 26) u90 90),Z6884⟩,⟨Z1129,Z2663,(R (R Z5377 u26 26) u90 90),(R Z7446 u28 28)⟩⟩,⟨⟨(R u65 Z427 65),(R Z1601 u127 127),(R u126 (R u121 Z3156 121) 126),Z6128⟩,⟨Z663,(R u104 (R u102 Z1951 102) 104),Z3735,Z6600⟩,⟨(R Z913 u84 84),(R u126 (R u102 Z2394 102) 126),(R (R Z5020 u63 63) u127 127),Z6925⟩,⟨Z1182,(R (R Z2850 u56 56) u63 63),(R (R Z5487 u63 63) u127 127),(R (R Z7529 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7614 u44 44),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1372,(R u121 Z2954 121),(R (R Z5652 u63 63) u127 127)⟩,⟨(R (R Z545 u67 67) u107 107),Z1659,Z3375,Z6284⟩,⟨(R u7 Z713 7),(R u121 Z2119 121),Z3830,Z6733⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R u121 Z2542 121),(R (R Z5276 u63 63) u127 127),Z7074⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z7739 u28 28) u52 52),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R (R Z1442 u84 84) u90 90),(R u126 (R u121 Z2997 121) 126),Z5976⟩,⟨(R u76 Z592 76),(R u102 Z1743 102),Z3456,(R Z6396 u52 52)⟩,⟨(R u71 Z751 71),(R (R u43 Z2210 43) u44 44),Z3876,(R Z6837 u52 52)⟩,⟨Z1088,(R Z2611 u118 118),(R (R Z5334 u26 26) u90 90),Z7300⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7792 u44 44) u52 52),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1553,Z3105,Z6048⟩,⟨Z637,(R u36 Z1822 36),Z3619,(R Z6520 u44 44)⟩,⟨(R u65 Z847 65),Z2348,(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127),Z6888⟩,⟨(R u7 Z1148 7),Z2694,(R (R (R (R Z5396 u26 26) u63 63) u90 90) u127 127),(R Z7483 u44 44)⟩⟩,⟨⟨Z436,(R Z1605 u127 127),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6172⟩,⟨Z679,(R u104 (R u102 Z1961 102) 104),Z3762,Z6644⟩,⟨(R u20 Z919 20),(R u48 Z2405 48),(R (R Z5053 u63 63) u127 127),Z6939⟩,⟨(R u120 Z1212 120),(R (R Z2877 u103 103) u127 127),(R (R Z5505 u63 63) u127 127),(R Z7548 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7689 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1376,(R u121 Z2958 121),(R (R Z5827 u63 63) u127 127)⟩,⟨(R u76 Z578 76),(R u65 Z1689 65),Z3385,Z6308⟩,⟨(R u7 Z720 7),(R Z2157 u44 44),Z3858,(R Z6775 u44 44)⟩,⟨(R u85 Z1054 85),(R u121 Z2550 121),(R (R Z5313 u26 26) u90 90),(R Z7105 u52 52)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z7748 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u85 Z1475 85),(R u57 Z3022 57),Z5996⟩,⟨(R u76 Z596 76),(R u102 Z1756 102),Z3472,(R Z6412 u28 28)⟩,⟨(R u48 Z774 48),Z2295,(R (R Z4921 u26 26) u90 90),(R (R Z6844 u28 28) u44 44)⟩,⟨(R u85 Z1105 85),(R Z2635 u52 52),(R (R Z5342 u26 26) u90 90),(R Z7355 u28 28)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z7828 u44 44) u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1578 u63 63),(R Z3118 u128 128),(R Z6064 u28 28)⟩,⟨(R Z647 u69 69),Z1871,Z3663,(R Z6536 u28 28)⟩,⟨(R u85 (R u65 Z854 65) 85),(R u62 (R u48 Z2360 48) 62),(R (R Z4978 u63 63) u127 127),Z6893⟩,⟨(R u71 Z1163 71),(R Z2744 u21 21),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127),(R Z7512 u28 28)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3206 126),Z6192⟩,⟨Z692,(R u7 Z1990 7),Z3778,Z6672⟩,⟨(R Z943 u3 3),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R Z5200 u26 26) u90 90),(R Z6969 u52 52)⟩,⟨(R u57 Z1248 57),(R u120 (R u104 Z2923 104) 120),(R (R Z5550 u63 63) u127 127),Z7581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7590 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1280 121),(R u57 Z2942 57),(R (R Z5586 u63 63) u127 127)⟩,⟨Z484,Z1640,Z3321,Z6236⟩,⟨Z701,(R u7 Z1997 7),Z3789,(R Z6704 u52 52)⟩,⟨(R (R Z968 u67 67) u84 84),Z2507,Z5216,(R Z7012 u44 44)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7708 u44 44),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1391,(R u121 Z2963 121),(R (R Z5859 u63 63) u127 127)⟩,⟨(R u76 Z585 76),(R u65 Z1700 65),Z3425,Z6340⟩,⟨(R u71 Z739 71),Z2177,Z3863,(R Z6804 u52 52)⟩,⟨(R u85 Z1067 85),(R Z2582 u52 52),(R (R Z5322 u26 26) u90 90),(R Z7205 u28 28)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u126 Z1530 126),(R u121 Z3059 121),(R Z6016 u44 44)⟩,⟨(R Z620 u5 5),(R u43 (R u36 Z1767 36) 43),Z3572,Z6440⟩,⟨(R u76 Z796 76),Z2336,(R (R Z4938 u26 26) u90 90),(R Z6870 u44 44)⟩,⟨Z1114,Z2649,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R Z7440 u44 44)⟩⟩,⟨⟨(R u65 Z421 65),Z1585,(R u62 (R u57 Z3130 57) 62),Z6108⟩,⟨Z653,(R u102 Z1903 102),Z3713,(R (R Z6562 u28 28) u52 52)⟩,⟨Z909,(R u126 Z2384 126),(R (R Z4990 u63 63) u127 127),Z6900⟩,⟨(R u71 Z1172 71),(R u62 Z2790 62),(R (R Z5430 u63 63) u127 127),(R Z7524 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7595 u28 28) u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1358,(R u121 Z2951 121),(R (R Z5642 u63 63) u127 127)⟩,⟨(R (R Z514 u3 3) u12 12),(R Z1656 u128 128),Z3341,Z6260⟩,⟨Z705,(R u57 (R u43 Z2095 43) 57),Z3806,Z6716⟩,⟨(R u20 Z976 20),(R u121 Z2535 121),Z5242,Z7061⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7728 u44 44) u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1427,(R u62 (R u57 Z2971 57) 62),Z5964⟩,⟨(R u76 Z589 76),Z1706,Z3446,(R Z6364 u28 28)⟩,⟨(R u71 Z746 71),Z2187,Z3873,(R Z6816 u52 52)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z2602,(R (R Z5327 u26 26) u90 90),(R Z7268 u44 44)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7772 u44 44),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1542 126),(R (R (R Z3093 u28 28) u52 52) u64 64),Z6032⟩,⟨Z631,(R (R (R Z1814 u67 67) u100 100) u103 103),Z3610,Z6508⟩,⟨(R u65 Z840 65),Z2345,(R (R Z4947 u26 26) u90 90),Z6885⟩,⟨(R u7 Z1137 7),Z2664,(R (R Z5378 u26 26) u90 90),(R (R Z7451 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z1602 u127 127),(R u126 (R u121 Z3157 121) 126),(R Z6130 u28 28)⟩,⟨(R Z675 u30 30),(R u104 (R u102 Z1952 102) 104),Z3756,(R Z6614 u44 44)⟩,⟨(R (R Z914 u84 84) u90 90),Z2401,(R (R Z5035 u63 63) u127 127),(R Z6928 u44 44)⟩,⟨(R u20 Z1187 20),(R u120 Z2852 120),Z5495,(R Z7530 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7619 u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1373,(R u121 Z2955 121),(R (R Z5778 u63 63) u127 127)⟩,⟨(R u76 Z573 76),(R u1 Z1663 1),Z3376,Z6292⟩,⟨(R u7 Z714 7),(R u121 Z2126 121),Z3833,(R Z6746 u52 52)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R u121 Z2544 121),(R (R Z5291 u63 63) u127 127),Z7075⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z7742 u28 28),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,(R (R Z1469 u21 21) u30 30),Z3018,Z5980⟩,⟨(R u76 Z593 76),(R u102 Z1744 102),Z3469,Z6400⟩,⟨Z754,(R (R u43 Z2213 43) u44 44),Z3877,(R Z6839 u28 28)⟩,⟨Z1092,(R Z2612 u118 118),(R (R Z5335 u26 26) u90 90),(R Z7303 u44 44)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7799 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1554,Z3106,Z6052⟩,⟨Z641,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3620,Z6524⟩,⟨(R u85 (R u65 Z849 65) 85),(R u62 (R u48 Z2351 48) 62),Z4956,Z6890⟩,⟨(R u7 Z1149 7),(R u120 Z2697 120),(R (R Z5403 u26 26) u90 90),(R Z7491 u28 28)⟩⟩,⟨⟨Z440,Z1606,(R u126 Z3198 126),Z6176⟩,⟨Z680,(R u104 (R u102 Z1963 102) 104),Z3763,Z6652⟩,⟨(R u20 Z922 20),(R u48 (R u43 Z2406 43) 48),(R (R Z5056 u63 63) u127 127),(R Z6942 u44 44)⟩,⟨(R u120 Z1217 120),(R u120 (R u104 Z2910 104) 120),(R (R Z5508 u63 63) u127 127),(R Z7561 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7690 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1379,(R u121 Z2959 121),(R (R Z5831 u63 63) u127 127)⟩,⟨(R u76 Z579 76),(R u65 Z1692 65),Z3386,(R Z6310 u28 28)⟩,⟨(R u7 Z722 7),(R Z2159 u44 44),Z3859,(R Z6783 u28 28)⟩,⟨(R u85 Z1056 85),Z2556,(R (R Z5314 u26 26) u90 90),(R Z7126 u52 52)⟩⟩,⟨⟨⟨Z290,(R (R Z7750 u28 28) u44 44),Z290,Z290⟩,(R u85 Z1478 85),(R u57 (R u43 Z3032 43) 57),Z6000⟩,⟨(R u76 Z597 76),(R u102 Z1757 102),Z3503,Z6416⟩,⟨(R Z779 u12 12),Z2310,Z4922,(R Z6845 u28 28)⟩,⟨(R u85 Z1107 85),(R Z2637 u52 52),(R (R Z5344 u26 26) u90 90),(R (R Z7360 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z7849 u44 44) u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1580,(R Z3119 u128 128),Z6076⟩,⟨(R Z649 u69 69),Z1885,Z3707,(R Z6548 u28 28)⟩,⟨(R u85 (R u65 Z856 65) 85),(R u62 (R u48 Z2364 48) 62),Z4981,Z6894⟩,⟨(R u71 Z1165 71),(R u85 Z2761 85),(R (R Z5413 u26 26) u90 90),Z7515⟩⟩,⟨⟨Z473,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3209 126),(R Z6196 u28 28)⟩,⟨Z695,(R u7 Z1992 7),Z3780,(R Z6690 u44 44)⟩,⟨Z958,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R Z5202 u26 26) u90 90),(R Z6988 u44 44)⟩,⟨(R u121 Z1274 121),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z5565 u63 63) u127 127),(R Z7584 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7591 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1282 u90 90),(R u57 Z2945 57),(R (R Z5616 u63 63) u127 127)⟩,⟨(R Z491 u90 90),Z1643,Z3324,Z6240⟩,⟨Z702,Z2083,Z3792,Z6708⟩,⟨(R Z969 u67 67),(R u57 Z2509 57),Z5218,(R (R Z7032 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7714 u44 44),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1392,(R u121 Z2964 121),(R (R Z5868 u63 63) u127 127)⟩,⟨(R u76 Z586 76),(R u65 Z1701 65),Z3427,Z6352⟩,⟨(R u71 Z740 71),Z2183,Z3864,(R Z6808 u28 28)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z2584 u52 52),(R (R Z5323 u26 26) u90 90),(R Z7217 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7765 u28 28) u44 44),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 Z1535 126),(R (R Z3069 u107 107) u127 127),Z6020⟩,⟨(R Z621 u5 5),(R u43 (R u36 Z1770 36) 43),Z3579,(R Z6444 u52 52)⟩,⟨(R (R Z808 u72 72) u112 112),Z2339,(R (R Z4939 u26 26) u90 90),(R Z6878 u44 44)⟩,⟨Z1119,Z2660,(R (R Z5374 u26 26) u90 90),(R Z7442 u52 52)⟩⟩,⟨⟨(R u65 Z422 65),Z1590,(R u62 (R u57 Z3131 57) 62),Z6112⟩,⟨Z654,(R u102 Z1905 102),Z3716,Z6592⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 (R u102 Z2391 102) 126),Z5013,(R Z6922 u28 28)⟩,⟨(R u71 Z1174 71),Z2825,(R (R Z5442 u63 63) u127 127),(R (R Z7527 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7596 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1363 u28 28),(R u121 Z2952 121),(R (R Z5646 u63 63) u127 127)⟩,⟨(R u76 Z522 76),(R Z1657 u128 128),Z3372,Z6272⟩,⟨(R u7 Z707 7),(R u121 Z2115 121),Z3823,(R Z6729 u52 52)⟩,⟨(R u20 Z982 20),(R u121 Z2538 121),(R (R Z5246 u63 63) u127 127),(R Z7064 u44 44)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7733 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u76 Z1430 76),(R u126 (R u121 Z2992 121) 126),Z5968⟩,⟨(R u76 Z590 76),Z1712,Z3452,(R Z6386 u44 44)⟩,⟨(R u71 Z748 71),Z2188,Z3874,(R Z6829 u28 28)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2607 u118 118),(R (R Z5330 u26 26) u90 90),(R Z7297 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7778 u44 44),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u126 Z1546 126),(R (R (R Z3094 u28 28) u44 44) u64 64),Z6040⟩,⟨Z632,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z3614,Z6512⟩,⟨(R u85 (R u65 Z843 65) 85),Z2346,(R (R Z4948 u26 26) u90 90),Z6886⟩,⟨(R u7 Z1139 7),Z2665,(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127),(R Z7464 u44 44)⟩⟩,⟨⟨(R u65 Z430 65),(R Z1603 u127 127),(R u62 Z3181 62),(R Z6132 u28 28)⟩,⟨(R Z676 u30 30),(R u104 (R u102 Z1954 102) 104),Z3759,Z6620⟩,⟨(R (R Z916 u84 84) u90 90),(R u48 (R u43 Z2402 43) 48),Z5042,(R Z6936 u28 28)⟩,⟨(R u20 Z1193 20),(R u120 Z2855 120),(R (R Z5498 u63 63) u127 127),(R Z7535 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7627 u44 44),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1374,(R u121 Z2956 121),(R (R Z5782 u63 63) u127 127)⟩,⟨(R u76 Z575 76),(R u1 Z1666 1),Z3382,Z6296⟩,⟨(R u7 Z716 7),(R u121 Z2128 121),Z3835,Z6764⟩,⟨(R u85 Z1051 85),(R u121 Z2547 121),(R (R Z5306 u63 63) u127 127),(R Z7078 u44 44)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7745 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1470 u30 30),(R u57 Z3020 57),Z5988⟩,⟨(R u76 Z594 76),Z1746,Z3470,Z6408⟩,⟨Z758,(R u76 Z2284 76),Z3878,(R Z6841 u28 28)⟩,⟨(R u85 Z1103 85),Z2613,(R (R Z5336 u26 26) u90 90),(R Z7322 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7812 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1555,Z3107,Z6060⟩,⟨Z644,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3656,(R Z6528 u52 52)⟩,⟨(R u65 Z851 65),(R u62 Z2354 62),Z4960,(R Z6891 u28 28)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R u120 Z2703 120),(R (R Z5406 u26 26) u90 90),(R Z7497 u44 44)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z1614,(R u126 Z3199 126),Z6180⟩,⟨Z683,(R u104 (R u102 Z1965 102) 104),Z3775,(R Z6658 u44 44)⟩,⟨(R u20 Z926 20),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R Z5193 u26 26) u90 90),(R Z6961 u28 28)⟩,⟨(R u120 Z1223 120),(R u120 Z2911 120),Z5517,(R (R Z7562 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7693 u28 28) u44 44),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1388,(R u121 Z2960 121),(R (R Z5834 u63 63) u127 127)⟩,⟨(R u76 Z580 76),(R u65 Z1694 65),Z3388,Z6316⟩,⟨(R u7 Z725 7),Z2164,Z3860,(R Z6791 u52 52)⟩,⟨(R u85 Z1058 85),Z2560,(R (R Z5317 u26 26) u90 90),(R (R Z7135 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7751 u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u85 Z1481 85),(R u57 Z3033 57),Z6004⟩,⟨(R u76 Z598 76),Z1758,Z3512,Z6424⟩,⟨(R u76 Z785 76),Z2316,Z4924,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u85 Z1108 85),Z2642,(R (R Z5346 u26 26) u90 90),(R Z7392 u44 44)⟩⟩,⟨⟨(R u1 Z398 1),Z1581,(R Z3120 u128 128),Z6080⟩,⟨(R Z650 u69 69),(R (R Z1893 u5 5) u38 38),Z3708,(R (R Z6554 u28 28) u44 44)⟩,⟨Z864,(R u62 Z2367 62),Z4985,(R Z6897 u44 44)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z2766 u118 118),(R (R (R (R Z5414 u26 26) u63 63) u90 90) u127 127),(R Z7518 u44 44)⟩⟩,⟨⟨(R u76 Z477 76),Z1635,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6212⟩,⟨Z696,(R u7 Z1993 7),Z3782,(R Z6692 u44 44)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R u48 (R (R Z2475 u40 40) u44 44) 48) u64 64),(R (R Z5203 u26 26) u90 90),(R Z6990 u52 52)⟩,⟨(R u121 Z1276 121),(R u57 Z2938 57),(R (R Z5576 u63 63) u127 127),(R Z7586 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15471 ok15471)
