import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s10001 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 12885590080) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 3252619) (lf 118757322850326) (lf 2080595991)) (node (lf 35738356244527) (lf 83570400772120) (lf 35738356244527) (lf 35738356244527)) (node (lf 6107586635) (lf 864790090139303988) (lf 6107586635) (lf 6107586635))) (node (node (lf 614411) (lf 3227943) (lf 119860189937736) (lf 614411)) (node (lf 55528357404677) (lf 1116976278524854283) (lf 55528357404677) (lf 55528357404677)) (node (lf 109964384813188) (lf 864776897073512476) (lf 109964384813188) (lf 109964384813188)) (node (lf 7181475939) (lf 12080513076) (lf 7181475939) (lf 7181475939))) (node (node (lf 29139004465171) (lf 3522871) (lf 868436) (lf 29139004465171)) (node (lf 7449600047) (lf 688139) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 12214255660) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 100063075139638) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 3359063) (lf 15033253984) (lf 1253401)) (node (lf 11437512780695877238806) (lf 83569595072536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 7517012012) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 123152013983802) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 119859653066816) (lf 2483200005)) (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 10469343260) (lf 105565935550638) (lf 105565935550638)) (node (lf 745557) (lf 105565196386356) (lf 745557) (lf 745557))) (node (node (lf 1433759) (lf 3391789) (lf 136352864600136) (lf 1433759)) (node (lf 10847144907794593103878) (lf 1116991671687872523) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 119857237147676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181459491) (lf 105565330604086) (lf 7181459491) (lf 7181459491))) (node (node (lf 83418980732527781374738436) (lf 3473723) (lf 1008923970986836054) (lf 83418980732527781374738436)) (node (lf 62126769446929) (lf 16643981323) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385285) (lf 475180) (lf 5973385285) (lf 5973385285)) (node (lf 974947) (lf 12214730806) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 3514795) (lf 868452) (lf 14563877015)) (node (lf 2039991) (lf 105563317338136) (lf 2039991) (lf 2039991)) (node (lf 53332287332425) (lf 16643981356) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307161176) (lf 7517012026) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 73735) (lf 3277077) (lf 12885721152) (lf 73735)) (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028272) (lf 810733701544968220) (lf 175926223028272) (lf 175926223028272)) (node (lf 696349) (lf 12080283700) (lf 696349) (lf 696349))) (node (node (lf 1543675923) (lf 3391797) (lf 14362001492) (lf 1543675923)) (node (lf 26941055131685) (lf 1116992771199516683) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 819754091852234796) (lf 7449731147) (lf 7449731147)) (node (lf 1612353545167495266) (lf 1116992771199762486) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 47830836387863) (lf 3440961) (lf 123159932829786) (lf 47830836387863)) (node (lf 3557187603) (lf 83569594957848) (lf 3557187603) (lf 3557187603)) (node (lf 12544182333624451366932) (lf 13422362668) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 12885426234) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 3457383) (lf 16643981424) (lf 1286173)) (node (lf 2039989) (lf 10201235480) (lf 2039989) (lf 2039989)) (node (lf 66526426865689) (lf 8264961099116549947444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 917562) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13490135177) (lf 3277083) (lf 109957874352200) (lf 13490135177)) (node (lf 2886000675) (lf 83565836697611) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 85767544586268) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1008905279289163828) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10134659219) (lf 3522869) (lf 7114358868) (lf 10134659219)) (node (lf 3288719403) (lf 475147) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 12080021548) (lf 5839167571) (lf 5839167571)) (node (lf 1630361895557480490) (lf 117659958689846) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 819742003801809042) (lf 3342661) (lf 123152416669792) (lf 819742003801809042)) (node (lf 169328347742228) (lf 7896026202248525037592) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798002144061571222) (lf 14362001452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 136347495596090) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971467575444) (lf 3457393) (lf 107762072190996) (lf 87971467575444)) (node (lf 1414164371814629418) (lf 119856968712216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930391) (lf 98961684119604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326211) (lf 109964048269376) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 8265105220901695832128) (lf 1597573)) (node (lf 4228112411) (lf 3375481) (lf 107763951239216) (lf 4228112411)) (node (lf 35738356244511) (lf 10201415704) (lf 35738356244511) (lf 35738356244511)) (node (lf 6107586587) (lf 7896071253637961613364) (lf 6107586587) (lf 6107586587))) (node (node (lf 9887580933094851559428) (lf 3195179) (lf 123158724870216) (lf 9887580933094851559428)) (node (lf 55528894275589) (lf 7113900043) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909065) (lf 864776897878818844) (lf 15503909065) (lf 15503909065)) (node (lf 6778806339) (lf 136351522422836) (lf 6778806339) (lf 6778806339))) (node (node (lf 46732801122323) (lf 3359035) (lf 917588) (lf 46732801122323)) (node (lf 12819243183) (lf 123152013983751) (lf 12819243183) (lf 12819243183)) (node (lf 5973385299) (lf 126450682773548) (lf 5973385299) (lf 5973385299)) (node (lf 202317723713616) (lf 12214632502) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 48930482233367) (lf 3408215) (lf 15033303136) (lf 48930482233367)) (node (lf 1499317) (lf 10201022488) (lf 1499317) (lf 1499317)) (node (lf 66526426882121) (lf 819244) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 1117015860944044090) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 1008911876358930496) (lf 4630683653)) (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (node (lf 105565935550622) (lf 810733698726395932) (lf 105565935550622) (lf 105565935550622)) (node (lf 745501) (lf 109963242962996) (lf 745501) (lf 745501))) (node (node (lf 5435957261) (lf 3440941) (lf 117654455763028) (lf 5435957261)) (node (lf 58827831877675) (lf 12080021511) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027415693) (lf 1008892085149630492) (lf 14027415693) (lf 14027415693)) (node (lf 195719848542276) (lf 109963377180726) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 99516339658901) (lf 3350935) (lf 14362116182) (lf 99516339658901)) (node (lf 105564995960976) (lf 864774695634173976) (lf 105564995960976) (lf 105564995960976)) (node (lf 5973385237) (lf 105558753935404) (lf 5973385237) (lf 5973385237)) (node (lf 974899) (lf 136351656640566) (lf 974899) (lf 974899))) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 16643981412) (lf 7969714099905612644488)) (node (lf 1581237) (lf 109961363914776) (lf 1581237) (lf 1581237)) (node (lf 66526963769429) (lf 7084369478396991160372) (lf 66526963769429) (lf 66526963769429)) (node (lf 25233924184) (lf 819258) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 188423) (lf 3227927) (lf 12885770304) (lf 188423)) (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028256) (lf 98966515908636) (lf 175926223028256) (lf 175926223028256)) (node (lf 1567305452923551772) (lf 963869283820683316) (lf 1567305452923551772) (lf 1567305452923551772))) (node (node (lf 5570207763) (lf 3424565) (lf 14630469716) (lf 5570207763)) (node (lf 1351106279510458404) (lf 12214255623) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 98961684070444) (lf 1712209) (lf 1712209)) (node (lf 1612353544697692198) (lf 12214501430) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 47832447000599) (lf 3522881) (lf 14630551642) (lf 47832447000599)) (node (lf 3959873587) (lf 10200907800) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 117653516222508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 13422362682) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830107) (lf 3391851) (lf 82473304375316) (lf 2214830107)) (node (lf 1581209) (lf 963853890255241240) (lf 1581209) (lf 1581209)) (node (lf 66526963769417) (lf 819754095744565300) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 16643981370) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106507) (lf 3178785) (lf 13422461000) (lf 106507)) (node (lf 55528357404707) (lf 83566776221707) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042021443) (lf 1008892084880883740) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958062240) (lf 123157382692916) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 10403111059) (lf 3359031) (lf 819284) (lf 10403111059)) (node (lf 3154468903) (lf 105558753935371) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 100061195714604) (lf 5839151171) (lf 5839151171)) (node (lf 62129856929895) (lf 119858981978166) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870386017198226) (lf 3244363) (lf 15033204832) (lf 963870386017198226)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 14630469676) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 688186) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971467526284) (lf 3482023) (lf 118757188632596) (lf 87971467526284)) (node (lf 1414164371814629402) (lf 83570400722968) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622509721) (lf 1008905279020417076) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 963875879145603136) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 963875880085143616) (lf 1597587)) (node (lf 10805829783) (lf 3408249) (lf 107764890763326) (lf 10805829783)) (node (lf 35738356211759) (lf 10201464856) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489244874) (lf 864790091213045812) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 81605370723245044590002182) (lf 3244331) (lf 13422592072) (lf 81605370723245044590002182)) (node (lf 10773348923200854310916) (lf 136347495268363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 85768618541084) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 12214288438) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801155093) (lf 3391803) (lf 16643981396) (lf 46732801155093)) (node (lf 62126769446959) (lf 123152013983755) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933445) (lf 7114014764) (lf 5704933445) (lf 5704933445)) (node (lf 202317723713584) (lf 126456051843126) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10330573011789929414664) (lf 3178845) (lf 136354475212896) (lf 10330573011789929414664)) (node (lf 1581239) (lf 864774698050256920) (lf 1581239) (lf 1581239)) (node (lf 48934106505241) (lf 868396) (lf 48934106505241) (lf 48934106505241)) (node (lf 206716307161176) (lf 15033172026) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 123158187999296) (lf 4630814725)) (node (lf 35736342700049) (lf 3506553) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015575691422) (lf 810733700471226396) (lf 105015575691422) (lf 105015575691422)) (node (lf 794709) (lf 1008905279020630068) (lf 794709) (lf 794709))) (node (node (lf 5435957257) (lf 3457325) (lf 117654858416212) (lf 5435957257)) (node (lf 90067113590792198824411146) (lf 12080021515) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 10469802012) (lf 5436465227) (lf 5436465227)) (node (lf 195719848542244) (lf 963870381587464246) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 810731505810817156) (lf 3375425) (lf 126458199326806) (lf 810731505810817156)) (node (lf 3691421747) (lf 83568521216024) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 963875879145439276) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 900825483422728250) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 3457381) (lf 917610) (lf 1269787)) (node (lf 12953493657) (lf 83569997938712) (lf 12953493657) (lf 12953493657)) (node (lf 66526426865737) (lf 819754093865517108) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712122584) (lf 15435874362) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 319495) (lf 3490073) (lf 12885819456) (lf 319495)) (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 819740901605031964) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195735) (lf 117659824472116) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1812127763) (lf 3473717) (lf 123152013983828) (lf 1812127763)) (node (lf 1351106279510458380) (lf 5637619723) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 963869282075574316) (lf 62127843434569) (lf 62127843434569)) (node (lf 1630363545429098570) (lf 963870382527004726) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 14630649946) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 98966247473176) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441748119) (lf 6711574572) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 123151745450042) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378261) (lf 3285391) (lf 96766955749396) (lf 1946378261)) (node (lf 2040001) (lf 963853890657894424) (lf 2040001) (lf 2040001)) (node (lf 53332287234073) (lf 100067638165556) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 900825484228100160) (lf 3260675) (lf 3260675)))) (node (node (node (lf 221195) (lf 3178789) (lf 963880278131654728) (lf 221195)) (node (lf 55528894275619) (lf 83568521052171) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 85769423634460) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709555343520) (lf 12080414772) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 14161207443) (lf 3408183) (lf 15435874388) (lf 14161207443)) (node (lf 7449468971) (lf 117653516222475) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 963870381587218476) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929871) (lf 1008906378800791606) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 963870386419859607) (lf 3277139) (lf 126458870415456) (lf 963870386419859607)) (node (lf 11437512784544503578662) (lf 100065759117336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 15033172012) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 14362001466) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 3359091) (lf 104463671476246) (lf 2214846491)) (node (lf 1414162721943142426) (lf 10201366552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930377) (lf 98963563167796) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 1008911876090396736) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630618117) (lf 3195149) (lf 117660629778496) (lf 4630618117)) (node (lf 10671579287) (lf 3424633) (lf 118760007204926) (lf 10671579287)) (node (lf 35738356211743) (lf 85769423519772) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489244826) (lf 864790092018352180) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1302673) (lf 3309867) (lf 13422641224) (lf 1302673)) (node (lf 10846928735012479320070) (lf 360455) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211803272) (lf 963856088875843612) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7181459523) (lf 7379562420672666271798) (lf 7181459523) (lf 7181459523))) (node (node (lf 46732801187861) (lf 3440955) (lf 119861129461846) (lf 46732801187861)) (node (lf 62126769446957) (lf 136347495776267) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933397) (lf 7516667948) (lf 5704933397) (lf 5704933397)) (node (lf 202317723467824) (lf 12214681654) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893333) (lf 3318163) (lf 7517061220) (lf 10268893333)) (node (lf 1499289) (lf 8486367048604578218008) (lf 1499289) (lf 1499289)) (node (lf 66526426882073) (lf 917548) (lf 66526426882073) (lf 66526426882073)) (node (lf 25233924214) (lf 7114358842) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 105560633278528) (lf 13221666949)) (node (lf 87046200935750735069642768) (lf 3539321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 8264952078723155656732) (lf 1581121) (lf 1581121)) (node (lf 794653) (lf 98962758074420) (lf 794653) (lf 794653))) (node (node (lf 5436088337) (lf 3375413) (lf 117655261069396) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 100061195714571) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 85769424027676) (lf 7449747535) (lf 7449747535)) (node (lf 195719848296484) (lf 100062269702198) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 47830433718291) (lf 3408193) (lf 14362214486) (lf 47830433718291)) (node (lf 3959857203) (lf 963853888912719896) (lf 3959857203) (lf 3959857203)) (node (lf 5704818709) (lf 12885426220) (lf 5704818709) (lf 5704818709)) (node (lf 1666396739890462770) (lf 1008911876090232890) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 3539301) (lf 16643981418) (lf 85232590831888008332066826)) (node (lf 1482905) (lf 83570400591896) (lf 1482905) (lf 1482905)) (node (lf 48933972287513) (lf 7896026217641687826484) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 868410) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205138888510980100) (lf 3162395) (lf 136352327729216) (lf 9740205138888510980100)) (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 100066027552796) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 119858847760436) (lf 1843297) (lf 1843297))) (node (node (lf 5570224147) (lf 3506485) (lf 15033172052) (lf 5570224147)) (node (lf 1351104630041640972) (lf 136347495383051) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206729) (lf 98963563118636) (lf 15101206729) (lf 15101206729)) (node (lf 1630363545429098538) (lf 9150548930943806783542) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 118209782161559) (lf 3178821) (lf 136354072559706) (lf 118209782161559)) (node (lf 169328347856916) (lf 819738700702728216) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610110881943) (lf 688172) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 6711574586) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830101) (lf 3309935) (lf 104463537258516) (lf 2214830101)) (node (lf 2039961) (lf 117657945423896) (lf 2039961) (lf 2039961)) (node (lf 66526426767385) (lf 864790088797077556) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 7896107289032050409536) (lf 3293443) (lf 3293443)))) (node (node (node (lf 352267) (lf 3211559) (lf 117661166649416) (lf 352267)) (node (lf 55528894341157) (lf 83569594793995) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868501719538221060) (lf 7896071240443822080028) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040483) (lf 12080463924) (lf 6913040483) (lf 6913040483))) (node (node (lf 1220629) (lf 3424567) (lf 136347495776340) (lf 1220629)) (node (lf 4228243495) (lf 136347495596043) (lf 4228243495) (lf 4228243495)) (node (lf 102157552558725185994768402) (lf 1008906378532012076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856929839) (lf 123157516910646) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851410) (lf 3490133) (lf 1117015860944126048) (lf 963870386419851410)) (node (lf 11437512784544503578646) (lf 83568521330712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 7114358828) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 14630469690) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 3391859) (lf 107762206408726) (lf 4228128799)) (node (lf 35738356244535) (lf 126454038577176) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622395033) (lf 12080070708) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 105559827841088) (lf 3514795) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p10001 : Prog := (q (q (ReplayFast.packedGroup 6 0x1cc21340ed88360fe40b880ed05d507760f381d50755021604283a7010a0c6c1e6408587a603fc1d5405d810a01720c9c0cf094101ce0d080d7028a0f5201ac0d300b603fc0ee8081022600d4039806f040a064a1dbc13907a90ec6036805a837706ec21b43ad80a6120202ac0ff00aa122a09ac1bd026a070a177c45901560f8216dc1d307b105660ae82ee828305040ac42d9872a05741c842d785ae0eb416d815d05b10eb60af8171076d0b5e16b83ad02ce0ec2189c31303220e42011c02306fd016e07f805a861f0644187438d871a0c3213dc0cf04f50cb621d819106590f660ea83b880a303fc0698214809f014402781f08513027c14442f7886205c417b43d581a609ca109c09f04d608c410981ac867f0f6c0c683e4835f0f640c683e282af118c0c684428243055c00a400f819e06ba001c00f0006048218dc0ff07f1069605581a4863305b4219421184220352015c053005505860b0816b07f500b609780c104190046016801085230dc419f809f07790a1e0c6845a84df0f741dc80ff080d09a606380668473123c24a848a839709f40bc826f039608e212ec25d0636063418c425d831e06441ea40d7893609f2068c18f031a0c92020c0d10082035a10fc1d5043e0932109c1cd01a9075e0cf81d68407075412e40fd819e02ac07e40e1813e005a044c27f02da126a033c48b01fe080a02dc0d301f50056044805c8027004c00a80e08063084c0f9813b006100e6033803900b507260228286802f005c0e48268802f0a440f340118022005a080c10102210d4e023849684db033c0e740dd81a603fc06e408180fa0202086c10d0485097612e81e68167106c0c48420816302ac059408787ea05740b683f680b30654136405581620442011c0ff06e9001e00380228077021c01d8058806300c402a417382e60da2179c0ff07dd05ce23780ab07e505a60b482f302e505a6214844502d21192179c16d02d6108a176c2ed02ba05c417942ef82ce0bba167c35302ba05c4167435386a6059c16642ed885a059c17643f587ea058c1fd41af835e035224ec1d5079106d60d081b4836312740f24127837606c200cc137003205fc09344ad83b612ae0be81ec833b05f40ce429382c210aa134c269035904c60ea8292825304c4094449183ca124413a44a9819a011406b44a7831a1102252c18d072106de0d081b689470334250c09f04f500f601e805a893f06342194437818e07120b9c43702e6106a24ec1d503a20f120d2c1a5037606da1b7c1d503a60dba249c0c702210a462498285039a0a42134c1cb04d1126e24881e483f707ec0f3417982f209f2190c19106410a4e066829283af03340eb81ce871b063c1c6445f831a117a002c005091d0c3e0c6830e8893027c126c0cd01a901360ae816b08910016066824c80070014001804c821b043408a42398472035a14ac295091d01ae00c806a814f07541ba402b83a6029a011c02b004502fe00e801f04a902de04f80b6814f057409c8152812b025405f80a68933031c08a42358156122a06cc09f01b206be11a81ae852f087c24b4295850a08c424b429383ca073c14142918462035213cc27903d50a261348270850f08c406b40818102020c24c428184ba07aa13fc11d04fb06840d5427b834206b4134c26904dd09e61428231048509de0b88045093908d61168234846708cc13c4275834206b210ac1d9042907760ea81dc8403091411e41dd81be07a4100828e833b04dc0ce41798922079a024c1dd02f207b2005c00b0091025e05c8097016202ba02fc0870076017a086c23304a1030e061810c84e3067c0d6426d8282061a134c23901a9099e00d801f01690996048819884bf091c119824284bb0a1c08940b5818e02d212ac0cf01f90086010801f037306840dc4185828206540c24241819e03e20a6c255048101260a6804881770124012c02503e9026605d8098814f005405340af803e02ba037c01d00dd015600980548253008409440238036008a11fc289047d08a614a822883e70a040f94255852209fa0f7c29103dd094e12a82528473095411c425984d2097a125c27b04e108b613d826c839f0a5c0e74217849609620fcc26704ed04fe13a813e839f09f40e7419384ca064a09fc25d027d00060fc800083ef07dc00041f583ea00020f9c1f3000107be0f78000842308d4104c27b045908161488216804b09d41084017804a08241488205002d09fe104802484e70a5413f81ce83e30004012827303e1089e13382268417082c01240ad803e02b2122c29504890a1e1288289050d083e10780248487033c06b42038222080c121424d849a035213cc0cf01a90886140822084470a5c121421f849a079a103c49b03cd02a614982068133007c00a8099015202bc10f82930445083610680248153026405442138502084a10cc275043109ce149820a8483086c04741fd852a09ca085c1fd04f104260858029021108061008240892b1254121449d83d2126e06b824d850a08c614a823083f70a1c0fd82510221080e101824c8933044c06f824d04770a5c11d4497819a035a10ac05301bd07fe0ff8214892b0a5c141409381260672130c29704c108ce1448232811b032404681148927079c0d68491850a09ae14a826a891f07540f4448d818e071a245c0d301fe03e2244c0c70165) (q (ReplayFast.packedGroup 6 0x940ea81e7050a0914005818d0301009600880ef07120d3c0708410804305ec0c2819502560992006c0cd008d002e0ea815903cd000600880ef000100160ea81e7050608ec0668013051e094c145810b050a08a41338499086e031c246802f037e06f408381fa8003002c008800505b207540f38285046201840008497009a00fc006805f00420d4c0ae402183aa079c1428231092e0914192807500b60f5a006c31103b900160058011000a0094006814103aa079c14281a101ae00840c8814507aa0c2a010c19703aa079c1478253050a0914186818b006a0de2006c061032e0cb40ea81e7050a08c424b821f00120a0c11d80cd00260a3c12981fd048a068406b8021001a128c04e8183026201040c58077017a04ec01a828103e60414112825b015a06dc09481b8804b00941ce802503aa079c142824505060c1c025c0a106fd0096008800b00c201c4006830e800b001414980050016004403080d103aa079c142828f04a609140068183031e062c01a825c800b009403881d503ce0a14122800504090096038800b0022018400681d503ce0a0c01280d30472026c199402586f206341bd400d83aa124406b800d03ce0a140fe802103420a0c11d82450462033424b809d0262060c0098125027604f405d400b804a0ffc0058320804b002c0a381d503ce0a140d081cf02721002005c06b0022009400581e300be075404381e5050a09ac039827f0821002e01f804b03aa079c1428231092e002c1c2813903420534139406b802203bc0088025011a017c04381d503ca0a14118811a80bf02440bf806b00be01e2046c1d5007e012c14b838080c703bc0084025804a07540b081e5050a0ff4201840b027206841ea83ce804b058400880ef03aa07941428231031a046a008c025060600440b88441004b018c01282dc80c700440b88025076500ce0e58374804b0044012803303aa079c142824504d6018c0a4827d0119018e012803303aa079c1428245059a08d416f4033804a0ba2005c383069a128c202400183aa079c1428231092e087c00482830476033400981fd034200840bc809d0016064413980410316045c0fa8001027e085c0b1811e804b0094008806302e20f6a012c12705d1002e00481e7050a07f40d0802102f202741398033022e0094005406383aa079c141823b01a603fc06f80630405053606681a8824f00440b88400820f041c0a64011824e0f1c09381e9002206c414281fd07920e941a081a5078907a6093837507660e9416e804504f106ee0f5828504d6020c0528275034f063414841278376049c0ea81e5051e094c23681a706c906ee093841283030d441ae412783aa049c0f28285048a10441b1823507d5049e0c081d5034207a424780d7050a0a2c125810b03fe00440a283d5024e0fc40dd83ec824f0d0c093834683ff123c14281d501ae060c0d0814507aa0dfa0f4c1a1030207540f280d7050a05140e7c3d507a106a606983768307123c14181d5019a026a0c0c48f02b30a141228306824b112405e411b87fe0d2c2248380817b003401081a103aa033424b809d0262004c08b803303ee07d4113813f0302060c0da81b900b602f405640a586da0ebc070833a8143034c04d408d85a208d4170408981120d7a01bc3b501c20cf2018c0370061022602a83e6802303bc0718011011203ac24e815907920794141823b0119026e0d08179028a073a046c305082a113c02883f0811303ac008849d03c6110c046831b024601cc044846c811b05c40a4830102f20bea008c0e301de0042032c4a708c1013e143843a802300440f18073005603ac187804f07660f1c16e811d0149013e0ea81e5050a0a3c027825303520d92027c24504d609fc183402b82da05dc178401181c603ac0778125024600ac1a083c703c60b5c1d983a905b607941478253051a07fc145810b050a08a40638267091a10dc09781bf05ba0e9415983c3077202c406b849902220234050809b029e046c03f8011009e0192015c2db00560b3c0f2828304760d3c1a482d300a20d62015c2db00560bb40f2828f04a606a620981a7818e0bcc088402b85b6059c0f28285048a0c1c0158411080e06841db83d080570794141826104720f7401582e2828f0fec0c8831e814b09f4116828b076605c40f54083877a06341d7400583aa06240c6839905860b1422c8005052a07a4004814700860a1409882450352069c0fa81ef0432087405283e105de03f4120808300dd0c1e22083db080208d41ab42f5862a0cbc1838323046a0c720aec15d064d05660ac842f02e20bd20b5c37102d60db21aac189072108161aa83d6809b01341024355875e10e41aa823507fd0bfe21e817105fd0d8621e816b08b90d4611a83e4861f0c3c1e1432b877e06341d9431b88ce0f041b083e90472103a188c16302da10aa187c41108d20d8c1f58239815608e213bc1d5019a09da17bc1e300e50a4e187838c82c30584201815d07f905060a0838e840b0a4c21a41dd883a057420c416988020634206416785ee05740b382f08283064418840d181a20cac0c8843481db06540a0407380e610a2023c047040d01ce0398425071602ce070835080e710a403980b3021e03b2059c07307a602cc1d5841b07f205a40ae81dd083e0a1402c8245076101ce1e984250756106c0ea81e5050a) (ReplayFast.packedGroup 6 0x27c022804a8047008c0154009804a002202bc02504dd00062558000809f0674000404d895a0002024c17d0001011e0f680008087077c000403f83b6000201dc025080d00c60128400805f0094172402d804a0e1a015c025071100a601282e6803f00941b5401d804a0b2a00dc0250751005e000804900c5004607b8000801f01240004005800203a407b801d02420012006c0250211001e0748001804a003c0058011002e00340558007019e006c01d809f0001001600f8004804b002c07a8024804f05bc0164001800211aa012c0010049006e0008416802f0004238401180020fca007c00108dd00360008368800f00041d14005830e003a000c007087600040738007001a001402282fc800b0014142800d0462090c00383ea801b00f4003c03f0016005c008800d00e200a406d800501c20a14145828f074209ac114824b0216094c24684370926126403f802f018204bc070837f0556015c02c804f044202a40fc8007038207440cf8271012a06ca003c27d0156001c05a40178016009a008c34f00160ce40148005051e094c145810b06ce00440648115005e071a008c00b005200141428245051e094c1a480cf008600cc0cb800d0462090c008826b0056005c051809d054e0d9c01880470516042c0fe807100be016c00d804d038604b40da8364809b002c0068005050a08c41a4824300220a9c00b80a3013a09ac015804d044e017410c8367048a01c40de809704aa019c037401b838a006c0e3405b80620a9c067804300be0134113805b04ae086c08980f9011e02bc022827d026a047a021c103022601f407d4031818a0402015c1a3006206aa008c04300550036032800d013e0042006c00b001a0014142823104d609d40d681cd01aa0e7a033c18900550196005831280c712b4226402587e60e8c2358369032611ba000c00100c603cc01283c305fa09dc21d406381d600941ce4055823a00b201ec00b073900b6005838b007a00b401980f5009203dc20f82eb08360eac25480cd045e08ec0428214807b03a4016c00b071610a4059842480330154126400583d600140738166800b079c0e881eb003200141b0401983d6048c0738018800b079c0e881eb05fe10f400281890079006e00d802c80bf006c0f8405d803607d202dc01b03dd016600d820a80af006c106404f8036083a026c01b03ed011e00d81f280770844244400f8076115c07a84090866003c229403d8076115c0ef804d008e108201dc03b007a114a026c04f08ae03dc026404f809a039c00080f3009b10cc005839705f201140278457009a09e41ef404f85f2013c223800b072e10cc09c804d01d20eec06681d900a6004e0e48012809f012424f8450809b013417c817702ea059422b84510092111a026c31901ee115a007c00b001e115c1cb803d81c20d6a007c10f00160e5c007803302fa03dc02480e905f2111c1dd83df0212057c07f84868077002c1cb400f88420474007809f06b5003e00783de803f055401e401d80d200ea00dc00b003a006c15681eb057201340a582c0803b0a140058245055a02fc15c401b859200cc00e800b055a03dc00d8049009d006e156801b008a013415c401b8036007c14c829b017e092410480b7053d013e15d829d057a0ad405f8247047e014407482ae803b03d415282c700160aa400e822f01e6039415082b109520afa00ec01d044603f415b404d84be02fa025c00f05c5005602e80150335011e2558032807f0394012403780160dca01ac051040208d2019c157067e00d40198037018e019c0558064806f00fc0b44033865603a40058035006e013c0708032807f039401f8025009d00fe0058033007e013a020c0b1046608aa01fc035013e03d40d7827b08be10fa01bc465031a111201ac35d031a0d5a019c4a5073500c60a7802a80530004012c00b005200940c6802a80530034014815b012604dc17b816d00570e440708356805300ac0f582850506084c1a081d5019a00a404d83568057029c1cf839103ca0a0c0258374804b00941cd400d80160032014c0e106c9003618980e106820d5c0068308804f0e24070834e804b03841ae40218662014c19a400d83aa003200cc02b083605c4175401384c6054a008c35703220c22005c0e301d603c4000836907e611c420b83cb02e609a2004c029004e032a002c1e102f6015c0764001800a00041e3400580c6001400083c2800b00440008009000a002c1d98191062d002e0528189077605ec04881950042099403d8137007e0bdc08e8032800b00240008011000a0a14135827d0232029408e801905ed002600880ef00020024041816b014a069c00b4009800206ea002c1e703a600dc1b7400180c600440308001000a0e7c10f81d503ce0a3c1298285048a02240ea81e7050a0914141823b019a081c10f80090026038404e82a3068a03fc02d848b01ba07ec06f8081017202bc04c8225033e00c41364005882600060ea8011000200940f3828b051e042c1298005006a05ec005804103220c242468499031204cc0458199032a0ca2020c005001607540f38285048a064417a4005802203bc00080350022024403881d5004a079c142824504620184002802100b201ec036803f00b6125c1bf4005832e0104023818906b600141cb404783121152020c19708860e440028356806b))) (q (ReplayFast.packedGroup 4 0xe00180070045000e0028033001e018400180db06aa005402980db001a11f2002c033001e0e52001c00706e90006000801300160df4009800100160cdc0038037000600ac1c94003805a00d41cf40018016004c1c88013000600cc007800102be0e52000c00100860124007847b007212041ba80530729000e00380050012030c0058013007a004c1c8806100aa008c242800308ed001600580130722004c01e80270026002c00380610036000c23a847b031200cc002800f002e11ca00dc055002611e4241802b0016001c01c847f002f005c0638020802f002c003801f00a600ea00ac0050029004e0098017000e0eca00bc0130036005c0098007007e0d04063810d074900fe0098033000e022c030804f0786015401283408037001c1e440178026001c00d4013819a005c018802b0076014c0ec813902be004a00bc497045e00fc028815f004e00cc0a1800f0096005a01fc03f00a3125c117823b0066003c218804780a20f6a01fc4970462093c11b825901b600cc007803f02a204e42278359018e015c088403f8066125c0a2803f009201540238033001e112a023c22f04c2014c0ec8152807f00cc0078497045e036c0308015008e00fc1d68033001e1134025c1d7089500ae0078032803308f411f8231048a094400c402581b2) (q (ReplayFast.packedGroup 1 0xbc17180cf003a0a24014804d00aa0092001c3050003002c0038003000a000402283b300620f6c00c8356800b00040018045076600ac21880470061) (ReplayFast.packedGroup 0 0x4401980030002002c16a800505fa0b8c16980c7013e010418140058062))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10001 : (runProg 5 (evenMask 217) (s10001,get4 s10001 0) p10001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s10001 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R (R (R Z5616 u63 63) u106 106) u127 127),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),Z3854,(R (R Z7288 u52 52) u116 116),(R u7 Z716 7)⟩,⟨Z1555,(R (R Z4898 u117 117) u120 120),Z1555,Z1555⟩,⟨(R u46 Z2300 46),(R Z5342 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3501,(R (R Z5686 u63 63) u127 127),(R u7 (R u1 Z207 1) 7)⟩,⟨Z883,Z4043,Z883,Z883⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z4985 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 Z2512 57),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z446,Z3579,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z446⟩,⟨(R u7 Z1149 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),(R (R Z5496 u114 114) u120 120),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z546,Z3716,(R (R (R Z5849 u63 63) u117 117) u127 127),Z546⟩,⟨(R Z1365 u28 28),(R (R Z4820 u93 93) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,(R (R (R Z5300 u86 86) u114 114) u120 120),Z2248,Z2248⟩,⟨(R u121 Z3060 121),(R (R Z5566 u93 93) u114 114),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R (R Z5631 u63 63) u127 127),(R u1 Z43 1)⟩,⟨(R u71 Z749 71),Z3861,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z4936 u63 63) u86 86) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5351 u63 63) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3528,(R (R Z5707 u63 63) u127 127),(R u71 Z330 71)⟩,⟨(R Z940 u20 20),Z4307,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z5035 u63 63) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2525 57),(R (R Z5442 u63 63) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z462,Z3594,(R Z5796 u114 114),Z462⟩,⟨Z1202,(R (R Z4731 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u46 Z2147 46),(R (R (R (R Z5234 u63 63) u86 86) u93 93) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2939 57),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u92 Z582 92),Z3763,(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R u92 Z582 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z4837 u63 63) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2253,(R (R (R Z5312 u63 63) u86 86) u127 127),Z2253,Z2253⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5574 u93 93) u114 114) u120 120),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z3866,Z797,Z797⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4946 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R (R Z5381 u63 63) u106 106) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3564,(R (R (R Z5760 u63 63) u106 106) u127 127),(R u1 Z389 1)⟩,⟨Z1077,Z4363,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5193 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z5471 u106 106),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨Z500,Z3616,(R (R Z5822 u63 63) u127 127),Z500⟩,⟨(R u57 Z1245 57),(R (R Z4778 u86 86) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2160 u58 58),(R (R (R Z5257 u63 63) u86 86) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z3789,(R (R (R Z5872 u63 63) u120 120) u127 127),Z652⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2258,Z5320,Z2258,Z2258⟩,⟨Z3319,(R (R (R (R Z5585 u63 63) u93 93) u120 120) u127 127),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3446,(R (R Z5666 u106 106) u114 114),(R u84 Z187 84)⟩,⟨(R u1 Z823 1),(R Z3983 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z4969 u93 93) u106 106),Z1712,Z1712⟩,⟨(R Z2502 u110 110),(R Z5397 u114 114),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),Z3570,(R (R (R Z5775 u106 106) u114 114) u117 117),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5207 u63 63) u86 86) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5480 u63 63) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z540 u67 67),Z3641,(R (R Z5839 u114 114) u117 117),(R Z540 u67 67)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4804,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2238,(R (R (R Z5284 u63 63) u86 86) u127 127),Z2238,Z2238⟩,⟨(R u57 Z3034 57),(R (R Z5549 u93 93) u106 106),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z3829,(R (R Z7150 u52 52) u116 116),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z4882 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2274,(R (R Z5330 u93 93) u106 106),Z2274,Z2274⟩,⟨Z3327,(R (R Z5597 u63 63) u127 127),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z5618,(R u65 Z23 65)⟩,⟨(R u7 Z719 7),Z3858,(R (R Z7710 u52 52) u116 116),(R u7 Z719 7)⟩,⟨Z1556,(R (R (R Z4900 u63 63) u117 117) u127 127),Z1556,Z1556⟩,⟨(R u46 Z2302 46),Z5343,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R Z269 u38 38),Z3519,(R (R Z5692 u63 63) u127 127),(R Z269 u38 38)⟩,⟨Z884,(R (R Z4239 u86 86) u117 117),Z884,Z884⟩,⟨(R u99 Z1799 99),(R Z4988 u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u57 Z2515 57),(R (R Z5417 u63 63) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z450,Z3589,(R (R (R (R Z5787 u63 63) u106 106) u120 120) u127 127),Z450⟩,⟨(R u71 Z1163 71),(R Z4649 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2137 46),(R (R Z5230 u86 86) u93 93),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z5498 u63 63) u114 114) u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z553,Z3718,(R (R (R Z5851 u63 63) u120 120) u127 127),Z553⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2250,(R (R (R (R Z5302 u63 63) u86 86) u114 114) u127 127),Z2250,Z2250⟩,⟨Z3071,(R Z5570 u93 93),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z5632 u114 114),(R u1 Z44 1)⟩,⟨Z758,Z3862,Z758,Z758⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z4938 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5362 u63 63) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z3530,(R (R Z5755 u106 106) u114 114),(R u7 Z338 7)⟩,⟨Z1032,(R (R Z4309 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u102 Z1954 102),(R Z5036 u114 114),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5453 u63 63) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z478,Z3613,(R (R (R Z5806 u63 63) u114 114) u127 127),Z478⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z4771 u86 86),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u46 Z2149 46),(R (R Z5237 u86 86) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2941 57),(R (R Z5508 u63 63) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z594,Z3776,(R (R (R Z5862 u63 63) u114 114) u127 127),Z594⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z4848 u63 63) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2254,Z5314,Z2254,Z2254⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 (R u1 Z99 1) 7)⟩,⟨Z800,Z3868,Z800,Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4951 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z5387 u120 120),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩⟩,⟨⟨(R u1 Z396 1),Z3566,(R (R (R Z5767 u63 63) u106 106) u127 127),(R u1 Z396 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4365 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5198 u86 86) u106 106),Z2030,Z2030⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z503,Z3619,(R (R (R Z5827 u63 63) u114 114) u127 127),Z503⟩,⟨(R u57 Z1248 57),(R (R (R Z4783 u63 63) u86 86) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u35 35),(R (R Z5268 u86 86) u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3021 57),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z656 46),Z3803,(R (R Z7051 u52 52) u116 116),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z4872 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2259,(R Z5324 u120 120),Z2259,Z2259⟩,⟨Z3321,(R (R (R Z5586 u63 63) u93 93) u127 127),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3469,(R (R (R Z5671 u63 63) u106 106) u127 127),(R u7 (R u1 Z195 1) 7)⟩,⟨Z871,(R Z3995 u93 93),Z871,Z871⟩,⟨Z1720,(R Z4972 u93 93),Z1720,Z1720⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z5402 u63 63) u127 127),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3572,(R (R (R (R Z5778 u63 63) u106 106) u114 114) u127 127),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z4431 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R (R Z5212 u86 86) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2826,(R (R Z5487 u63 63) u127 127),Z2826,Z2826⟩⟩,⟨⟨(R Z543 u67 67),Z3665,(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z543 u67 67)⟩,⟨Z1341,Z4811,Z1341,Z1341⟩,⟨Z2242,(R (R (R Z5291 u63 63) u86 86) u127 127),Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z3830,(R (R Z7168 u52 52) u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z4891 u114 114) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2275,(R Z5333 u93 93),Z2275,Z2275⟩,⟨Z3333,(R Z5608 u106 106),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R Z5619 u114 114),(R u65 Z32 65)⟩,⟨(R u71 Z736 71),Z3859,(R (R Z7774 u52 52) u116 116),(R u71 Z736 71)⟩,⟨Z1558,(R (R (R Z4902 u63 63) u120 120) u127 127),Z1558,Z1558⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5346 u114 114),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3521,(R (R (R Z5697 u63 63) u114 114) u127 127),(R u7 Z317 7)⟩,⟨(R Z887 u20 20),(R Z4247 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R (R Z5015 u106 106) u114 114),Z1818,Z1818⟩,⟨(R u57 Z2518 57),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z456,Z3591,(R (R (R Z5788 u63 63) u106 106) u127 127),Z456⟩,⟨Z1191,(R Z4651 u114 114),Z1191,Z1191⟩,⟨(R u46 Z2141 46),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z3742,(R (R Z5852 u63 63) u127 127),(R Z570 u28 28)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4832 u114 114),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2251,(R (R (R (R Z5309 u63 63) u86 86) u117 117) u127 127),Z2251,Z2251⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R (R Z5637 u63 63) u127 127),(R u1 Z45 1)⟩,⟨Z775,Z3863,Z775,Z775⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z4942 u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5375 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z3531,(R (R Z5757 u106 106) u117 117),(R u7 Z341 7)⟩,⟨Z1044,(R (R Z4311 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5464 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z490 u106 106),Z3614,(R (R Z5810 u63 63) u127 127),(R Z490 u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z4774 u86 86) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z5238 u86 86),Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z5509 u93 93),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z3780,(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),Z599⟩,⟨(R u92 Z1432 92),(R (R Z4864 u106 106) u117 117),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2256,(R Z5317 u106 106),Z2256,Z2256⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3437,(R (R (R Z5651 u63 63) u120 120) u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z3875,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4963 u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2428,(R (R Z5389 u63 63) u127 127),Z2428,Z2428⟩⟩,⟨⟨(R u1 Z398 1),Z3568,(R (R Z5768 u106 106) u114 114),(R u1 Z398 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4383 u93 93) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,(R Z5199 u86 86),Z2036,Z2036⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5475 u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z515,Z3620,(R (R (R Z5836 u63 63) u120 120) u127 127),Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4798 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2219,(R (R (R Z5271 u86 86) u106 106) u114 114),Z2219,Z2219⟩,⟨(R u57 Z3022 57),(R (R Z5544 u93 93) u106 106),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u46 Z659 46),Z3823,(R (R Z7126 u52 52) u116 116),(R u46 Z659 46)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4873 u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2260,(R (R Z5326 u63 63) u127 127),Z2260,Z2260⟩,⟨Z3323,(R Z5588 u106 106),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3488,(R Z5674 u114 114),(R u7 (R u1 Z205 1) 7)⟩,⟨Z873,(R Z4011 u106 106),Z873,Z873⟩,⟨Z1726,(R (R Z4976 u93 93) u120 120),Z1726,Z1726⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z5407 u63 63) u114 114) u127 127),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3574,(R (R (R Z5782 u63 63) u106 106) u127 127),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z4555 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5213 u86 86),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2828,(R Z5488 u114 114),Z2828,Z2828⟩⟩,⟨⟨(R Z544 u67 67),Z3703,(R (R Z5846 u63 63) u127 127),(R Z544 u67 67)⟩,⟨(R Z1363 u28 28),(R (R Z4812 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R (R (R Z5297 u63 63) u86 86) u127 127),Z2245,Z2245⟩,⟨(R u121 Z3047 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),Z3833,(R (R Z7263 u52 52) u116 116),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z4893 u63 63) u114 114) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2285,(R (R Z5337 u93 93) u120 120),Z2285,Z2285⟩,⟨Z3335,(R Z5610 u106 106),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3373,(R (R Z5624 u63 63) u127 127),(R u1 Z42 1)⟩,⟨(R u71 Z742 71),Z3860,(R (R Z7792 u52 52) u116 116),(R u71 Z742 71)⟩,⟨Z1559,(R (R Z4934 u86 86) u120 120),Z1559,Z1559⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5349 u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3524,(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z320 71)⟩,⟨(R Z938 u20 20),(R (R (R Z4249 u63 63) u86 86) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1870 u116 116),(R Z5023 u114 114),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2524 57),Z5431,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z459,Z3593,(R (R Z5795 u63 63) u127 127),Z459⟩,⟨Z1197,(R Z4715 u117 117),Z1197,Z1197⟩,⟨(R u46 Z2143 46),(R (R (R Z5232 u86 86) u93 93) u120 120),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u92 Z575 92),Z3756,(R (R (R Z5857 u114 114) u117 117) u120 120),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z4833,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2252,(R (R (R (R Z5311 u63 63) u86 86) u120 120) u127 127),Z2252,Z2252⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R (R Z5640 u114 114) u120 120),(R u65 Z70 65)⟩,⟨Z780,Z3864,Z780,Z780⟩,⟨Z1606,Z4945,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5376 u106 106) u114 114),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z3563,(R (R Z5758 u106 106) u120 120),(R u7 Z343 7)⟩,⟨Z1046,(R Z4331 u106 106),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R Z5051 u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5467 u106 106) u114 114),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z497,Z3615,(R (R (R Z5815 u63 63) u120 120) u127 127),Z497⟩,⟨(R u57 Z1242 57),(R Z4775 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2154 46),(R (R (R Z5246 u63 63) u86 86) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5514 u93 93),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,Z3783,(R (R (R Z5871 u63 63) u117 117) u127 127),Z621⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z4865 u106 106) u120 120),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2257,Z5318,Z2257,Z2257⟩,⟨Z3317,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3441,(R (R Z5652 u63 63) u127 127),(R Z164 u20 20)⟩,⟨(R u1 Z817 1),Z3881,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),(R (R Z4965 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,(R (R Z5396 u63 63) u127 127),Z2454,Z2454⟩⟩,⟨⟨(R u1 Z402 1),Z3569,(R (R (R Z5773 u63 63) u106 106) u127 127),(R u1 Z402 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4415 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),(R (R Z5205 u86 86) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5479,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z529,Z3632,(R (R Z5837 u63 63) u127 127),Z529⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4803 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2222,(R (R (R (R Z5276 u63 63) u86 86) u106 106) u127 127),Z2222,Z2222⟩,⟨(R u57 Z3033 57),(R (R (R Z5545 u93 93) u106 106) u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u46 Z665 46),Z3824,(R (R Z7143 u52 52) u116 116),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z4875 u63 63) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2262,(R Z5327 u93 93),Z2262,Z2262⟩,⟨Z3325,Z5589,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3500,(R (R Z5679 u63 63) u127 127),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,(R Z4027 u114 114),Z882,Z882⟩,⟨(R Z1734 u38 38),Z4982,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2509 57),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z440,Z3575,(R (R Z5784 u106 106) u117 117),Z440⟩,⟨(R u7 Z1146 7),(R Z4583 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2105,(R Z5215 u86 86),Z2105,Z2105⟩,⟨Z2829,(R (R Z5493 u63 63) u127 127),Z2829,Z2829⟩⟩,⟨⟨(R Z545 u67 67),Z3713,(R Z5848 u117 117),(R Z545 u67 67)⟩,⟨(R Z1364 u28 28),(R (R Z4816 u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,(R (R (R Z5299 u86 86) u114 114) u117 117),Z2246,Z2246⟩,⟨(R u121 Z3048 121),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),Z3835,(R (R Z7270 u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1554,(R (R Z4897 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2286,(R (R (R Z5339 u63 63) u93 93) u127 127),Z2286,Z2286⟩,⟨Z3337,(R (R Z5611 u106 106) u114 114),Z3337,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10001 ok10001)
