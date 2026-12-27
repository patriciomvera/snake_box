import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39167 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 6125057705276382412822) (lf 90117)) (node (lf 11611185285) (lf 981894675969933336) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 126458199326806) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 5534653800828964536328) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 954848892238331932) (lf 747685504442744864) (lf 106507)) (node (lf 103915728511147) (lf 102266124582956) (lf 103915728511147) (lf 103915728511147)) (node (lf 1513254010252492816) (lf 8634040113371674230868) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905708437688) (lf 6789149491433807593480) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403094675) (lf 13691347020) (lf 7231952430489609371686) (lf 10403094675)) (node (lf 103915996881045) (lf 7896125296833490157620) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029609626) (lf 1130507969470382092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 81373256351756) (lf 3162391) (lf 3162391))) (node (node (lf 156132597514252) (lf 1053967664244621323) (lf 7453340390867895566392) (lf 156132597514252)) (node (lf 1597507) (lf 1053967664244621366) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 1130504672680280102) (lf 57731273482279) (lf 57731273482279)) (node (lf 3211583) (lf 82473304768534) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1138823) (lf 3309935) (lf 855766397941694486) (lf 1138823)) (node (lf 11745419427) (lf 1053959967663112216) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 136355146301546) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 747678911131074568) (lf 974931) (lf 974931))) (node (node (lf 86321394720901) (lf 1144008871808172043) (lf 87966299504672) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 7822338316140471222316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 8523735135) (lf 792708305905909768) (lf 8523735135) (lf 8523735135))) (node (node (lf 810733704834072708) (lf 15704580202) (lf 91264834388006) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 8634058110177997701172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364418591) (lf 134703731605578) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178785) (lf 7453205258689818394636) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 963856087935844376) (lf 8781560007372927746104) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 128655343566906) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 138000118448170) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408201) (lf 909815095591780384) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 82470352060438) (lf 4630618117)) (node (lf 96768164659336) (lf 102265050841116) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 8412679177889687191624) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 675614715594063880) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 1053941277911760948) (lf 7453277329477995986980) (lf 1187979)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 9150621013826612281444) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 855758702970912776) (lf 3187075) (lf 3187075))) (node (node (lf 117657878806662) (lf 1035937874786959432) (lf 7231979454286396899370) (lf 117657878806662)) (node (lf 105016045559987) (lf 1144016568389681206) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810593) (lf 1130494776270176282) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 792710504929165324) (lf 3162411) (lf 3162411))) (node (node (lf 10625473221738958618640) (lf 1144008871808172056) (lf 104460584615998) (lf 10625473221738958618640)) (node (lf 117111478853765) (lf 9371927876426256826426) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307900137643) (lf 1130525564609478712) (lf 130307900137643) (lf 130307900137643)) (node (lf 3260753) (lf 855785094202769464) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 109960223064088) (lf 828747000811290650) (lf 581639)) (node (lf 102816082649251) (lf 9150539909450900865052) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 8043744298613848326220) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 6125039683181291503624) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473609) (lf 12483387450) (lf 8191237164420267802660) (lf 3288473609)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 1745097) (lf 134699301781512) (lf 1745097) (lf 1745097)) (node (lf 3260681) (lf 8781559980984648679432) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1026937269984591883) (lf 7453340386469849055280) (lf 85231410240267290920763402)) (node (lf 12685058205) (lf 954875276826345526) (lf 12685058205) (lf 12685058205)) (node (lf 8634112179769926238370) (lf 1130525562998865952) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 8191237151226128269324) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 981886979388424216) (lf 6979977286) (lf 15235080355)) (node (lf 56630151012419) (lf 117661435084876) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676941) (lf 16845176902) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 9932767302) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 6789149499130388987926) (lf 155659)) (node (lf 15369281669) (lf 1117002666804314136) (lf 15369281669) (lf 15369281669)) (node (lf 13490487432) (lf 125358956118106) (lf 13490487432) (lf 13490487432)) (node (lf 131407411994831) (lf 6272523563778688778248) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155211) (lf 94567328563244) (lf 7453313356075991760928) (lf 1155211)) (node (lf 95119232770189) (lf 116559775957036) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 7453232278088559411208) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 14228217940) (lf 8191183122324250886182) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9371864822732938641460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 137998105182220) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 5682272791614206427148) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638235) (lf 1144039659006836836) (lf 8781505964177399201848) (lf 103914654638235)) (node (lf 13624713411) (lf 1117019159478976566) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 137999849930790) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 747682210471264282) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3391859) (lf 882787995034877974) (lf 1204363)) (node (lf 11879637157) (lf 1117019159478976536) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 7896125307828606435400) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 909808497716707336) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 12080734260) (lf 909815092638990368) (lf 95118293049477)) (node (lf 16040468655) (lf 8634031084182186917932) (lf 16040468655) (lf 16040468655)) (node (lf 22817710162) (lf 9371972927815693402198) (lf 22817710162) (lf 22817710162)) (node (lf 14093884494345342271550) (lf 7010591485112017682440) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7822230220957683957892) (lf 16644137080) (lf 909818391173873702) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 9150611980239078457396) (lf 66524279136309) (lf 66524279136309)) (node (lf 105785658223678075989245982) (lf 1130494776001740822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 738667309400621068) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615890572) (lf 1053928081825431576) (lf 1071957873766760504) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 7822320309438543102010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1130534359763107882) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195211) (lf 828752501322219556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 7453223280784909303834) (lf 11074084997)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 8634103157169387765832) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 675614717875765256) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1116991672963498036) (lf 828752496087728164) (lf 1433739)) (node (lf 1450157) (lf 9372062976718496792620) (lf 1450157) (lf 1450157)) (node (lf 14967038163) (lf 9372063007504822370404) (lf 14967038163) (lf 14967038163)) (node (lf 3285391) (lf 882780299124572168) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301641) (lf 1117002667811340360) (lf 882798990822244394) (lf 31337759301641)) (node (lf 105015911276699) (lf 14362001462) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 137999044624410) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 7231952416195958210572) (lf 3309867) (lf 3309867))) (node (node (lf 10805813393) (lf 1144013269854748696) (lf 107757508804676) (lf 10805813393)) (node (lf 125907840311429) (lf 9371999934020294885434) (lf 125907840311429) (lf 125907840311429)) (node (lf 129207851638955) (lf 1130514569895690302) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391829) (lf 999900282278887480) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 119855827861528) (lf 7453367395972985421850) (lf 1122313)) (node (lf 8633913991695816810634) (lf 9371972895929856196636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7453205256490795139080) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 981886982677020730) (lf 90165322760228) (lf 5436219409)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 136353804878024) (lf 137997836746760) (lf 136353804878024) (lf 136353804878024)) (node (lf 3195149) (lf 675621317361451020) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 882802289357127728) (lf 120407060603027)) (node (lf 34638576148511) (lf 1144026463994478646) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603338648727339076) (lf 1103483074781839396) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 76972793839628) (lf 3522869) (lf 3522869))) (node (node (lf 1351717) (lf 13690830872) (lf 122052770775120) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 128656551526476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324327) (lf 138002265931850) (lf 69826438324327) (lf 69826438324327)) (node (lf 3277151) (lf 111060607369290) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 7453277321781414592534) (lf 548883)) (node (lf 8412526040113556504708) (lf 1026932871938015256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 139652607492186) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372022478413690945710) (lf 630578719320277000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155085) (lf 11543863340) (lf 7453340377673756033056) (lf 1155085)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 8781397851398063046664) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 14630469643) (lf 855775193363628070) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 8634031088580233429044) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810637) (lf 137999447916576) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 7453160222693544607756) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 1144040758518464614) (lf 882806689014251576) (lf 88521223348365)) (node (lf 15235375299) (lf 1144050653250650166) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563297027211302) (lf 1130525563401519142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 909811797056897050) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3539315) (lf 909809593067552790) (lf 1597587)) (node (lf 11879637129) (lf 94568469331996) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478226456714) (lf 9150503904843137646664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007267) (lf 1071938084302340104) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 918833289358835764) (lf 7010510435711887654948) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8412679162496524402732) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 9372062999808240975958) (lf 14295916741) (lf 14295916741)) (node (lf 140203773386943) (lf 828737103596027912) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47830433718291) (lf 918844284206678088) (lf 792726997603581994) (lf 47830433718291)) (node (lf 1405189058262908952) (lf 9371999930721760002100) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14967038159) (lf 1130507970141470742) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 6789149493632830849036) (lf 3260709) (lf 3260709))) (node (node (lf 6375612447) (lf 900814488306286616) (lf 882809987549134910) (lf 6375612447)) (node (lf 125907571876035) (lf 8486403096093294919738) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196222757368004680) (lf 138000521101360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391821) (lf 909817294615035940) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 1105931) (lf 7231889373497756303386) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 128653330300956) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990904631520952460) (lf 9371981927318366765128) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 6272586614173472079880) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 442379) (lf 8781478931584518651940) (lf 1695919)) (node (lf 3691421747) (lf 963869282075590708) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 1130485978969063432) (lf 135804653068439) (lf 135804653068439)) (node (lf 3416479) (lf 909801896486158344) (lf 3416479) (lf 3416479))) (node (node (lf 10330428900450345598984) (lf 981896878281670732) (lf 909820588586516522) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 15704342582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 1130525562596212762) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 828739304229896204) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 116553870131224) (lf 909834883848290372) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 117661166649416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224435015574619766954) (lf 1130534361105285182) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539285) (lf 909831588266197054) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523928) (lf 909811792493494298) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 6272631650169745866760) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 909817291662245924) (lf 10805715081)) (node (lf 169328347856932) (lf 136351522422836) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224275482) (lf 1130534357481406472) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 747678911399510028) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 1026940571136852058) (lf 96764003139632) (lf 981870491076804746)) (node (lf 1432213954964668446) (lf 1117009263874179126) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 125909316706469) (lf 1130514568150859812) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 8781559983183671934988) (lf 3522871) (lf 3522871))) (node (node (lf 10773132750418740527108) (lf 15301640216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 119860995244116) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740300070990) (lf 1130534361910591562) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3375461) (lf 6125012669280108625942) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 8781478923887937257494) (lf 1138821)) (node (lf 1324114368157466630) (lf 1026937269984591896) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 139653278580836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973843120) (lf 8781280757807751200776) (lf 15973843120) (lf 15973843120))) (node (node (lf 42334217805837) (lf 1035922481624170540) (lf 7453367399271520305184) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 7822320301741961707564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 9150639019429028773972) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 765686708141637640) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626117) (lf 15301959780) (lf 882796791127900198) (lf 99516339626117)) (node (lf 30239992635415) (lf 8634040095779488186420) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 134702523646008) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 6272586616372495335436) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682637) (lf 10469212184) (lf 101162049650744) (lf 121506840682637)) (node (lf 46734412128323) (lf 117660227125306) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846502) (lf 1130511270018580522) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227975) (lf 765699907515662368) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3424633) (lf 909809593470238742) (lf 872488965)) (node (lf 12416491657) (lf 10469425180) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 8412670170690432434248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 6272568599774962565128) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 981883684142137396) (lf 7453250307880231714852) (lf 253969)) (node (lf 167129056116752) (lf 8486484153190006341676) (lf 167129056116752) (lf 167129056116752)) (node (lf 121510330671253) (lf 9371981937213971415130) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555359906676926) (lf 855758700689211400) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84022336846697872777953286) (lf 981894679258415176) (lf 7453313361573549899818) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 963872580610506806) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612367) (lf 137998776270870) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1026915279751708696) (lf 104460584534078) (lf 4228112407)) (node (lf 117111747322053) (lf 9150503897146556252218) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098570) (lf 1103492971728814136) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539277) (lf 909818394126663718) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1105927) (lf 9060139032) (lf 7453277323980437848090) (lf 1105927)) (node (lf 102816082665643) (lf 8486403079600620503068) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097415308) (lf 8486457149184428113996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 7453178234893030866952) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 136348770959414) (lf 855774096133701668) (lf 2214731789)) (node (lf 3691405331) (lf 1144013269854765108) (lf 3691405331) (lf 3691405331)) (node (lf 16711868629) (lf 1130496974085505032) (lf 16711868629) (lf 16711868629)) (node (lf 3383707) (lf 1071931485487415304) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 1035940073541779532) (lf 828759093157494832) (lf 50029725442067)) (node (lf 12685107381) (lf 954873077803057206) (lf 12685107381) (lf 12685107381)) (node (lf 15504007363) (lf 1130507970812559392) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 855760901994168332) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 126450682740760) (lf 111056043720774) (lf 12013838499)) (node (lf 56629748359235) (lf 128656283091016) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 1130534361507938372) (lf 15906726061) (lf 15906726061)) (node (lf 3490135) (lf 107762072289348) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13490004101) (lf 10470088732) (lf 84669375315994) (lf 13490004101)) (node (lf 1351106279510458404) (lf 11543167020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1513254010252525640) (lf 9150639015030982262860) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2039929) (lf 738665111048454152) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 13422911560) (lf 7453250308979743342630) (lf 1204243)) (node (lf 103915996995733) (lf 8486403092794760036404) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245066955) (lf 1130488178260787212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 855765302456598540) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 8781560002974881234992) (lf 1286173)) (node (lf 17047216314) (lf 1117010363385823286) (lf 17047216314) (lf 17047216314)) (node (lf 1099004218327990436) (lf 134701181108260) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 747680011448008726) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 17046683672) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 136353669906516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 1130534363252768862) (lf 16040943823) (lf 16040943823)) (node (lf 3506533) (lf 6125039690877872898070) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 6789140491931134230550) (lf 155653)) (node (lf 15369347237) (lf 1026930672914726936) (lf 15369347237) (lf 15369347237)) (node (lf 12101532530700077023300) (lf 128657222615126) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718415) (lf 5682227753418909384712) (lf 17114718415) (lf 17114718415))) (node (node (lf 221195) (lf 1035913685531148316) (lf 7453250305681208459296) (lf 221195)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010118275088) (lf 9150548947436481200212) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2089211) (lf 7010510420318724866056) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 14227767303) (lf 828753595599355942) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 8043699249423435006004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 137998105100300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 999880490532716556) (lf 3227927) (lf 3227927))) (node (node (lf 156132798865420) (lf 1053967666459263076) (lf 855785089639366712) (lf 156132798865420)) (node (lf 4765294659) (lf 1117018059967332406) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 909809598033641494) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3342703) (lf 8191210135125922136086) (lf 1204359)) (node (lf 15503515811) (lf 1117010363385823256) (lf 15503515811) (lf 15503515811)) (node (lf 129206509478091) (lf 139653681234026) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 828743704423890952) (lf 974899) (lf 974899))) (node (node (lf 112709673787525) (lf 1144008872681259052) (lf 87967910117408) (lf 112709673787525)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 9371927891819419615318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735103) (lf 7453277314084833198088) (lf 8523735103) (lf 8523735103))) (node (node (lf 954848892909928580) (lf 15704612970) (lf 91266445000742) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 9150566944242804670516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12913148743045081579550) (lf 138002266488906) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 6789140486433576091660) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 981870486713761816) (lf 101162049732664) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1130525563669954602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457353) (lf 87970862989344) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 6125039693076896153626) (lf 4630814725)) (node (lf 101166211170440) (lf 109961632350236) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 8412697192288196706376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 7453160220494521352200) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 1053941275965161483) (lf 792723701350400036) (lf 1187975)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 9371981942711529554020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 8781505937789120135176) (lf 3195139) (lf 3195139))) (node (node (lf 14362534022) (lf 1053952273028038728) (lf 7453340383171314171946) (lf 14362534022)) (node (lf 105016045559979) (lf 13422362678) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899970208) (lf 1130496975293464602) (lf 14899970208) (lf 14899970208)) (node (lf 3195179) (lf 7453277316283856453644) (lf 3195179) (lf 3195179))) (node (node (lf 10625473221738958618640) (lf 12080021528) (lf 999903577860980798) (lf 10625473221738958618640)) (node (lf 125907571875973) (lf 9150611983537613340730) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962059) (lf 134702523285560) (lf 131407411962059) (lf 131407411962059)) (node (lf 3293521) (lf 101165002440760) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122439) (lf 112159514787864) (lf 7231979445490303877146) (lf 1122439)) (node (lf 129205167022243) (lf 9150548916650155622428) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 8486466156383682871372) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7010483398720960593928) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 900822189384204346) (lf 882795693897973796) (lf 5435957257)) (node (lf 12550824099) (lf 112162266251316) (lf 12550824099) (lf 12550824099)) (node (lf 2040021) (lf 137997836664840) (lf 2040021) (lf 2040021)) (node (lf 3293449) (lf 999873890375827464) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1035944471856726100) (lf 855780693203468336) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 963882476215304246) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 882782499758440460) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 1116994970222805016) (lf 122052770775110) (lf 12013887651)) (node (lf 56630687948871) (lf 119860458373196) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 134706147213382) (lf 15906676909) (lf 15906676909)) (node (lf 3490139) (lf 9932963910) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 747680006213517334) (lf 286731)) (node (lf 125906229502117) (lf 954875276826345496) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 6493884492663606050824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269899) (lf 837764092583575563) (lf 828750297735561248) (lf 1269899)) (node (lf 130303739125925) (lf 117659287601196) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 9371927890719907987540) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 747672310303211528) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 14362402902) (lf 828753597881057318) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 7896161325630509187124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 1130525561656688652) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 6124994649384040972300) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682651) (lf 1053968765702455398) (lf 882806686732550200) (lf 121506840682651)) (node (lf 14161584323) (lf 1144040757645852726) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1103492970520854566) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 765696608980779034) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3424627) (lf 7453367393773962166294) (lf 1335435)) (node (lf 12416508069) (lf 1117021358502264856) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 8043699260418551283784) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 81372987916296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 900818890580885556) (lf 8781559994178788212768) (lf 112711552966797)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 8634112172065223917654) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388959) (lf 7231952413996934955016) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 954862087519248516) (lf 17046757502) (lf 8781559997477323096102) (lf 954862087519248516)) (node (lf 66524279136281) (lf 8634112153373526245428) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967070935) (lf 1130496975025029142) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 7453223273088327909388) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 1116978477548142616) (lf 882809985267433534) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 7896107285733515526202) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 138000521019440) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244363) (lf 855774099086491684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 6789149501329412243482) (lf 13221568645)) (node (lf 58827831877675) (lf 119857237147676) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 9150611991234194735176) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 8781325793804024987656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 1144013270459334708) (lf 7453313358275015016484) (lf 1695883)) (node (lf 11879686289) (lf 12080037940) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 9150639029324633423974) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 8191237149027105013768) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188937) (lf 1117002668079775816) (lf 909820588183830570) (lf 31338296188937)) (node (lf 105015911211163) (lf 14630469686) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 1103492969715548186) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 828739301948194828) (lf 3375405) (lf 3375405))) (node (node (lf 10805805200) (lf 442392) (lf 999906875724578884) (lf 10805805200)) (node (lf 125908377182341) (lf 9372062984415078187066) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498250) (lf 138001460625470) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424597) (lf 101165002719288) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 126452897726488) (lf 882790194729222170) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 9150620974244193681436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 9371927886321861476428) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 720650712538939400) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 90166933372964) (lf 9731940489)) (node (lf 1387139475112869924) (lf 125356405981236) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1794139) (lf 1130525561388253192) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 693635715870965772) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 1035945571099918422) (lf 882802290967740464) (lf 120409073885339)) (node (lf 69823216705591) (lf 981901273039798326) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339044) (lf 1103489671851704356) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 909804095912099852) (lf 3359031) (lf 3359031))) (node (node (lf 55528357404707) (lf 14227767320) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 136353133035596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 1130525565817438282) (lf 61030076833871) (lf 61030076833871)) (node (lf 3318163) (lf 1071967771921596490) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 7010591492808599076886) (lf 548899)) (node (lf 1368103) (lf 1035940071326973976) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 126459138850916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960177) (lf 7453115184498247565320) (lf 16040960177) (lf 16040960177))) (node (node (lf 42333143965709) (lf 918828887084204043) (lf 855771895499833376) (lf 42333143965709)) (node (lf 103915460010125) (lf 128654404042796) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 9371972926716181774420) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 6494019600652427411464) (lf 2007261) (lf 2007261))) (node (node (lf 99516339626131) (lf 14630871130) (lf 7453340380972290916390) (lf 99516339626131)) (node (lf 34638441930791) (lf 9150539922645040398388) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810589) (lf 134701181468708) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 675616915288408076) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638229) (lf 1117021359509012586) (lf 8781532985775163473976) (lf 103914654638229)) (node (lf 1017928978064244931) (lf 109963645616186) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 1103512761730449446) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342661) (lf 84672328106010) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3252619) (lf 82468741365782) (lf 1597603)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 8634058123378647646346) (lf 9371864833728054919240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007251) (lf 5903633718300100444168) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 954862082686615563) (lf 7453232293481722200100) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8634040091381441675308) (lf 16040452263) (lf 16040452263)) (node (lf 14295916693) (lf 8634103167064992415834) (lf 14295916693) (lf 14295916693)) (node (lf 1148555360443678942) (lf 828737105206640648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 30238650343447) (lf 918844284475113544) (lf 7453277332776530870314) (lf 30238650343447)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 17114587351) (lf 137998776188950) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 954857684640038936) (lf 8781532989073698357310) (lf 2080595991)) (node (lf 117111747289283) (lf 8633977048683239768122) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598295112) (lf 1130525564072607792) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440973) (lf 999889287162609700) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074183301) (lf 85770966892568) (lf 765696603746287642) (lf 11074183301)) (node (lf 10994736881380184383498) (lf 136349911810076) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1062962225558880396) (lf 9150639012831959007304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 6493947543058389352456) (lf 2007221) (lf 2007221))) (node (node (lf 927837190414745734) (lf 1138742) (lf 7231979450987862016036) (lf 927837190414745734)) (node (lf 3959857203) (lf 981883680853508148) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 1130488177992351752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 74772159971336) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 8191264189316566958122) (lf 1269787)) (node (lf 9224227824150619963546) (lf 16643981366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369789635) (lf 1130534358689366042) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8781478918390379118604) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 117653515976728) (lf 999906875724660804) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 119860189937736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941739) (lf 138001863196740) (lf 1941739) (lf 1941739)) (node (lf 3359063) (lf 104463537602622) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959384) (lf 8191264180520473935898) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 9371972922318135263308) (lf 16040714443) (lf 16040714443)) (node (lf 17114783959) (lf 6493992579054663139336) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456905) (lf 13422362631) (lf 8781559996377811468324) (lf 11879456905)) (node (lf 169328549208100) (lf 139650057355316) (lf 169328549208100) (lf 169328549208100)) (node (lf 1558297154224209946) (lf 134700107661324) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 765693309909024780) (lf 3162383) (lf 3162383))) (node (node (lf 981886983818403978) (lf 1035947770123173978) (lf 909823887121399856) (lf 981886983818403978)) (node (lf 11732696719070832541726) (lf 1144030862041055286) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 130307497435301) (lf 137999715794980) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 76972793921548) (lf 3277113) (lf 3277113))) (node (node (lf 10773348923200854310916) (lf 15435874328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 125358553464916) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538450182222) (lf 138003608223824) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3391845) (lf 7010456384819777716246) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 7231979443291280621590) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1053958868151468056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385855918090) (lf 128658296356966) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1949872) (lf 675621317093015560) (lf 1949872) (lf 1949872))) (node (node (lf 80999653353768227677749252) (lf 1053936877918584843) (lf 882793493264105504) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8412616112101741101100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 9371999948313946046548) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 7453250292487068925960) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 15436144742) (lf 7453367402570055188518) (lf 117108525670533)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 138001058529336) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 693631313126834188) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 900805692213133336) (lf 1071957873766481976) (lf 103914386137229)) (node (lf 55530505150531) (lf 119859250413626) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857387704486) (lf 138000118366250) (lf 130857387704486) (lf 130857387704486)) (node (lf 3260743) (lf 828750302298964000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8191264178321450680342) (lf 2483101701)) (node (lf 12416589961) (lf 900805692213346332) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 8486457146985404858440) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 6493929528659879837704) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 1026919677798285323) (lf 765702103586127908) (lf 647179)) (node (lf 167129056116752) (lf 8634058105779951190060) (lf 167129056116752) (lf 167129056116752)) (node (lf 9003002017000365523092) (lf 9150639022727563657306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 7453340364479616499720) (lf 1040505) (lf 1040505))) (node (node (lf 84023517438318590189256710) (lf 1026930675263766600) (lf 828755795293700138) (lf 84023517438318590189256710)) (node (lf 1414164371814629418) (lf 981886979388424246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144036915530088654) (lf 1130525562327777302) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260711) (lf 765688907835981836) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1035922479140667416) (lf 909831583702794302) (lf 6375596055)) (node (lf 125907840344261) (lf 9150539925943575281722) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545429098538) (lf 1130514569493037112) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3178833) (lf 909820593149919274) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1105944) (lf 7010591495007622332442) (lf 73735)) (node (lf 129204361732267) (lf 9150485866255372320796) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 8634031101774372962380) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 693629114774667272) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 139647037456438) (lf 8781505953182282924068) (lf 3288473613)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (node (lf 1761481) (lf 1103483072902791176) (lf 1761481) (lf 1761481)) (node (lf 3178761) (lf 909801896888844296) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 1035940073810214988) (lf 7453313364872084783152) (lf 50031738724379)) (node (lf 12685107373) (lf 981894675969933366) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 1103492970118201376) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 882782497476739084) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 136347495350296) (lf 111057654333510) (lf 15235063971)) (node (lf 56630151028807) (lf 136352864600136) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941733) (lf 138002265882694) (lf 1941733) (lf 1941733)) (node (lf 3359067) (lf 999906879348654148) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 10469212171) (lf 7453223284083444187168) (lf 13490069641)) (node (lf 1351104630041640972) (lf 900814488306368556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 9371999943915899535436) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121032761) (lf 8191093033839028895752) (lf 8121032761) (lf 8121032761))) (node (node (lf 1812127763) (lf 13690830855) (lf 6789194543922755797030) (lf 1812127763)) (node (lf 99517816152213) (lf 8633977045384704884788) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1130493675819008012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 882786900220870668) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1144034161180262490) (lf 96764003221552) (lf 18143888236557)) (node (lf 139650796044462) (lf 1144031961552699446) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 1130534359360454692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 828744804740825110) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 918844280247222296) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 139652204838996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 134706147213416) (lf 16040943791) (lf 16040943791)) (node (lf 3539301) (lf 7010483406417541988374) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3506535) (lf 7010501420816051503126) (lf 286725)) (node (lf 12148056197) (lf 1035937872303685656) (lf 12148056197) (lf 12148056197)) (node (lf 12101532526851584983048) (lf 136353804124246) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114718383) (lf 6051162634893771505672) (lf 17114718383) (lf 17114718383))) (node (node (lf 352267) (lf 1116978478823964700) (lf 7453277327278972731424) (lf 352267)) (node (lf 130304007577771) (lf 109962706092076) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 9371909876321398472788) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 7231871349203642138632) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 14228185172) (lf 7453313359374526644262) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8633995059783214399540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 1103492968776024076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 81373256548364) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 1117018061242564708) (lf 8191210153817619808312) (lf 88521223397525)) (node (lf 5033730115) (lf 1144039658134208566) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130511269750145062) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 82473304850454) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3482023) (lf 855766399552307222) (lf 1335431)) (node (lf 15503581351) (lf 1117012562409111576) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 139654620758136) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 855765302188163080) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 12080701492) (lf 909815091028377632) (lf 112710479126669)) (node (lf 11879702695) (lf 9371864818334892130348) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 8634103164865969160278) (lf 1744981) (lf 1744981)) (node (lf 8523604031) (lf 792708306576998408) (lf 8523604031) (lf 8523604031))) (node (node (lf 954862087519248530) (lf 16644104312) (lf 909818389563260966) (lf 954862087519248530)) (node (lf 1515577) (lf 9371927873127721943092) (lf 1515577) (lf 1515577)) (node (lf 12913288357382577569822) (lf 16845537360) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7010501415318493364236) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 1026906483658555416) (lf 999900279326097464) (lf 8117414157133615939724)) (node (lf 46734412128261) (lf 139650460008506) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273498697) (lf 134701583761450) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490121) (lf 87970863185952) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7453205266386399789082) (lf 9463472261)) (node (lf 101166882275464) (lf 112160655638556) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 9150566955237920948296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 675614716265152520) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 1053941278180196404) (lf 7010591500505180471332) (lf 1433745)) (node (lf 1450159) (lf 8634112148975479734316) (lf 1450159) (lf 1450159)) (node (lf 12618104419007622332438) (lf 9150639028225121796196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 882780298453483528) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 1053952271081603083) (lf 855777394668585002) (lf 18143619768329)) (node (lf 105016045559963) (lf 13690830902) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 1130504671874973722) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 792710507210866700) (lf 3244331) (lf 3244331))) (node (node (lf 1297054836638056464) (lf 981883680853491736) (lf 1071961172301643838) (lf 1297054836638056464)) (node (lf 125908377247941) (lf 8634112156672061128762) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962027) (lf 1130511271360757822) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342673) (lf 909828289731313720) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 7453340374375221149722) (lf 1237127)) (node (lf 6862972516324592599178) (lf 9371909845535072895004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 9371909871923351961676) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7231844327605877866504) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 8781532974780047196196) (lf 3288604689)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (node (lf 16711852233) (lf 1103492968507588616) (lf 16711852233) (lf 16711852233)) (node (lf 3326217) (lf 74773770665992) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1053958870097805396) (lf 882802288686039088) (lf 85232590957989897410068490)) (node (lf 851282596235411612) (lf 981896874993221686) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 57731139264581) (lf 1130494776941264932) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 909804095509413900) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 1144016568389681176) (lf 1071978764487606342) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 125358016593996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 138004682096710) (lf 15906480301) (lf 15906480301)) (node (lf 3211615) (lf 111060607172682) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 7453232285785140805654) (lf 548875)) (node (lf 125905692565637) (lf 963882476215304216) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 128657491050586) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773485263) (lf 7010393326728413020168) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1400971) (lf 11543830572) (lf 828750299346173984) (lf 1400971)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 8486529211176512684116) (lf 5839151171) (lf 5839151171)) (node (lf 2056413) (lf 8191102041038283653128) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 14362435670) (lf 8781478932684030279718) (lf 12013756563)) (node (lf 34638441930803) (lf 8043735278220454035508) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832853149) (lf 134699570495500) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 6789077436038792790028) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 1053968765970890854) (lf 7453367412465659838520) (lf 86322065875085)) (node (lf 15235326147) (lf 1117021358502264886) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130514568285077542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 855768601528352794) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3473779) (lf 882787995705966614) (lf 1597579)) (node (lf 11208532105) (lf 1144042956669141016) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 8486421118188385828936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 999880490264281096) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 900818886352863243) (lf 87967910199328) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 9371900847131911159852) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647172) (lf 9371981935014948159574) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388927) (lf 828737102924939272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237015) (lf 17046683659) (lf 91266445082662) (lf 1237015)) (node (lf 66524279119897) (lf 9150620987438333214772) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967070927) (lf 1103483073842315286) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8191093036038052151308) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1144000075715018776) (lf 882809985938522174) (lf 2214846487)) (node (lf 112713432342723) (lf 8043681238323460374586) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621361843598311524) (lf 1103492971191943216) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342667) (lf 882795696850763812) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 7453232287984164061210) (lf 10000375941)) (node (lf 58827831861283) (lf 125354795368476) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886822541) (lf 9371972920119112007752) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 6051225685288554807304) (lf 2040053) (lf 2040053))) (node (node (lf 1433735) (lf 442375) (lf 828752496758816804) (lf 1433735)) (node (lf 1450129) (lf 918833285130797108) (lf 1450129) (lf 1450129)) (node (lf 16577716439) (lf 9372063010803357253738) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 882780300735184904) (lf 3318163) (lf 3318163))) (node (node (lf 1261038684137005078) (lf 1144024265575612488) (lf 93463857643562) (lf 1261038684137005078)) (node (lf 102816351084699) (lf 15301640246) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7453313345080875483148) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 109955995058200) (lf 107759119417412) (lf 1335331)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444023324234498218) (lf 1130525565012131902) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3473749) (lf 882809990501924926) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 126453166161944) (lf 882790196339834906) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 9371981903129110954012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 8486529206778466173004) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 720650714149552136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1035930178205564986) (lf 909817290051633188) (lf 10805715085)) (node (lf 169328549208114) (lf 126455917625396) (lf 169328549208114) (lf 169328549208114)) (node (lf 52232909840411) (lf 134699302060040) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 720657313635237900) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 1035945571368353878) (lf 909823886718713904) (lf 120409073868947)) (node (lf 1432179320012849182) (lf 1026937269984591926) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1603336999258325028) (lf 134701180829732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408183) (lf 8191264172823892541452) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 14362001432) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 1648378493627318350) (lf 134703731245130) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3342687) (lf 9932963920) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 7453313350578433622038) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 1117004865827602456) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 128658162139236) (lf 58829979607107) (lf 58829979607107)) (node (lf 1949932) (lf 630578719991365640) (lf 1949932) (lf 1949932))) (node (node (lf 42334217707533) (lf 954857684640038923) (lf 855771897110446112) (lf 42334217707533)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 7010528434717234380808) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 15301927012) (lf 8191210143922015158310) (lf 117108525670547)) (node (lf 34638441930775) (lf 9371900851529957670964) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804045) (lf 137999850569766) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 675616916899020812) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 1117021359777448042) (lf 909828284765225016) (lf 121506840682645)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 1071941383642529818) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 999881586957139990) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 7822230220953321111580) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478159274122) (lf 7896161336625625464904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 6051207670890045292552) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 963869285364187188) (lf 6789167521225479897124) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 9150612001129799385178) (lf 14832803989) (lf 14832803989)) (node (lf 1148555360443678910) (lf 8781478916191355863048) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 47830836387863) (lf 963880280480464968) (lf 792726999885283370) (lf 47830836387863)) (node (lf 16644513972) (lf 12482723894) (lf 16644513972) (lf 16644513972)) (node (lf 17114587343) (lf 1103492969447112726) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 6789167508031340363788) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 963864884028997656) (lf 909831583300108350) (lf 4228112411)) (node (lf 125907840311491) (lf 9150485882748046737466) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 1130507972423172152) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 828753600833847334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 85771235328024) (lf 7453250302382673575962) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 139648446742556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970472097464460) (lf 9371999941716876279880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 112159514787894) (lf 855774093852000292) (lf 1187857)) (node (lf 3959873587) (lf 1053941275965177908) (lf 3959873587) (lf 3959873587)) (node (lf 1761493) (lf 1130491476527284232) (lf 1761493) (lf 1761493)) (node (lf 3514795) (lf 999873890375745544) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 1026932871938015243) (lf 909820590197129258) (lf 32437673631771)) (node (lf 9224218816401005428890) (lf 17046683702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789603) (lf 1130496975696117792) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7231979437793722482700) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 119852807667736) (lf 107759119499332) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 125357748158536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726117) (lf 138001863278660) (lf 15906726117) (lf 15906726117)) (node (lf 3408215) (lf 107762072207428) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143287027277830) (lf 139647037456408) (lf 909811794104107034) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 8633886968994110799916) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 738665110377365512) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879587985) (lf 13422878792) (lf 90166933454884) (lf 11879587985)) (node (lf 101716973740181) (lf 7527172400960118521908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 137998642544652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 792714907673296908) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 1035947770391609434) (lf 8191264192615101841456) (lf 8043618171440365453450)) (node (lf 140200551866543) (lf 981902372551442486) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099008066820260036) (lf 1103503965503078436) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359035) (lf 693636815919464470) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927598900822020) (lf 15704342552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 126458065109076) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943847) (lf 16845176912) (lf 16040943847) (lf 16040943847)) (node (lf 3424613) (lf 7453178242589612261398) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 855766397270605846) (lf 1335429)) (node (lf 1324114369164140550) (lf 1117009263874179096) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291233317385788735498) (lf 136354877866086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1933488) (lf 693635715602530312) (lf 1933488) (lf 1933488))) (node (node (lf 81000833945388945089052676) (lf 1053936880133685292) (lf 882793494874718240) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 8486403088396713525292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 9372062998708729348180) (lf 14430134419) (lf 14430134419)) (node (lf 1126034063100707004) (lf 8191120055436793167880) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117110136348821) (lf 15435874315) (lf 882796791798988838) (lf 117110136348821)) (node (lf 65424633159703) (lf 9371909858729212428340) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909938767) (lf 138001461182526) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490077) (lf 7453178237092054122508) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 918820090991050776) (lf 909828285167910968) (lf 121506572181645)) (node (lf 46734412161093) (lf 125356808634426) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255434215590) (lf 1103492970789290026) (lf 135255434215590) (lf 135255434215590)) (node (lf 3293511) (lf 855771900063236128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 909809595080851478) (lf 4630585349)) (node (lf 828759099600830600) (lf 1116978477548355612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 8634031099575349706824) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 7010438362724686807048) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1026919680415924276) (lf 6789194542823244169252) (lf 647199)) (node (lf 167129056116752) (lf 9150566939844758159404) (lf 167129056116752) (lf 167129056116752)) (node (lf 1761367) (lf 9372063002007264231514) (lf 1761367) (lf 1761367)) (node (lf 25770836088) (lf 855758701360300040) (lf 25770836088) (lf 25770836088))) (node (node (lf 84023517546408279781031942) (lf 1026930672914726923) (lf 828755796904312874) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 1035930175722176566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827037) (lf 1130534358420930582) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 765688909446594572) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1053936877918584856) (lf 8191264200311683235902) (lf 6375858207)) (node (lf 112713432342661) (lf 8486484160886587736122) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545428901930) (lf 134702523088952) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3211601) (lf 828759098391986224) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 196619) (lf 7453313352777456877594) (lf 188423)) (node (lf 102815948431523) (lf 9150503880653881835548) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 8191047997842755108872) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 12483354682) (lf 882795691616272420) (lf 5435957261)) (node (lf 12550840499) (lf 8043618184630142189620) (lf 12550840499) (lf 12550840499)) (node (lf 2040023) (lf 1130504670667014152) (lf 2040023) (lf 2040023)) (node (lf 3211529) (lf 8191264170624869285896) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1053954470104891403) (lf 828759093828583472) (lf 50031738740763)) (node (lf 12685107357) (lf 1035937872303685686) (lf 12685107357) (lf 12685107357)) (node (lf 15772442819) (lf 1130514567882424352) (lf 15772442819) (lf 15772442819)) (node (lf 3326257) (lf 7453367388276404027404) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 139646432886808) (lf 1071967769371164742) (lf 11476983971)) (node (lf 56630687899719) (lf 139651399532616) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941709) (lf 16844980294) (lf 1941709) (lf 1941709)) (node (lf 3391835) (lf 107762072485956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 10470121500) (lf 6789149504627947126816) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 1116987273641377836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 9372062994310682837068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264484920) (lf 8781388844198808289288) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10109185075051814371347) (lf 13691314252) (lf 7453277330577507614758) (lf 10109185075051814371347)) (node (lf 103916265447573) (lf 9150485879449511854132) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 81373256269836) (lf 3326223) (lf 3326223))) (node (node (lf 156132798865434) (lf 1144034161448697946) (lf 7231979461982978293816) (lf 156132798865434)) (node (lf 17047216302) (lf 1035947767908483126) (lf 17047216302) (lf 17047216302)) (node (lf 1099008066820014244) (lf 1130496976098770982) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506491) (lf 855766402505097238) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 954873077803057176) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 119861129461846) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 138004682096744) (lf 17114718439) (lf 17114718439)) (node (lf 3359079) (lf 7453205264187376533526) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 7453223278585886048278) (lf 548869)) (node (lf 15369412773) (lf 1053952271081603096) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 139652339056726) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485287) (lf 6124949611188743929864) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 614411) (lf 810742494416699403) (lf 7010591498306157215776) (lf 614411)) (node (lf 103915460059301) (lf 112161729380396) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 747672309632122888) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 14227767307) (lf 828753596270444582) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9150503893848021368884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 1130514566540247052) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 1071938084570775564) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 1144039658134208523) (lf 855785091249979448) (lf 88521223397517)) (node (lf 5033746499) (lf 1053968763756265526) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 134701315047462) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 82473305047062) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3359091) (lf 8781505945485701529622) (lf 1597575)) (node (lf 1035923583015338118) (lf 1117018059967332376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 7822338331533634011208) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 81372987834376) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 12080021515) (lf 8191264183819008819232) (lf 112711552868493)) (node (lf 12819243183) (lf 7896161321232462676012) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 9150611998930776129622) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 8781442887394336833544) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 16643981323) (lf 8191264187117543702566) (lf 954862087049461892)) (node (lf 31339772813337) (lf 8634103146174271488052) (lf 31339772813337) (lf 31339772813337)) (node (lf 12913288357382309134366) (lf 1130488178931875862) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 7231862344203410636812) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1035913683047514136) (lf 8781650079365475319864) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 7527172404258653405242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 138000118644778) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162443) (lf 1071944682177413152) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 6272631660065350516762) (lf 10000343173)) (node (lf 101166882259080) (lf 116558702215196) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 1116991672695062580) (lf 7231952429390097743908) (lf 1695889)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248573974) (lf 9371999957110039068772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 31338296188951) (lf 1053952273296474184) (lf 7453367404769078444074) (lf 31338296188951)) (node (lf 105015911276715) (lf 14227767350) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7010591487311040937996) (lf 3260715) (lf 3260715))) (node (node (lf 1297054836638023696) (lf 1116991671687872536) (lf 909834881834991684) (lf 1297054836638023696)) (node (lf 117111747289221) (lf 9150639005135377612858) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411765419) (lf 138001460543550) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375445) (lf 101165002522680) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 8191210137324945391642) (lf 1368199)) (node (lf 8633859947400709554314) (lf 9150611967044938924060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 720650711867850760) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 954865384912748602) (lf 909817289648947236) (lf 5436088337)) (node (lf 837768498751226002) (lf 117659824472116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2040009) (lf 1130514566271811592) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 999873891047030792) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1053958868151468043) (lf 7453367408067613327408) (lf 102814874558611)) (node (lf 1564735) (lf 1117004865827602486) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1130496975964553252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 76971183226892) (lf 3506485) (lf 3506485))) (node (node (lf 8338730055520019054755) (lf 13422362648) (lf 111057654382666) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 126457528238156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 134703731048522) (lf 1957999) (lf 1957999)) (node (lf 3244383) (lf 999910177883537482) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 7453250300183650320406) (lf 286739)) (node (lf 125906229436549) (lf 981896874993221656) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 136354072559706) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773452495) (lf 7231754255613330292744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1663115) (lf 11543085067) (lf 7231979448788838760480) (lf 1663115)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151123) (lf 8634103163766457532500) (lf 5839151123) (lf 5839151123)) (node (lf 2056381) (lf 747672311913824264) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 14630838362) (lf 7231979452087373643814) (lf 14161240211)) (node (lf 31339772796967) (lf 8412670159695316156468) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810645) (lf 1130534357749841932) (lf 1810645) (lf 1810645)) (node (lf 3162395) (lf 7231799293808627335180) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 882806687403638840) (lf 103914386186389)) (node (lf 14161633475) (lf 1144042956669141046) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 137999850012710) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 84672328024090) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3506547) (lf 882787997316579350) (lf 1335443)) (node (lf 12416589991) (lf 1144050653250650136) (lf 12416589991) (lf 12416589991)) (node (lf 8634004080183119200394) (lf 8633995070778330677320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056437) (lf 81372988112904) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 918833285130780683) (lf 6789149506826970382372) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 8043744281021662281772) (lf 16040452267) (lf 16040452267)) (node (lf 22817710148) (lf 9150639020528540401750) (lf 22817710148) (lf 22817710148)) (node (lf 140204310257855) (lf 7453313342881852227592) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 30238247673875) (lf 17046790270) (lf 6789194546121779052586) (lf 30238247673875)) (node (lf 1405154423445291032) (lf 9150639001836842729524) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 17114587355) (lf 1130504671606538262) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 738667311682322444) (lf 3227941) (lf 3227941))) (node (node (lf 4228128799) (lf 11543085080) (lf 8191237178713918963774) (lf 4228128799)) (node (lf 117111478853827) (lf 8412616119798322495546) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621353597059760200) (lf 1130514568956166192) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375437) (lf 90169886162980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074117765) (lf 3277185) (lf 6494019610548032061466) (lf 11074117765)) (node (lf 10994520700901422022666) (lf 126454307012636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472097464516) (lf 8634112164368642523208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 6125012661583527231496) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 1105974) (lf 828752498369429540) (lf 1695879)) (node (lf 1466419) (lf 954862082686631988) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1130480481410842632) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 8781532959386884407304) (lf 3326211) (lf 3326211))) (node (node (lf 1261038683667218440) (lf 963882479772155980) (lf 93465468256298) (lf 1261038683667218440)) (node (lf 9224227824150620029098) (lf 15435874358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023779) (lf 137999044706330) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 828739302619283468) (lf 3506477) (lf 3506477))) (node (node (lf 2617548835) (lf 112155286749208) (lf 909834882237677636) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023324234301610) (lf 138001460822078) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 104463537324094) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 128652189450264) (lf 909811792090808346) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8634103159368411021388) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 6125057697579801018376) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 1053944576715079738) (lf 8191264186018032074788) (lf 11879456909)) (node (lf 1387139475112869924) (lf 128654940913716) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275530) (lf 137997836943368) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 738671712144752652) (lf 3293453) (lf 3293453))) (node (node (lf 837755303000948874) (lf 1117010364661170262) (lf 96762392526896) (lf 837755303000948874)) (node (lf 1432213954964701214) (lf 1053958868151468086) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1603338648727093284) (lf 137999715713060) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424567) (lf 909804097522712588) (lf 3424567) (lf 3424567))) (node (node (lf 55528357404677) (lf 14630469656) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 117661971955796) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648386740300103758) (lf 138002266128458) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3514795) (lf 122055723647070) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 828744801788035094) (lf 1106053)) (node (lf 1324087979878400006) (lf 1144026463994478616) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99739700883462732043010058) (lf 136354743648356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973843120) (lf 8190984947447971807240) (lf 15973843120) (lf 15973843120))) (node (node (lf 42333143932933) (lf 963864887586111532) (lf 882793492593016864) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 9371981933915436531796) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 7231889363602151653384) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283283) (lf 15301640203) (lf 855775195645329446) (lf 117110136283283)) (node (lf 31339772698647) (lf 8043744285419708792884) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803997) (lf 138000119005226) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6125012663782550487052) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638221) (lf 1144050653854679160) (lf 101160439038008) (lf 103914654638221)) (node (lf 55530236715075) (lf 116560715481146) (lf 55530236715075) (lf 55530236715075)) (node (lf 135255904018658) (lf 1130507971483648042) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211591) (lf 747685509006147616) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3408249) (lf 82470351978518) (lf 1089541)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 8043735289215570313288) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 6124994647185017716744) (lf 2056439) (lf 2056439))) (node (node (lf 139275) (lf 981883683873701940) (lf 765702101304426532) (lf 139275)) (node (lf 1450033) (lf 9371909854331165917228) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 8634112174264247173210) (lf 14295802005) (lf 14295802005)) (node (lf 1148555360443547838) (lf 7231979435594699227144) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 47832447000599) (lf 981894678989979720) (lf 828755794622611498) (lf 47832447000599)) (node (lf 1531963) (lf 918836583665713206) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1130514567211335702) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 765688907164893196) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 981879282806915096) (lf 104458973921342) (lf 6375596059)) (node (lf 125908377182403) (lf 8043699252721969889338) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 134702523007032) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490125) (lf 855775198598119462) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 765696604417376282) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 8412616103305648078876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 7896161338824648720460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 693629114103578632) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 126453166161974) (lf 7453340379872779288612) (lf 1140957193)) (node (lf 3691405347) (lf 1116991671687888948) (lf 3691405347) (lf 3691405347)) (node (lf 14430150857) (lf 1130494775062216712) (lf 14430150857) (lf 14430150857)) (node (lf 3547567) (lf 74773770584072) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 1026932874555457612) (lf 8781559999676346351658) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 918844280247222326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15772475619) (lf 1103483074513403936) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 125351036895256) (lf 999906876395864132) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 126457259802696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726093) (lf 1130525565414785092) (lf 15906726093) (lf 15906726093)) (node (lf 3424599) (lf 909834886801080388) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731907717) (lf 810733704162213916) (lf 8781559990880253329434) (lf 9731907717)) (node (lf 26941055082509) (lf 9150395803058917769260) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783569098) (lf 9371981929517390020684) (lf 130856783569098) (lf 130856783569098)) (node (lf 1144050661371723990) (lf 7453223270889304653832) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 792721505079361672) (lf 13422362635) (lf 6789167522324991524902) (lf 792721505079361672)) (node (lf 103915996995749) (lf 7822320306140008218676) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733373595) (lf 1130485979237498892) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 828743704692326412) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 1117012563415990362) (lf 909823888732012592) (lf 981886983751221386)) (node (lf 12819316910) (lf 1035945568885194806) (lf 12819316910) (lf 12819316910)) (node (lf 1099008066820260004) (lf 1130525563267301412) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391803) (lf 720658413683736598) (lf 3391803) (lf 3391803))) (node (node (lf 12148056227) (lf 16643981336) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 128657088397396) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718443) (lf 138004682096720) (lf 17114718443) (lf 17114718443)) (node (lf 3457381) (lf 8191048005539336503318) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7453340372176197894166) (lf 1597573)) (node (lf 10847144912192639614982) (lf 981902372551442456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 139653412798566) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 720657313366802440) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 909815090625691680) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 9371846803936382615596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 8486484176279750525014) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 8781415865796572561416) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 15436177510) (lf 909818389160575014) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 8486484157588052852788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451415) (lf 16845537350) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8781343810401557757964) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 954848888546885656) (lf 909828286778523704) (lf 6936696433977169445004)) (node (lf 55530505183301) (lf 126456320278586) (lf 55530505183301) (lf 55530505183301)) (node (lf 135255904018598) (lf 1130514568553513002) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342663) (lf 87970862907424) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 8781559988681230073878) (lf 2483134469)) (node (lf 101166882275492) (lf 1144000075715231772) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 9371900862525073948744) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 7231799291609604079624) (lf 2056419) (lf 2056419))) (node (node (lf 9961593097067841011718) (lf 1035926879670681652) (lf 792723699068698660) (lf 9961593097067841011718)) (node (lf 20401496080) (lf 9371927868729675431980) (lf 20401496080) (lf 20401496080)) (node (lf 52232641372183) (lf 8634112179761805312100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 8191210127429340741640) (lf 3162371) (lf 3162371))) (node (node (lf 10134634630) (lf 1026930675532202056) (lf 8781478934883053535274) (lf 10134634630)) (node (lf 1414162721943142426) (lf 1053944574500094006) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826977) (lf 1130491477735243802) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 6789194529629104635916) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 1116987273641295896) (lf 909831585313407038) (lf 1318945)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 138001057972280) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244369) (lf 909823891684802608) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1138712) (lf 828746999200677914) (lf 319495)) (node (lf 129205167038635) (lf 8634031075386093895708) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 9371900864724097204300) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 693629116385280008) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 12482723851) (lf 882795692287361060) (lf 2214731785)) (node (lf 12148170915) (lf 9150422829054728552500) (lf 12148170915) (lf 12148170915)) (node (lf 16711868617) (lf 1130507969201946632) (lf 16711868617) (lf 16711868617)) (node (lf 3227913) (lf 909801898499457032) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 8781478938181588418608) (lf 50031738707987)) (node (lf 12685058221) (lf 1053952271081603126) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 137999447359520) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 882782498147827724) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 12482723864) (lf 122052099571782) (lf 12013854883)) (node (lf 47834057990211) (lf 116561923440716) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941677) (lf 138003608223814) (lf 1941677) (lf 1941677)) (node (lf 3440987) (lf 111060607123526) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 918820095219302428) (lf 7453232291282698944544) (lf 1138699)) (node (lf 97318390292645) (lf 1144008871808253996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252525584) (lf 8412679184486756958292) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130745) (lf 6272640657369000624136) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 13690830859) (lf 7010591501604692099110) (lf 10134659219)) (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391763) (lf 909808497985142796) (lf 3391763) (lf 3391763))) (node (node (lf 1279039888305635340) (lf 1053967666190827620) (lf 855785088968278072) (lf 1279039888305635340)) (node (lf 139650796044462) (lf 1117012562409111606) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1103483074916057126) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 882788000269369366) (lf 3522875) (lf 3522875))) (node (node (lf 12148121765) (lf 963880277192015896) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 125358687682646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 666609719791681544) (lf 16040911055) (lf 16040911055)) (node (lf 3408231) (lf 720658410730946582) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p39167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e969821c8f0b207c3c2529b817e4a6c0e3539981f606cc0428339063605849bc92d70e254aae00a80bf25561b0a9cbc7eb0e914e5607f9390a7270aa4308538fa71e354a9bec1d726f94e4603284cf02814e3e19c8da8a71306d404193888f2320cc3c8538d81fe4cc23cfc7890f3d4e2e04486850d120a0c134538986da05843c387eb0e2d499e9339354a70f117c9b053858dea02fa956c339017e4ab40b05383817e481624092050de54e061548614a6ff02349b3537d8d0a1a24046827f04d54c9e99381c0a6f74c94375537981f604e29bbc339049d4dd6042824ea6e70a8c13653678d0a1a249b34777908e1dda9b8c05b01be06b40e0813925ae1c929b7c81f0e8d4db63e287890de14dae3a487eb0ddd4da604480ef051a4c429b3c1dd055609b29b2c7eb0d951f7642387dca6c74b5c3a24839907620e29b0c6fb017d4d7e6a3927f1a611f2642387c8a6bb0b4c176535b85a60cf29acc1d3261b4c3494152ed80be1a143449283042e4bb46a1535790661ce49415349a6921a143448ba0a6ab0b4c175535381161a14344826b269700bc9395349a6964d229a8c2a3269f0abc30c534d846a18729a5c6830d0a4d2c1b58c22a6971a145a853498d0e1a2494b8d47268f022c0bb81011a394d1604586870d1204040c68174a6870ad415392a2a68303b493c533f9a8616dc6a65203a406334a99ecabd0a3e2ad299dc68b0c394ce62ce8610a66f0e1c00a5335a4de4a8a999c0eb26014cc6032813ea65f35540d581ad1a8649fc695532d817e4aac3a1474190861d02995c14500d94ca64198738a64f1c94992c8330dbd4c8e02e80bf25aa04f2360c0bf0de61b0440ec753057d1dd642587748d8f1ce4363881d0bd94c86610931f8d76308a98ec2712637094498cc74325b20aea98bc04724514c566c6858b1bb54c4e42286e8a51718ac94587f0a623013c056530f810a017c0e992eb261b0944985c737261321143a152d3a5a61ce2983c05f25d54c160d5817b017e027437988430dcd4c0e02880b0a603022402280aca5ff019403e868f0d1a011402381a6a59b11a42368dda8d9b1cd439e86c10d9a1b6c3ce92cca5fb1bdc05f52fb817e1bcc37b86c10d8e1b6c3cc92cda59a01c297cc0bf07ce1bdc97bc8330f314bd61448268a5e71cf43f5879ca5e3017c0308d88a5df11c429d52ed839a09b2975c1d304314ba60c881caa5cf0e1c25f83eaa5cb00bc136527f811649fa971c05d0072035c0a492c4a5c31d4c15d52df80da000c09c52dd81364b6e15c86e925b321143aa52d1a5a202fa96bc8330e054b5638192d390661bda968c6f9244a04e2967c6cd0eb54b3600383e6a597020c0428d42a4f302240c89278a593210c38052c780ba00ec06f8145258b01b493dc0bf24f61b6a961c81f0e294b0622d80d2a51b4a3439a52bf82f2072a95ec1b302714aee0c39298a573210c39a52b7908a1c4295ac8430f294ace22f8061036e4ac605f86f3255f1b043dd847aa55b1c44955c8450de94aa695192a78d121a0c952c2a706f54a8e3458616a5431c840e1529d810a039494e529f80be085c0e0873510861c8294ec1c1017e4a6e93d8720a5331a243438173811605ca94bc6890d060de294ac68925271a0c1bd475981fe04fa364c1c10e4e1b243ac82be8e0b1c1440f873aa52304e4036928f8e024a3642186daa517212c4135285811a4a1290fc08f243d4a26366873c9027211c40952878e7a02fc36686faa4ff1a24343927ea50b0ab4134528383a6085a940c4cf0a7549fe0838176a4fb0ae405f875324f7210c3795279809a02b293bc4b7024d49d6062837aa4e71a243439271811605da937c6890d0649b615a837a8ee317f435a46d78dae1dc2931d2630ee907860ef81e10c9549ae0528458a4d3056c0be5267906e1d864238760a4cb19941ee84c083b3076401a476b90961daa931c84b0ebd498624484a8864304dc190482b905618aa92fc71b0f9720ec3e5525d8d0619ac35a525b826e1b4627887dd0da21f5426152598d0619ac30186b48fb719ac386c64d0d011b5636a870c8db31b643ed84ee8fc71f8c3f7877ca4af129c27792558f8e494e42587da8da71f5c27786d30fbd494631587df107620aa927c4c1249b1f1c3e9c84b0fa5492e344835106a60b8c133524985da491e3b386d50f9e12a23b1c83b0ec5491626e853aa48700bc0188560a483146405281c9034948fe0f282af04cd48f609b84c2a4770ab413252398556099a91bc5150bc20f1422752358bae142c213844ea467121c2535231803600c41e7522f86a248ac04681d7055a099a143c1d7050e0992916c2fb020604821aac68906b60d52915c68906a948a603180f100f9489e3cd9225903e1c12911c35905ba0c0a473c08d06aa239a910c0cb019e00d20ecc1d903b6192a90fc4710869487617f8120a43703c40e552198c2a1874154921788ea034a90ac51108a9484e078921180c6101c03e520f85fe04aa906c0ff0245482e2888458a4132a541ad8ba2a40f1e54902c8430f75480e67384ed19d5480632982070af947fe24d849d0c9218cc181820f03fa00d28fec5e50c8218cc8fdc51906c61a728fcc5190d3947de0ee8264a3eb20dc3f9c8470fe547ce288869ca3e3104427a4849909621228f7c10f02e147b624a8497006947ae0ee82ab044d) (ReplayFast.packedGroup 6 0x366c9bf93af1b41103e02d86870d0614ec25e83e507ee36820accd7b036a36cc97a8159081e06d40418d8900b602fc67d80cd1acb023437b88330e721bcc421875300b61a143448dab057609bc135802f039a085c18d813f1a6533ee04686850d1209a413786f310861d4c15c8daa881f023404181b500b602fc37b88330e721e643428689081e363498a8219043a0734009831b04da0fac69b80cd240d103e041805b017e1bdc41987990d0e1a0c1c3840f19f6034429d84bd07ca0fdc6c74cfb811a1bcc421872b0db6016c342868904d209b4137801d005e07340eb8d65007607c403882e907e6345493b8d84881f0e1c046805b017e1bdc41987990d0e1a0c34286890b160fac25e853b01a209b40e6928682b30234041805b017e1a1434482a326fa4e2c134826d04de07340ac8ddb0dea211436186f310861b9c041805b1ade340c01d840e82b3020c02d80bf0dea211436186f310861b9c67d803b1ae2363467e838702b135c602d93ea99f71bd442286c30de6210c373808300b635c467d8387007205660ac809aa5eb020c0da805b017e1bdc41987991b3e35f46cd858b279636826bdcdb327b637c46bd845d1bed35ee6d481b50106016c05f86f30dee210c41986db0f3237941c38d7b07ee37da6bdc08d00b61a1c34186850d120f9403884bd007200ec29d8d0f1af6034497a539d8dee20cc39c8da9011a4d9c6ca805b0d0a1a249ce82a3039e09b410b8025005e0c6c09f8d3ca7b706d404193f326fe366c9fc93db1b4e1e541fc88430f7612046d053fb86364a429fcd3f51bb64fde22e8ddca7eb119422f8de8a7e74fc499d53db8d0e1a0c23a853b097a016c34293d5070e0fac1f2857f07ee4f6c30853f18d0611d431f863727df1a1499cc2a926714fb607d831b26454fae2c59286a7d336446fc863f0c6e1a143448ddf0b424f9e2c58bc4a7170a8c9c553e584ae003c0b0440fa7ae026c207815982b200529dec37b1b954eee9dd84349bfb161c6fe4dd1a55237426ecc05b1bca4ef46ec53d78072027a957c58b25f5481e25e81428be302fc37d87eb104217c26ebc5831bdd36ce9e786870d0a4abc6d9808f08e610c421a8ddf086e0e041c48dd7007a0fcc9038df2a6074c943a252078106016c071845f240e0ad46e681b52799481e22f80e30d061a14308857f08fa481c9ef52b381c211949da4db3a55e37ac041805b1be6038c22e92b305520ad46d98dcd036a1b02959d2af1be61a0c34492b3260606d49eb53038d061a14308857f255e37ac9818ddf2797117402d838727954f8e34186850c2215fc22e80e30106016c05f86f50dee211441987110e861e6420a8ddf27bf016c9e5c3f707cd4ace9578deb1be61a0c34492b327ad4c0e6f5845d01c6020c02d879910664bf2959d2af1bbe0fdc06380cb08ba038c959808300b606d49e58da3017e1bcc37a8843108a1eec3a1847d086e104421c843b04a6375c685826f26054f2e02d86850d1209b40eb93cb1aed4f6636f88330eae0afa9e0c0e108d6161c9da52afa7be0aa406880c909da06dc041805b0d0e1a149f18431086a10dc1c492af1b6237746ea80e108d64f02957c1b70106016c071846127b202fc6e986f307fa4aba9f1c05b1bd236bc07184610d814f7e34686870d161a149f1808f08e64f7c21853e389da06dc041805b1bd2038c23080bf0de6210c3dd8ddb27c3118407193aea66f12f40a052b382ba057c95993e1056a4cdc6e653e18d061a2499b93d786f637323adc7eb0eb60afa9ddc02701a54ace9dd80830d0e1a149eb808f08e610c421b93e1056a372c9598dc6a7c31a2c34293d7011e1a1c23984310d1a4f7e21a838908b2009c06980ef26754f5e9dd84ed27bd4eee27686870d0a1a2419c93d7004a008401380cd019e09b49dd533781061a1434483391b46023415793dd04da37ac0e681d71aee00ec6f9805b01c6117405f86f5108a1b0c99b8ddea7bf1a0c344926d1b914f5e276833927ae366c6ed93dd8d12023434282af04da00cc343847308694f5e19c815d27ae11ac27680830d1a1a1c345868527aa023c2398431086a10dc1c4845901da4f6406993db855e36829eac05b0d0a1a246cf8de9011a0abc07193d4a7af11ac27680830d0e1a1434493d7011e11cc2188435086e00cc9ec8da1055e09b29ecc0832567038c1fb92b2a7af016c34286891aba367c6f480df011a0abc9eac26d07ee075c6b893cb817e00ec9e546fd8dfa02fa9dbc3390d061a1434493b6a7a734ec2768d36a7a320cc36253bf886a4efc1c48dc4a79f1a2c30a53cd817e4f2e37988430db601c29e4c43708f54f1e02d814502754f1602d803700e14cfe9a4933f1aa54f0e2db841ca78302fc9dfc6f310861b6c02d93bd807a0fcc03853bb886a367a9dcd3250f7d4ede2db86a31791105619c80110026059420a8256a76b0fe497dc05b25f54ece13882b8a6e305149b852cda59a37942328df0a7631bcc05f53af87ee1202943d28704314eb622e80be9053211c414862aa7570b24134424f83a60ce4137824ea7531a1c3418689169630441b58b9aa43b014c90e53a180b64e829d3c33906d94e9606f93a380b601d29d0c03b00d94e7e0a280df25214e766d4937d1af54e6e3468542a5bf038415f529180b64b7c3f5873d042e003c0029290a5bf016c371870725bd)) (q (ReplayFast.packedGroup 6 0x4f546d14415836a00440ac808300b61a1c34186850d12032c0688415017e1bcc42186e70e5637cc6fb86a717820ce46d08d0f26fa09b413480391ae6007401781cd04de07c404d82e902f20484692479582b21a1c34186891bf24e7420dc3390d4a2f0220ac1b50022020c02d84731bd2363c6ee8387017e1bdc4198799049e0f9c1fc8df4849f161c6fa4011883600446c184150d0e1a0c6c4853b1b5612f46e383f70f2a093a6c4c159010611d42388dc71ba237242c583872796374c6bdc7971a0721143d440118022106e22d845f08c636ac6f24011882a004420d4cfd811a0a8c069441b8d0e1a0c29d84bd1b56020c0da805b017e1bdc4198799049e37646c4440f811e10c2127c05b07ee4bd2008c1b5082a0564041805b08ea11c405f86f30dea210c42287bb0f5200446c48d8d1b2a0e1c67e840e8023020c0da805b017e1bd442287a90e861bcc42186e708e2034406581590d0a1a2400883f71af6376c127841b082e16dc0038d028023020c0da805b017e1bd442287a90e861bcc42186db0c6e11d431f85a108e2033c0ac80111bb6093c6b784168023020c0da805b017e1bdc41987990dea211438881590d0e1a24954833902ca2ef407c801101f6162c1f293371a794aa604181b500b602fc957939c882b4aa46e38415255205646d5897aa7db03d4069497b8d0e1a0c3448ddf1bca1a9c5e0897b0672366c9eac2a327554ef607780d2a7571a14344808d04d20b2e16580d2882b4aa420a8dc69ba74f0c20b8d9708764e2c6804415a552056402d841501a2032c0ac86870d061a143448ddf1bca1a9c5e083392756366a20ac1b508b6034406580830d0a1a242398ddb1b1202fc37986f51086211437387110e861ea41278417000e1054681cd9b271609a4681826f013d093e06380cb010610dc21c843b1ba6340c9c580511b36093c0584cfda78610ec6be938b19f94d9e6fe8d94a5eb0f941f48381070e4f6c98a8df0a5530fdc22f808300b64aa46e681b72705373e2c38dcea5ab34049c58d96a55306d422f92058106016c05f83f708be4812936c0cf028206d406880cb01061a14344802f01f203fc13681650672345a6d9c1b502b2020c008838702ca0ce49ea41598d061a240ac8db301c2038c6e592a51b6136ce93692a91b654a8e05f92d5027549b69378db39b6605646e34db3a5ea4a8c6d9868302b21a249368dcaa6730e041c393db1bd1359605f86f30dee210c41986db0f3235941f252cd85664ce26d9d2f50d0e36cc34192cd0a7612f40ac92a307ee117c02d9339056a1e541f28381070e4f6c6e452f582b24d9c97a93bca7d71a0c34481ab06fe35629dec2a50d061a249de52f5a6ce4b346f0815925ea4a9c6e452f580b64b346d986870d0614ec25e83f708be4bd299cc45f0d061a14308857f26714d9e0ac9367275f4a9c6e54d7188da1a1c341853b097a016c9d78381070e4f6c98a8d7107d14f6e3438685278b023c21a53af88da1a1c341853b097a016c1f5858b1b1d4d9e0ac92cd1b5637449b3858b254e360a9b3c05b259a36cc34386830a7612f40ac8dab1ba20fdc23693398f2a0fa297ac38707ca1e563ca88430f761202966cdb308ea4f3a374c0390876027437488450f7a103a0accdb302b2037c071853f1abd375e03382a501a5343e684938b1b4105666878159011e1a1c3428db308e210d41c48dd3086210dc6ee8dd5807a016c1fe80710dbe20cc3df848282b3375c6d98d0f08e20564345845f1baa378430e4dd5811e1a1c3428471086a0e241c08031004e020c02d8d8f1baa074c01e83f300e21b6c42186bf002a03ec09f8d389baf1a1c6d986831a1e11c429d84bd011e1a1421a8389070210c421b81b50106016c05f86f30dee210c41987bb0f32375c6e98ddd24ef0ff423d4de1811e1a1c34284350712009c218868b054a034c077920a9bb336142678d329baf016c20783e507e63752687cd0f27ea376c68793f527ed36ae31f86370d064fba687cd0f010606d402d8d99817e1bcc42187bb1bba12042008de09b0b06d404193ec9af711d46f24d7187ee37a2687c1591a1e4edc6f483f7010606d402d80bf0dee20cc3cc86f310861b6c6b78dd727bd35be02d8d65800e01c2687c68b0c3a020c0da805b017e1bcc42187bb1ade0a9468793af1bd1343e0ac8083036a016c05f86f710661e6437a88450e861c4437988430f761b6c19c8db30d0e1a0c3428689082a35941fb840f07ca10dc208843b097a4f1447782530a7609bc06384750162343a6b7cdb30c7e18dc34186851ade37c423a93389adf056404181b500b602fc37b88330f321bd442287430e221bcc42187bb067236cc20a8d6f1aca0aa46fb4d6f80b61a1c34183f7081e0f9420884bd04ae14ec0e984751b29359602d86870d061a1467d853b097a0fac2bf86111bed33ee23a8df6881f0fdc23d4159836a36cc0418159081e33ec9ee8d651bca118c6ee4d6588da117c6fb4cfb9b36117c6d0440f8d0e1a0c238853b097a023c342843507120e04013803300b61a24207936727ba09b415180bf0de61bdc42188330db61e646ec8cfb1aca362267dc05b07ca0fac1f9858b1b09103e3438471011e1a1421a8389070210c421b8d9b1b32103c1f9879510861eec23d8da082b336cc9ed92cd036a020c02d80bf0de6210c3dd815926fe) (q (ReplayFast.packedGroup 6 0x93c3518b8a886b106c21a8d471a82349c18d86370d0619049f88d4909a6354425f86a516f510d620d85230c6e1a1c32093f109a610d43ca8dc91b06371c6e68d31097e13b45ba8b39862e08ec6da47958c8218dc9f884d30d120ce49cd93a927a61e546c68ddb1bd60c6c25f8b3891d334a41898d2e8f2b1a3434586850d124f4c2768d9106362cfc2088b370dd3115465c844e886b0044343868919ae334466f92030869148e6cb8d9f1afa34ac18d8d2b0d0e18dc32093f11b36134c6d184bf09da2dd220dcd0f08364cfc474852301e61a1c34186e91b92371c3ca84ed25023732374c6370c7e168407980650d120ce43748d8d1bb637c42c588ed12e51ba6343868325020ce434186850d121ba42db8bc90d4e4fa2374c6370c7e16846f28df909da1ba2474c41b0f5214c423b46e98d0e1a2419c88e926ce2ef2291c0110c7e18dc342868919ae337c6738cf1067216dc2d093e719c5106e6d586e901ea004420d852319a5106e23a86e901ea0044680841b0a4633aa680c0f50022339c291c5230f511e0e9ab87828a47486c26d92fe88371ba468792cb083621143f285228f5301940a1452389da116c03292070a45106e276845b0f52106c6a28dcb1b8e0e1c20b843b087234046e28cb9808a484a20dc4ed00221a1c34186890836337a374c6e91a9e34fc0738cb91b551ba66d58d0f08ea32e46af8d731a8a358407386e89ae737a40738d5c9abf372c0738d589a8b13b434386830d12106a68fc01119aa039c6744d0fa79e36ac6cf8d431b2e11d46848da299734bc423a845b2596004405f8cb91a1e347c6a38cd31a820c4c11d8d449a3f116c97880bf0dee20cc39c84751a3e360c6e38dcf25d5347e00893a9240608ec68b84ed1b220c4c6e04d179b1a0c4c6dd4d0f88b64bc405f86f710661ce406582a91a1e4bb46a04d0f88b64bc405f86f710661ce423a92831b0636346c88d0989da4ea265cc6f9103e1fa437a88450e22116c6cb8d9f1a86368c2768523097a49b2008c01126861a249498010886310c469e497d86364a0a008d33b00224f3a218c5b71a55093e6d4858b1af9004600893a9049e00460088d470d0e1a249a3424f9a120aa4008868f0d1a1a1c3448d0f049e353c045929902ee008c0808d1701a5093e6848d0f00221a3c34686870d12093c2188d4901164a640bb8dd70202345a218cd091a1e36aa127c6851a12343c12780850022016c343845f07ee36ac4be8d3b017e32e437988430f764f8423e8d511bd610dc04584309a13004406f80d701c6357c68492bb1a9d343e00884751a7611cc22d80cb0d0e1a2468f8d0f1a9e05dc0808d249a3f004434386891a9205dc0808d1e9a1f00443438689197235340bb81011a45093e127937f1a1d345e07780f50351343e0088d430d0e1a2404581770202345a3ccd2b50db5093e6d5879905520044065847308ea363c6b98d891a76093a3ccc0d701c6343a127c08708b6004402d80bf0dee20cc3cc8cb91a9e1ba4127927f25ce34e26b9c0110d0e1a143448d491ae6366a6c7c0110d0e1a143448d411ae635f26c4c0110d0e1a143448d4d1b3e35ce9728176997300449a48411197134ee0dc81bd1a7649fc6a84cb9810e0fdc02d92b08023004499a92a700212f066c18dd10d0e18fc31b86850b42371c2c58cb695bb36546fe8de492e70b140694159a56e1e5a008c01101c6035c07081590d1e18bc34386430c6e1a246d88dcb1a1e0ce44b98229045e0c0c6df868113c32b745df832d13c125ce6ee86870c7e18dc3448d8f049e16745de443586720c6c59d41558b1a20a43ff4011a67600440aa84351bba10d422d84651bc237a221ac45b08be11746f08dda82ab055421a81b5275d10d621a81551bb923a634386830d120ce43538bc0886b0044152929502aa00441528083086a4f3c02d86830d0a18442bf93391bea0fe497c4435886a05549e786e988ea37ca21ac15500224dfc0ac86870d061a246e5841b1b41055600882a500ce056404186870d1232e421a81b527d64a9c07a80d30112023c4748dc71a0237240aa86e8886b10d40088689054a4a4a21ac08300b6366465c8973279e0fdc00882a526fe25f421a8dcc92fb0fdc02d86870d0614ec25e92cc886b056403486870d0a1a246d193e3067210d46f54973997200449bf81590106016c343868512e602fc37a88450f5225f46cb8dd119f6372404793be92fb32e400882a526fe019c0ac81530d0e1a0c3448d7101ea034c474897d0d4e4e3a4b9c011054a32e434186850c2215fc033808300b635c407a80d3011e25cc05f4d718a364e6a21ac8e9175a10c421a83ad081132e600882a50d061a241bd8cb899f70e1c9e14cb9a79e00449bf81590d0e1a0c344847512f648146e38d9b0836377a4bdc1b5036e37324bac1bf0a8525ce37b88330f321bd4422871127964f7c6d98dc880234a9c0084415a5a602fa008c011082a372a3cacdd11b061a1c31f86370d0a1a242c585a112e625d465b8bbd01a60a8c6cb82c304962ae220ac011082a116c6d58ddd08da37da20ac41500221e540da808300b636ac05f86f710661e646fb8d711bb91e560ac86870c7e18dc23a8cfb1bba363c2d0858b181510560088d8f036a020c02d84151b5602fc0ac86870c7e18dc34186890b4225ec3ca858b12e62ef465c83390d4e) (ReplayFast.packedGroup 6 0x44cc8078e9b1b3a4e7c84187ad01da44e47dd8191009a4d0405785e50a821a7422782fd06e712dc095421f96c6087c1b990fd21f23a248268f33010a0ce407081b5007209cc12987430e9221143f586f50dde026c0bd907f170e1a0602d86f922490dce18d88e51fe9087e4f08b630d02020c0da821f21fa43e4744900d1e660ce402d80fb04e6094c3a2874310662114381878126f204f41b981450a3e41fc5c3c53f224d087e0da808300be2e1c751913320223d0c19c81d301f6035c01c82570e8a1d0c41988450d8a1ce437a8015043e02fc1f0c3e122d92e1e02f8083170e2ef619c81d3176f095c9ab8744970f06d48078e9b273e420c29f915301c245442308d85097e452a5b1d11322c241948a18ebb1eae020c0e980e104e64c6a340cb630d02278682690591e3a415402f808104e64d62340cb63010606d44f081b501061a0489990110672074c07d81650f0723a412b4681836a1a045de8783170e4e7c5db4bbd9d36384c19c8273166a29e41ad8352976f14fc8414b8780be020c8078f1106724a0c139930b04a52dd62fb86b896c72d8c826831b1fe92d8e04181b511ca278687e90f9201a3ccc19c80fb04e6059412988e9a6de1c52472c08306364044721900f1e22038419c81d304e64c6412b47878fd61e1a3d6c1b50f06403c74d80e102924a423c1c05f036a1e0c9d3473d83661c3e18b92908d032d44340850116951a0634b85d10c8a14145a5462f8c5e403418a91048c5f0c6c18990148a471e243d6443190861c3a209d2a702bb057499d4177802a4d9439e415d82ba49fc0a9801108264dfc9a4822f0462337c6738cd119b233740bb85b7062a4aec07a852319e105de209815d0022339c0088cd5035e021c152806701161a1c3448b750afe089c0178176882705742099299030a347404586870d1205dc01786fb2532061407a92bb02a64d2493f862f0d02148c346868b08aa10c4691462f847618ba37dc6850d124dca291c6870d12022c0bb80f90046054c9a4927f0d1a1a2c15480d308aa116c23a8d3b0df6367c69b8de91a0e37ac6ed80850a451bee5c393a88d032d8c474462fa7520044346868b19ae339c668831b082211545a2441382ba49fc4f081530022104c9af8cdf1b92360c6ac81ad047636d418b862f010e360c6cb92830e7a1fac37d8dcb1abe4eb2317c2c926a510c69d4843108222d1418d8d7d0b6e3652209c15d11ca08ec11b82c926a605740a993490d12104c6cf8d170d01104e9d4927f13c2054c9a4868d0d16021c20984110c5e2edc0dc8b63168a11549a28d1525061cf43f586fb017e34440738d24976f1a246948d2f06261a0659a824b14f118be31f862f0d1615dc31b868113c235f46aa932f1a5636846b38da70636039c0e7928716a62e862d18b4c970f10445a24b63862a0c6c6c04b398b0e4a1a4f0c05d00be34a2472c153269249fc04580110d0a1a2466b8ce719aa33440d7831b11ca33c42db8cd905464d2c13648e5810e017c00886850d120aa46748d1f08ba02fc37b88330e72239410f81cd03a609b466c48e5802233bc2c38ce282bb4cec472815d002208c466948e582ba239499d801116c5239699d815d11ca2e84118801119ce4edc67848e582ba004459c815d170e2e84118833901ea0044347862f0c8618dc4728089045208bc66e868106062ef4343868913c123960088ce901ea1a34343868b0d12333c22a843b11ca2edc5ded20308ea375a5d0c15d26fe00441188cd8970f4cec0ae801116c605740088b39170e0574118937f002233c49db8cd8970f05740088b6302ba4dfc96581b5170e37a46b98ddb1bde018422f83f527052e1e0da815d054a1a0c342939b08ea18442bf937f259608c45bac0111a3e33a46718cef08ba01841c38b6587ea4be25b1c23119bd2ce61188ce695bb4cb412b497b84e249f23cac2af0c21086602f82188df303a423080be886b018c21a46418df202fa0aec15d267510d626d807c8837101c227424f80be4e620aed3cf0d120574342808d054609b49c5868d0c6e1a2c3208455086a11d420d8d511a92351c6a68d411a9e33e4127843b1a4e134c18d84bf16c5106e0ae843508ea1a2c346938b08aa1a24342808d054609b412486870c6e190420d8dc91b964b546e68dc7049e10ec2768d3109a612fc63044358d121a1404682a304da00949d5441b8106106c342815d011a0a8c344826d27164fc49fc824f086a363469b8ddb1bd2341c6f5831b01f6148e25f80dd264510d69f892f101064e2c3448685011a0a8c13681cd04d209bc9be843501f634246f98ddf1aee342c1c3803f0876037404f801527a21baa21ac68b0d1a115434386830d124f4c69c8cf708762edc635836b16c9093e0178025027d057631f86370d0a1a24127841b267e06d46e48d831b2e37442db85a11b8e2f042c5815d1789106e20d8d4727e234ea20dd3f112f5093e12784350c6e106c008863f0d0a16842918cdf1b92360c6e38dd11a62162c2db8b39170d148e31b84350c7e1684127933f08361a2419c85231b1a34dc6f8931506362cf2291c24f086a4cfc20d83390a4618dc31f85a10d0a1a243ca8d950b6e2e823cac6850d120c6c6998d3d08624f9a291c6370c7e16843428689167e2cf42db8adc849f10d420d8d971afa34ac18d8da90c7e18dc3418d9b0b42)))) (q (q (ReplayFast.packedGroup 6 0x13fa2e8c6850ba1140634385008a071a1c28144fd8d0e13f203ec06300f902be04480ae815b022405640b3811202ca0a0c065028115d632785748afb193c2be45798c9e15e22bdc64f0af512ee32884ba8b9f1a142e745cb8d0a172a182c65306090c2e329830a8607194c18143578d120d5a1a9c68906a50d3e344834e99d3022c8f74171811605c20b7c08b02dd05d604581748a0b1a1c2824ce78816104a37dc08d0df5338e329922299bf012c9094cdd80ce47aa66cc01119d5335e0088ce899ab00446734cd38022338a65cc01119b92f160088cde977b004467748e583222f220d0c06308b6034c15a912b08c644920a1c085263501d603a81a10286444a39cd38d1fa1050e0a190648e271ce410841438106450c8b0806502861c4c47281b7099e46f2472c1d300be46ec8da88e5237d1d0e993806c834301d40d08bbc827f019409f80f9178906860d080750e86415465c8e9a99a3157401a4ccf8bae1a7265cc1b5010643e40328143099e452c8a98759a78245523aac7650e9b20943a64743834201d4032821f0e861d647c8474380ca1d6404281d30672095c3a188450eaa4b7c71446f78dee0702630c5d30c392f2607681ca978b03b495f86f89783447c1fb91248e73178434e41a18342416439c90fc977b4cc407f8fbe8e7344cc04181d30672095c3a288330e72017c9759177057b161c8b641a180ea087c15e8b62833f068434d819e96c701943ac8fba92fb11848a847358a32068c377c6990c390af604281d312fa1cd43778f1d208a09cc1288743108a1d5415e46ef83a6021419c82570dde1d14419873900be2d8c9418273176f0c4c7a64b8781f203fc37c8b399f4205ec77f46ef83a61bbc13982710e9308e479546ef810a0ce412b8743108a1d543a288330e5e0af479080db0dde2ce40238fa08ddf021419c82570e921fac37786f90006026a59cc1791e423e8407f812105d20bfc83d803f03e11cd602f8065011203ac0228b87208a039459c905d06264a0c5a8873510861d4c15c826f00fa3e4498080b1080e06742eb844e9673074c0428239209209c459c8250970f074c042833904ae2e1c37c80f926612e1e0758179260209bc59c4b638e8621143aa874510661ce402f92830626422415ec0e505792ce63a188450eaa0af407480e5214925f6032813f01f203fc4be8f9093c309443a487eb0dde4afc04d497d83a61be40bc921a8f5b09cc1388f2a8f0717841dd844e8e4708e4824907504e21c46987858720dd1be604281b506721e0c0b046f7810a1c9c391881f108a1d1c38893e48dbf4b643a1421f80ca04fc07f8fb880eb01d410f911322c241948a1901f010606cc0e986df2122039437b8f5704e605ec12887490fd61bbc04d803f21ae08e48c08317028e4a7a37bd0650dbe424407281d30366020c07587ad23020c5c0a3929f0df21bda3d6d0650dbe424404187ad01ca1bda3d6c2710472435a37bc1d326351b7e04186df1eae020c0e9827304a21d0c422875512f91b7e37b91810dbe1c4e07491ba8def074c02f831725061ce441987450e26094236fc1d304724c7486b421f843e416487e91330dee404210fc21f0dbe1eb482a900f1e72036c18d81b50106017c8aa91512296117c2c384148f5b02140e987ad1fea3c4419c82570e8621143aa827312fb036c15d47ad8636074c042805f0dee3c74139930c8def0c6c0e9808500be0ce45db46dfa1f241348068f33010a06d419c80fb04e6094c3a487eb0e2e05840bc817b243641fa10fc21f00be1b7c82a900f010606d437b87ad210603940a391390472455485c91512296073c472c45f16711eb602280eb01123eec0c89341242602bc28885e5089d1c0629f91528def1a0438088430ea60afc37ac0e922a11b7e36f8ff506361bd437b87ad01ca411237ac1d3010a017c07592830e7220cc3a2825104de09c4824823920ba051c37a90448f5b0c6c0dc81d300be1bdc82293570e2b021407587250e8a070412886f982f209bc98046f783a6021402f80eb25061ce4419874504a209bc37ad2791f211b7e0e9808500be0ce412b87450e8620cc42287390eaa1b7c074897d20711b7e02f92830c5e0c6c11c93b3200d1a060da805f06364de210fd04d043e03a4892421fa01a03ec0da90f90672021410f817902c21c5440f874704ae074485982390c5e4e2210fc0eb26021eb4137931880eb087c340911322c241948a18ebb00ea407a05fc1b301c24c9a03ac1b301061bd484880e100be46ec03a88330dee02fc22f91b480eb051402f86df00ea0fdc8da46f38df21184379884308ff1eec23f46f58366074c041805f01da3f4493c853f04de46f41288743108a1bd437c91ba8e2709bc381d3411fa11a0610f870321fa43e4744904d201a021419c80e1036a03ec38981610d0241fc0a288e50e86211439181c691cb038402d808504ae00149ec806c8d0305e404280ed0f5a2e1c3a188450dea1a023d6c0850112095c12981d104de4c44859471381c2016c19c80850e261c54419881f0dbe1d1c12b8253000a09bc3d6932b20fd1eb69a08fb88e07087c381831b1fea4044721900f0106038419c81d304ae1d0c4228755057d1e060c88f828e07017c3818e5920aa3fd404281d303724e7c94190450e7220cc7c88745268209bc128470380be020c5de81b50112) (q (ReplayFast.packedGroup 6 0x26f637480e9214a26f40748eda937b26f46e8c191243526f607480d5137a09bc13890ed266606640cb8d3f1bd2379c34e49bd904226f411c80e901aa072c0cc8dc91b9f467438290389b9b19cc3594dc99b5608e46f48de70e2526f602280d52436065c6e489bd0162175c30e4dc98bbe0a62374c82103a61ba46e48dcb9b823c826e4c1d300be02146e48e1304e64c3c1288745272e4b5c714938d1c8606cc07d813b26c20f8c7684dc99b8e4c5c14d82391b2a09cc6df80ff09b605026e3d21b0a261bbc0d34dc184e6050a6dfcf4d0e0a3c426aed3070f5b161c7b2429b83a61eb40a1429785361a6414b46e990421ba402688e51aba356c73480eb1b7e4ccc058819b033a37046a2907a9b8309c466789bc9b7f074c6dac26f028536ce84487051ff91ba641081d30dd239a40758045028609bc99987358e6a02c26d8c1d31a8f09c40a146e990421ba46a34dab809e03b41498da9832e02b26a3c0ed1b2a09bc1388e77009e02b40cb819919ca33546a34d978d620ad41be46e99b2e01d4410804501da09bc05893330332366411f8d3f0dd1369e9998199032e37bc6f68713207936860178109060a0842382c3171a121c146804d9b856a034a6ccc04501da09bc058843704e2074c11c90f100fa0fb487684830f7e1ef49949309260e095c2c2833721e60ad41bb4d97904236560e981429b23066c0ce869c9b1f1f644134d3182c22f0619b83769043208483f80e51a623a245e08f3304e605ec01c809b0dd64c940368d5f9f7205146974bc181ca2f04882814b224a357c9ec93a29afb4c949d14bc19f724e34806814501ca35f4137827121660bfc6c48179017e2f049d140bf828a02fa6c4c04d0256048405a802f246e08426bec04d01ca35f46c48005028536260d58d83828a1d0a6bec0e5028a35cc85982ff02f204ac6be806d007a12dc88d4d7d81ca1b8c96782b89ae7074401d8251260601b2698c82120fe039403a8d311e6605ec67dc27319f5358601f81d11ab3026c9b582509a6341fc075808901ca06ac7dc81a1010a0afc3a987a700ba34be9c6900c904301d46978fb91e6620848828d591d1200e469890b301b609cc6b080c5224a211c80680ff028235cc0bc8d7781361bac9928d5f00e135ce02984d52419211e0d9884708c2118c893912b1acf1ac41be4d618072072c0bc809b0dd64c945e080709abf0fdc88f4d5981b609cc07881cb02f233ee6ac874104a2001467d4d5981b64b82410cf331a6242cc06d8273271a08e48068e890072356489282391d123ccc410850f096e138426a853f2236114489383fd087e447c25f8c289ab305e467d4d3181b609cc6984d55832e066434e438d9aa21a721c5c38d0716192a6a8c04f052a11340584d4f836e1e9a6a3c0ed1a8b1a7469fc04f052a17740584d3d80da4a3c6804d3ba6621ea4084922b1a730ddc1bc82b51a6f19cc699c5330d6534c60e881429a5f23947dc4713808a4cc40178109060a1c4c14a869c8e2703b438980b080eb057403a4d2b81b634a601f8d2784ee33ea692c2510e8a348e9948d089a3f14fc4be91529a3b095c3a28d17a652085a68ac26f086e02c2688c21d1a1f4bcc1f346f381d21bca67dc08125b92dd602f9286882b017c20a48e781b24c12427c08725651b3603086cc909706b4963484781024b8a422c08526ed210e0719276907711842404833810e33ea418c46725cd20be04588e6905b1a24917482b835a4f1a412c45f27bd208e04093d69043014c907407180b601c2036c05b00d901ce02d807280df016c03741618106058210bc05f042d027e040809e84ab021412a4251810a09420b1c08302c50596041816487cf01841f3409b8102026a20cc08708310f9603083e487d701841f543e980c20fa210dc05f0435087602f821c827b017409e413b80ba04ea09cc05d0271105e0438416813b020404e4257810a095a20ec0870839094e0428252903f1a0c5ba480b907620aa400c83b10011f5e41d87d68edf20ec3b747f590761fd207ec84701f91ec642387b08d8b20cc36247ef9066202a397c8330e5d1e9e42193b08d7f210c35f478b90861e9a3bfc78b0efd1da63c587688ea31e2c3a8471f8f161c7a3ecc7ef0fb11f3e3f787ce8f6f1fbc3db47a58fde1e9238ec7ef0e39205e41288169007209440147b5904a1ed23d1c8250f451fde41287f68d9f212c3674811909620423fec84b0ff91e263c48822901f1e2440747ed8f121fb23e2c7890f891e4e3c487928fd71fac410480d8fd62032399c7eb0e651af640f86bc8fd3207c3f44773903e1dca393c81f0e4d1b0e42286c28f1f21143c7472d908a1cb235ec84f0d7918ae418862a904f20bc31546ff905a18aa367c8270c5503f637f80fc802b1b3c00a46cb8d960052362c6c500291b0e36180148d7f1afc00a474381be016c3a14d0b867206d41b64d0980be4a0a680c0fb00ba4af23b8c6830ee133e6046923e99ef023491c4cf1811a48ea677c05324590a1e0468286885b023c21640b5811202d2058c089016115de3278576860f194c18343098ca60c22217c08f085d10ce04784328b9b1a142e6422780ce089a136c08d04d90996046826484cf02341334269811a09a2675c08d23ed09ae046826a8d731a0c35c46b58d061ad21a8c68906a11ace34186b28d6f1a0c35b44ff8d0e) (ReplayFast.packedGroup 6 0x1c26f4c2ff096e049c01782110ae61a72379ccef271a03546f28df523de20743798179207a02fc9d183f723b51bce137804d03560354062805f010a02d421b86f31b1243bc1be869f0d6237a48794d8985fe36228f7d38d1bea09bc6f2804d01aa379c876903905fe36240bc80a50336067405f806d274600f41f6869d239e15cc108916180660f42677c1ab01aa017c0428fe519de05147c187a9097a3f7c22f83f71ac933be7f4881d81aa031420089e127450a560969044828711e466a91610286352c72c8f91271a3fd40a28de5052a41220a1d1610e4611e466a82930286006c026804f266220740a28f828a3b001c1f241438a3a4e340a18ded207a05146f2829521e1050e9c681ab01ca074c02f808519de051481c8401028609bc0588437256234fe22f903099df4e340728de519de09bc05680b102f214640cd8d3f21da401c20080bf274534fe17f83351a7e47ae326869c8a3b06fc28e8ceea2c304b4893d0451bfb23947c847239042413223cc0750e4643f423c91728eaf0af45ba447981d601148bb807d07da44cc0318089057a4c3c983826f0e7e02c43e284370eae11e23e1c4bf02791d5e22d846301a60ad48bc47238e4643e48a880e9008a03ac03e823907da455485c875704de02c421b80e909061d6c3e14757839e0aec3ab93291bf308646fbc58722951c8e6fb8723209937de03482928dd3074c022807d00c61ba4137823f015a067405880891bee34fc2274df7875a0ee41dd8df7024e00bc1084df7822607dc01a4df581ca36526f9c12d008a20840e981bf0dd21476137851c8dd303940a14293825a208403a8293018a03ac76d80e50356074c02f80850dd237c69b093971b691ba623084631dba359c770429380ea208409682930dd203940d58edb19ca335402681d300be02146f593610f4e4e5c3dd825104de09c405680b11cee066c0ce84370d3a35447638edf07f611f26f5c45f1da11ba6026823900fa0fb404481ab03a6017c37480e5010a4d843d393970f760944137827101624f2487646e980c6074c22d86e904a209c487684631b3643ca374c0e503a61d1499493070dd2117c6a390e69bd3118c9b087eb0bdd377622d8fe508c6366c7f54dd5818a0dda6e5c0c50a4e1c826ddcdbb06ed1cd626787a88a3b1cd405642939c52074c07282391bd104b641081d3025a03841498dcb052604b441080750a3a03146ea80e103a64e346e081d300be3dac78881b31782021412b9309270a118429f8f6c9bab074c77f80e11b81278629386da937b149c36d806d274600e47b584011edd149e0e987411b691476149812d104201d44f080e103a626f428e81d300be02149c68f11036614fc7b58f6d08c24d843209289272e1fa410b8257026e0cdc293869f06f114760e989bd01c2017c042938d03963c440bc81b301f63dbc6ad93a30db64b2421892b90f4e04ec0b18161260e147419b85851eda0de43588f709ab710047b54cef81c236524f0c82103a604b44de82931dfd26f6070808504e600e44f0441b8a7e1aca149c12d01c2208403a89bd05263e846ad908919de0314852938d1ffa03ec0d981d300be02146ca826f04e241ec17f8d8902f2106c6dacbc104ad106e3a3930925864e140b0846108c60cdc853841b2155356e7d081491bb933be4de8821025a3e840268d5b01c20044677819b033a36541378271016241ec21b869d1aa242646ea90a499df013407081d31b6a02b2149c9bd025a208403a8deb052642243828ddc8527017c9c68ffd01f606cc6f2907b05fe038400880851be2031406390a5052605e467786db259210c43d3813b02c6147423184bd09d6429c85586b10a7533be9d1840121510a4e6c48cef052648ac1bb4df19ab60a5614a819b033a3512474c16111d2095a14ac2ff009e3624057812b052a0a4c6f7c5150d3937ae7d089bd825a208403a80ed01c2017c04281cb0a2606440cb8deb1a76013c4de4d21a64a01c24dec0ed002234847c18fe50d3a26f421b8d21002206cc29f8fe70d3a118422687a71fae1eec4214deb81da072c0c880e103a637a66a38fb09bcb03841388d729bc3194c3268334903b20741388fb09bbf1b3c3af481d81c235cc7d8412d904204b440e4d5d84e6036c0a1481d903a03a406d8f6a903b36541398f6f1aba4ae440e441b8d620dea096c821025a39a420d80e92149369e68793068837369c84480eb008a01f40e990a5028609bc99980b10836376c6eed38d1ff9376e02f808503660c5c684928926c2372622f909e883714640d186990835369e0e982391a8e41ea096c8211b4e04b26ddc2b50d65369e0748da704de4d047f24db1a33e161c8ca4da7a61e1ba68f3858723b104b607680750dd220840968db11cee013c6ca826f016210dc6d58edb1b4e34ec7214da780be02140d9853f1dba118423fc7a708fd26f614a80b0825b01d441089bd1b2a09bc02280ed016210dc9a08dab047201f41f68dd9025a369c6e48dbb1bb6342439f87c50905376e11c832b26620afc6d087570ac61fbe3f785b29b774ccc0cc93411b5608e46dd8db90e2537269998199268237226ecc1d3010a3f946ec805f010a3e0c0d983171a124a249b0845f1fbd37668cf9015036646546ebc5871b33117c5ba49bd847e074c6cc81428dd31ba407480db137a3daa6e9c38307cd))) (q (ReplayFast.packedGroup 6 0x10dc05882910d39340602280f3046e4ccc057828f052233ee6f788e5824604ac08183028eb3155c2e8425586720954799817b01b21d5e0d586f684ab011419c81ab01e608dc03e90b303a2095c7dc87470e4e1e14685862f01fe050412a84d781ce449214dc38307c909560e0817909ae048a096c07521f204b414d82551e651bd62fc80d284ab0a9c0798237039642cc0bc82550dcf0374892425584ea00fc0e8809b0dce1d045e082548bdf177434e429b81e6072c14ac1911f7104b687c904d00ea444c0968f33052a08dc8594295836a0ce404181d104ae4c2488f912500c2037422f9384825b37447dc40bf847601d603a80bf025a41648ad86f5052a3a8c0a48d88852b0a5414d85ef21090a6e69d829a852b43f489981d30106456c14a90850356051c7df901101fe4e448ba917722da161c362c46b16e90a5687e915b01e21d5c808829522da1b14391c02926611b1687e806301061c8c0db91750e2645dc8bc85870d891c8e0e987228eaf020c02f81b3062e34249449173270e45b2391c75722ed1bd60969059226643f405f86f522b51c0607f81408deb1c146c446c78b161b1636393068bdf039c8b94479866e0dea14dc29b1e850a5669a9172825b02fc23c812d20aa44e404185ef052a3a6c0a4875885770e2c1e94295a2720a5484181471ab50a5637a9055052a0aec0db870085773ce482a808300be3eec66f9317228e0fb48a8914b087e1b1214ac0f1008a0a5403e83ed22aa45448a587230b0e0aec10e45ef88f202fc096913920aa17bc84188e51d36017c04180e503561cf48078fbb22a203fc9c8915308c24a6a472d08320aa44e44728d5b17930c5c68048e58356039438392c9259e1c8415c81c104de05e40bd93331e7117be09686f50bdd1d4e10c801307cd17be05f85ef04891c4e15a92168de715442e846e9809a3eea2f7c12d20aa17bc0db81b322a61cd480745ef825a17bc23c80bf20aa45446e3938d2272020c02f900f062e340491287230c811b262e985d08bdf03c405f812d1b3e36745e481970332351411f42bba5721d4c39f87c50576345423e42959b3a367c4729139062e403c5e4819703321c4c11f412d88f2074c6ae847903a6021402f80bf025a3c7482e85ef1bfa0a54072814b028e4c6c72c8ff51f2209bc075804500fa03fc05883ed20de4e4421b907108be41cc0d892b08bdf11e40968f1d00ea17bc36481ad03623fd483993951f211b2607281d3010a4c6c13786c91cb23e446cc86f320e11b260e980e5010a4c6c13786c9266517be09691271e39050e34f86b10bde41da096c479017e04b40a18f4d0dd2051c788938d1dfd1ba66df81ab037e1ba49c68b38828704b423c80bf00ea050c67d8d59029605141f08fc49ab306ac07281d3010a356498d826f1b2a366602680e5015a1b260bc86c89ab337940d580e503a6021402f8fc50e0a4c6c7c18fb104de01940278d591b2b03946e581c69ab3022405681791bba4a7267dceaf19f6051c4104cfb8e0a20866fa8e428dd3039436446c588be4ac21f0d38d20290af60e98085028e36c48ca8d992339050e0a180bf08f204b407586e8828703ac6f940bf80ea050c05f90fd20b244cc7a18083057a42140d580d90d8a3a8c6ca80391f7e4e341f090108d8b3d0c82c908502f603641ec823921810f6613a8d60857b44cc0e9905901063d0c6d68daf10423a8c06b80391f7e4e3480881b301f60f640bc8193032a33ec13782752182014c6f4916722ee0ffc03886db25720af498343d983a6017c0e5853f018a45cc8ba852708c21b6c97e8b7500e21b141ec916c99f700e406b8d58904344cc7a18239243643040bc82751ac20a6e06e9172817f050c23c8821017e039482a81d31b823c7205fc29b017e3ce467d90f3828a356e7dd8d1fa71a403a67dc03902f60dce0d58742817f074c05f80391a3d02fe77f938d1e2205146f28f2b05fe039404181ab1e2203ec67d803d1eba3bfc0a28de51e563dbc1b98179017e356c9d1437380a60dca67dc14500be01b436d92c925721e9c415930707c63d9214dc0e505363ce474d817b047233ec01f90b89a4f10fc04e4cfb8472349c85c429b83a606ac04180e500be0a6c709827304a24c249c287499bd63b6a14dc29b02f6039467d429b8e9203940f4829a9beb4e347144d1f81ca05ec1398d58904311e40a1882120aa3c740e98d5c904311e402f8143010604b479c908301b6208474d8cef0eb3403c3d484cf22a6452c0db875899df020c0d98f390072454468f87a70db633bc0384d4787a6178490a4d29890e377a410c0db0472486c85c81791a5111e6826882121f1050e23c814321fa41647518d3b210a36546a3917287c303ec0e9805f00da1b6c95c87a70d7e0f849834d95828a36267df938d2021351e06f81ab0106351c36d93a3080245da6a3c05f1a6a1e9a69dc8e51f7d34d622f916c828711e40a190f91d36017c0708fbb11ca420c8a8938d201e41540d980830e4605143d386db274633be2009154903b03b40e581971a751c8e22f914a852718140694143828603b4391847900ea0a541498e5920e23e449c68ff5028a1bce40e90748527050c07682950e4611e466a8075052603540e98cef009a4e3437981451a6a40e46a390071b2a09bc6c4819b033a37a4815803d207a0354062840113c2) (q (ReplayFast.packedGroup 6 0x1ada0d0c143017e021402f8075034203bc07a88470e063d5c84891bb00721d24382806d203e3f4436d80ff27221e9c23091bc8e9305ec1ec90d7046a460239ec03907fa10fc0378739a6f60272381c84703a60ce41ed825687bf1b9412ac7c5090106860a180bf00ea09540d081b50e71068603a80bf028609540e981a107b6095c19c873887b7021402f874526124c94994938500da4e8c983803907b63d920d0c075017e050c1ef81a10e0642447e8804d015a05e4042805f03821c94390932526521e9c9d1930707b646d2363c5d70ba110d699393a087bf074c042805f06721d5c12b81790e8a4c249b4932526524e149d093a3260e0f6c873425583a6095480f83390eae095c0bc8745264a4e840369007007210d212ac73d04aa4a4418d918101f60f7c11a90d687bf4a4418d81d3010a017c01d93a10db64b243d386bf02760f7c8da4435a6d23c420d0c26f051a35cc86b4143817e01d40d086c71cb21d247fa8435017a0a9c0e9823720ea1e2482281b120e6050c983858506fa1ac483b4789a092486c0bc83d91a4a3c72395c60d0d6510d60798063054e074c474852708b61cac06980190052022478e843504ea00fc1ec8f9103e205e417481208e93074c43780bd037641cc3a48143854e1cdc39f93090f12095c19b814306f521be0798063054e074c11d905d062e342439b930904a208dc8248d8d04ea022478e47499a120c5c11d905c8d8f0a9c36380f301de03d47098e6902f606ac29392a08d8f1b1c4378e6903561d2472180651b3121be363886f1b6306dc29f8edc90df0a9c36387491c8601946728cd511d2116c0698e29039621bc28981931b5b174c34e4d5d82f60f6411a8e769ab74afc398474983660a9c3a488e88d8f1b1c6ad8d5d1b620f6411b8dad20f536c604882a703a605e40bd8b39008e03fc11b812120f60ba401f82750a4e1cac0f84d5d9ab608ec6ae83d91b61371e6e490a49b8315442ba4db1846e36be8038705219535760bd8db29ab70a9c6ad921b02f20df41ec823700c60a9c6ae80d308b614d447481b721dd356e95f83d90e62356a410c2a706ed1b1e41086c71e4236b60d580631b330a9c6c682a710de0df46cac5d31b2317dc2e746c780c60a9c04480d308b636440d581b7214e1c4c85586c7213d364603182a701123636069845b11d135660d581b31ff9208603182a7104235641be8d5d01a6116c29a88e9036e3db26aec0190052093a6acd21b054e34960cb8d2386ee4cc4084922a91d3074c042805f1be120860e581790e621e047884731854e074c38ac1b30def03ec5e088e8865f018c0428d5c834301d40d080f301de03d472c8ebb1cd2384c423833902f61bda0d0c0bf00ea06848328e590e2a3c746918ff51042074c0bc8f91008e03fc11d82370242417482482e9062600fc13a81f1065e1dcc3984d2386361c5478e843503a609d469247159ab241140d781d3047641741898d230e29362e18d8d089ab3486c0bc82531e3a20861ec8435846e4122129c1911f21093e21a8140834302fc03a8253049e20846ac8ebb034239a26acc3d91ab20f6411b81a120f5356e11b9006904302440e9817902f62ce47349091008e0ce412b874525ae1cbc3408ffd170e08dc090907b05d200fc13a81f0849f4afc6ad8ebb049e20826c4d38d1c85356e1ec8d5903a60ce437c825701f21d14994933106e708ec1b9425384a6356c4238d891d7639a419c86f69b1302fc03a8d8b271a36247e84d8b9b12407c11d8705230136260e9833904ae1d14994823b1a124c1c1898db09ab7356c70992e91c51356e12980bf03a6356c7ab86f9049e03e49988f109ab702fc03a823b243606445dbcbb71fa1356611b90d6976f074c19c82570e8a3f1499483131a11094e03a80bf03a6021402f82531ab6211c5db8ebb1c260ce46ac4bb783a636247ab833904ae1d14994823b176e34226c4c063108e05e40e9808500be3576044933304de094498492c12709356e1298179017e074c042805f24363aec7098339036a356604482570e8a4c2496b93850d02116c7218d4580ca034a1b9c62f1a1109560da81b3203d094e05f807504a6384c160837284a70aa40e9805f04aa094c7b5425582f20952423c1b5035642421b9c179266602b40268e2884ab0b049994253810a3d5c7b88339036a118c56e40bf80ea43e405f82551e66094c7dc904d1d120dcc15380d707b242cc11a9105224a41344238d2e9a77151c2b64483807201b21b9c17902f641fc14ac0f50395094e05f8e8904aa3ccc06b90f9209a444c3ab904d21f202fc74482551e66035c01c806d22260ce406b86db0dca1d043e28253013244a489284010905095603a80ef017e3a248268d8d21f2362c12a907f052a0dcc01d803d2166446c7dc93691a6b35446c847578eae1b6c0368003000a1be23abc33908621d043ab800f04ad0a5606f80ef02f24da47dc90b3009a02b41378d72833303bc9b48dab009e0a340cc85ef0161095614a82549a2b038c8924d01846a42ca3abc339036a058212ac07501de072a0d0c3390ead04b61b185df053d02fe03a90f9025a02fc83f8f3301b241340bd823707b242ca05fc075209a02fc096907f09ae43e412a91131f7206ac6c68d8b1a0205e40ce819b011203cc022807d03420fb46c68d8b224a070c39487c508f6) (ReplayFast.packedGroup 6 0xcbc11d82bd035606dc6ac9395214d0af61f081d3010a4e3439d82bd207a40e46eb903087c342240d582bd07c106860e981a095bb46048ce919508be1cca39dd0a51bb63ff2398c17b07b10cbe0798f9104760cbc5db819f054e02240318fa11bba06ac474432f846e03cc11d8bb7054e0cbc59c84d6865f074c02f8fa103560cba388c07501ea087c398871119aa39646728edb039605e40c881950326384c1ec8e77046a07c4153869d0c263b842318db111d11c4610f8075046e1cec82490750d963c7413a87108e7701d498b83ed008e08dc07a821f052a05e40c8819503260dcc4f082a70e760f648768add049e401a56ec1b311d2118429f90ee8e770a9c29387bb254e3dac682869d0c261cec24049e19eae435c8df8275261e161c8da47319f2201d410f8143052a27845db82a70e61278603a821f02860a540cb8dd9137a0a9c69149bd976e087a437cf5707b2435a26bcfb107b23bfa10fc0bd09ae3a2410f8d5f20fd087e26b8e891a2a02f426b8e8910de44140a4821f201921be89284d71d1201d47dc86e91e6603d40e581791a0200e413a8d768dd303d497446e7810a4ab226bc6e90dce135c83f46e78dd201d47dc86cb0dce3cca374c075017a3ee411d91050dd241fc0a38d2e8f130d841814733810a0ce456e46e980ea03cc7dc823721661b2c7998275039605e46b046cb81e6011c03e823b046e1ba49a081910522239405783b907b7144422740bf8e661b2a05ec0bd017e0f6c74d877381c645423abd28d04310f6e05f80bd07b6420c073915087b702fc1ed8f39017a03748a843db817e367c6ce80bd01aa01d4022823b07b61ba49a0819105220a3467d80ae87b73eec05fc0bd017e035c0718f6b017a02fc07180df01aa0f6c97490a48d030e2c1e743db817a02fc0718fe4827f074c09f40bf817a02fc1ed848d9e3a037483843db81aa3e449748253a08a039c83840bf817a02fc03a825307b6123434087428e93049c28b81a48d0308ec02380d50d02093e07f824e8d0336fc06e8dce891b0f6c24680d525d21a02246d38d09191ba6147819b2665123611d8dd10dd10f6e24683db0e87384c06e8eda87b70f6c153921b0e63144c0d3835d06ed123606a848d0d0220746ad8e428e0f202c3ef84ee891b123435fc6bf1f411ba66d980e71b9d1afe0738fe4891b486c0bc8731032e0a9c6918f82871b14d418e42538d7e0e3405f80bd00ea094c11d848d03a60ce412b874526523424189908901ce467235fc38d00ea02fc05e80d525d21afc0f883731eae03748dd437383a60ce412b874526524e341b946bf8476094e9c682528d0339a40738eda891b424407391ba87b73e8406c8efe871b02fc5db8369828601d2129c1d31d76390c19c868126c6095a0f8c1d31d763abc0d0c339062634720a1c23b1c5102f605f8075017a41540a181a104a644e47dd81f11e7200e403686db25922f2468f43318a660c7630186b283e30c747dd90551b3e367407781f10322066c0ce908306624e8403690b9007a0e348a3433183564c9a18ed05502f207c41ed8f3883e33eec129913920aa367c6ce80ef0dd24da405680af217209bc148828f039e00ec9d086db0dba4b243968bc903e2403c17480ff1bde04a2129c2a720aa3eec9c6900f036603ec1298f39007201b436d84310e0e34c2129cfbb271a403c07d81b3064a0a9c041805f01de08d402690b9039e00ec9d08d3d0db61b7418e8319259210c435f872d027612346988179015a09bc0f881f305da152c6ef41a1828602f482a80bf00ea06848aa914322720c4c0da8fbb04a63ce401c806d0dc21dcc33d833084a70c4c12990b9051a4da49a0817921061d0c0e080051a2e1c920d0c0bd017e050c03a81a106d23ce2383c17907b705ec14a908286d300e403686db257208d485c9155039e37e20d0d14303424152129c1cf27424a3410b41a181de02240da93fb201e0194041805f046a42e48aa81cf27421b6c95c87a70432116c2c291570552034a0a1c0bd017e01d474d823b20aa2d8c0a141999a4a072a0a1ce9b22aa08dc85c81cf2272403c18b8bc90e0e4a246fb821a817b02fc03a8143034202f40cc8f1d00720a9c4f0806c833303bc05e8d4b00220da436d93a100da412401e936920d234d47c840bd87b6094c15380110e9202f429386db27461d5c008840107ee439c6f681988eaf43b46f38198817b03bc04481b7035602f46ac90a700ca1c4c85590a5213e162c1fb86cd260d1d2615389e127411cee2318f7084a7094c1edc2a71379094e12986db06d3074c3a08257066e2082129d3a100da4e8c01b803d04a603bc15383db26d20a3405885190e0a066c008836923a237b41c64369811210041b48dce8e0b3fa4241c4011fc90f6e0778089054e36bc1b4c0651b19094e11a90f1080243b20d0c143017e01d40d0906504a60f6c24183690db5120e2418f1c87b7050c0d08075017e094c8328f1d0072074c1ed806d04a21b6c13a92b920923424189823520b9094e8328705035e41141b486db27424124129936886d3074c95c87411a120da412b4705a0ca1c1482280ef03a61d2482e83131a121cdc39d928926121c9c3718251038201b41378179006e02b23a4c749264e4e8411a90488e9303bc0bc9369209235cc13780ad009a3e42382c0ef04a6072a381c6730a66))))) (q (q (q (ReplayFast.packedGroup 6 0x262c4a185a50add37b66ec80d3011648aa49dc93b12620e844a9493b87460e7449d4deb887610e477d4d338c7a0b746994b818a8e15345c04de981da3c026f3c039087602726f2c27301364dac9ba4ddd836603ec0b04ddba77211f26ecc08d055a034a6ebc5d70b99374628681a69b9f392c2db8e429b9701749514dc980ae00d26e3c1d104ea4dd2699c37706f20ad469946df814e0a7215cc2b90dbe4dd26dfc1d104e209426d9c46d0b060f9a6d8c107028136be1a582ad06ed36761a58cf09b33135426d83ce85230a446c7c0ef0161363634c86970346362e29f84fe9b13151c2b54d77890e12a26b9c7fd0fe13586287869c9abf126427f412b820205ba092c12b003604926aec2ad06f9356e296842e9ab315a43fa881499f7176c30e43d799f611121e6c3cd003e0f5a6a5c389079d34fe31c85769a7b1da41754d35884e04fa698c2dd245534be3e487f30ad218942534d25892612ea691c20b0611347e3e584ae9a3b1f2c253474b90221d2a68bd26326b9345612f83549a1715442e54d058a16109c27e4d018a1a33ba67dc8110f5d33be0b584fe99cb155401a4cd18f9612a23c7c78f0f792f2608d84ba976f15542a98034970f124c27e42cb85860b2a5b1c35b0d392b7635c89e18c0a180c4dec54312fb072406949758e3e25d40bf48e9823a0c22437c6f90a85211e31885ca903b1ed43f0478185a60cfa3b9c1d704cd1d1e04380850e8918be41c8814857b1abc1a8421f857a18bc10f91128e8b15242df473b891213d2398c2ad06960dfa382c05f0f3a4bdc94492fd0016086237cc08901da034a37bc50b0a051bce02880ae8dd3103c9e2838924151b2e37481b30d951ba63748ff30376419a374c1b9036a06f47fb46cb836e06d481146bf870e0fe42f7c3e70f3201c2293c05d097e20c4913813c89af00f407083ff00e112362ab85ca86db4d843c3836c87b3144c0d443739ee2162c7b24369808a02ba15ec62f203d094e0839330843f0c6c18b918083e3126427e4199820e05ba0bbc3150271050e08682dd02dd04fe24c85070a5613f205ec101030a05ba05cc5d50de501d603a80bd017243e409f8e9b028643cc8414143827e3a6c3b98fbb1a3e04fc74d90551f761ba402f8cee827f03cc11b90b9039e04fc841823b2272051c8078fbb01fe011c9c8807d22a645541f6840712fa451c8a580430ace161c1c183e70f2e1e74396928903ea0c9c10d413f846e42e40e780f320aa08ec89c8fbb008e1b2c79c803f22aa04fc127900e827f020c02f80fb062e337c8a3914b0b0e0e0c0bb821a817301d409f80b901be038c06b90a51ed6379c0088fe526820a4414785410d3902e609f814304a6050c09f80b9271a1afa0a1c13f00ea050c0cc8e590d9612320ccc13f01aa050c0e58191017203fc0a084db262e1d0a0a1cf91027e01d405c8fe501ba050c06a8eff054e06620a1c9bd027e035403a83d906d102e609f80bd00ea02e40738edb207208ec0a3919c817304fc06a821f03a6017c0428075028602e47348ffd057a08dc02380fb211241ec03e8317080e342484f90990e6e0e0c02186c28173050c09f80b901aa087c0e9807509ae07c415381cb02f2064437b837289af03541ecc23b1db603749748e1282873e8409f80b901aa087c0e9807502862edc1538f83039605e437b4373a072037478841f183e208dc14a819106e6278215ec23b1cd104fe05e82bd027e0f648228f91028a1be21ecc13f057a087c05e83d900e90f862af8cd087b30f841ec84d7271a0a9c6ac8527028a17bc4744527854e1cc447444d787b24e541f08d590f020a9c6e381451ace149a1f0c3d9271a135c42383e089af42440a2901e87c3074c02f83390e66095c3a387851a160c6c69f903887b3017c0e983d9010a1c1441087a9066e095c98484cf07c206ac26b93848e0b211c7e887050e651cc68528461214d1c1622d83d900ca3f9426b84631fd64e441548029277a2e1a26bc4d71fc90f667c181451f4104fe15e80bd00ea04fc7c883d920ba052437cd38d1fe90f6607a81cb02f2064411a8f1d07b241220d0cd8f098904fe03a80bd043e0af409f81d303420a9c37c938d0e091c56309869c8e0b14fc2f7903b036e23a237cc0f5039605e4153871483431be40d0918102924e3480f41a183a6017c0da81a115b91be607a81cb02f2064439881d30df203ec9c68f1107b208d48034527a072118c81f413f81ea04fc3a282a706fa1cec77f80390a4e1b6c38280708e771cec15380891a8a116c29a8781036e3f9a3c0c2a711d11cee39d8f828e8b04fc5db473b82923f1209fc0f5027e072c289873b034e0d74410473b827e0a9c40e8f8303663f9429f88e909af11847f3413f827e135a398c23510dd1c4634c861489af03d40e58179046a135a09fc0f51fa2074c19c82570e8a072c9948d8b027e1e022f7d03908c240ea15ec21f017a01d438882bd1cd238a42f78e588d8b145c34e45ef8bde3abc0a38d888bdf3b6c2f780ef0e6117be36281ab0bde1cc66ae8e128bdf339466a81d300be02146f593852612094413780ad016206740cd85ee8d8b01340298e130e6239da1f0d0a9213e429c2c3832f836e1b1215ec075043e074c04280bd065e08ec15e904520e2417483a81471fea03fc83793910b0e117c83981b116e90af603a80bd043e) (ReplayFast.packedGroup 6 0x47e47654867a51a004421a886707da14f443a83ef177933b666b92b2977b018c5de8cd71d99339e2e9826699af12dc96a4bbd80c62ef40318ced19ae3b3266acce719a9335e25b8f7b0d3921d69468011086a219c438c0631dc921a676d843d1c29219e1f68063004e005c1fa83f11d92335c8fc443580224a341f68063004e005c6698ed3086a0fec8fc8ec4886b00440318ed680234a34032801107fa0ffc1f9843509aa138c8ef90330a7e42840a2887110ce196c33e88350fa6130424588690a5e21d221ac3f307fa0e540328023002e4ab48ef90330a7e049c09190a105fe05e406f8145035a10d487452d987f2468a969c3f725a50046946801110b54b56013801707a617841e751f9896e47e2950c027002e47e61e983cf0bc24aca008c01107da009c0118017254212dc1e983cf024e048c32785e123f14a8603292d507ee472c814853f25414b568e9902d0a7e051484d52d388024662946c063251a389c7f092cd88023f8a946d28d25970fdc963c3f91fd94a36031928ca58319f43678834a51b4a3471552bf87e23b2295ec54f0aed4ace0118017024e048c957c65323f1239e04188e690eb1aec43a459f8b3e18e42cd5043835a410a956d19725530fcc8c752a3801a0faa8acd13704e64562950c145212d41d63279074a53f109c2e5529d8bca02ac22c529b804e005c2ee85db07a148be338922ea533033c0139290a52f0e1c20b4df9836637e270ece1f1bfe05ec70e52958fe64a4e0f6856ea52317742e9842ea51f4a04756528d80c638bc1fa8e26a15319a424390a9095517be00980050bdd48e61ae9238a50f176c2ba52838a8e15a2932c48724c94a061fb83fd231548ee0328063247504be099812f255549fe36d92b507c949ee031927923c6100476a527987ee0fd47735277a4f64e82936cddf05d5492669e8d88a4773ddc91d8e23247f051c70d523b80ca3ddc0318e1e9ef7008c00b812306c2049a7bbcf77029605147bd4f779f3605247bb52398a1a05ac0d152378ec20bb2917c0670bfa167a916c3590d3947e61b091f8a44f143434e486b9aee21867f5935c8e5b21ac43083dd10cd16c62a7859c83eb073c3cb879d0e5a4a2440681f504360ca42d8470f82921c3a366c6cd0431488e1ad8350a42f073c10c4d2188f634843df5213808a03ac03e520f8c12155c2cb4717818e0314358861082c30e24216409b867209cc04d81610006003c6f2409b8e2e4b0c9cb86ed108a001404d5207815a02c4902c35d23f1480e2768164827b06cc07d813ca3ef01740dd9360a3df03b40c380aca3b7126c8dec3910c9546ee23985c3072210ba8dac97d2265464e40b85b8a2f3205c3f051778dd248528bac8110ebd45ce0a9833ca2db102c2dc45658ebe1da436788410aca19f2873c09921cd459e2fe91578ce21aca8a9c3a1095e1f343e887f70ed215b4177c62705dd450e1d086238a9215a2310c6210c464922899c5130a8544a624c84d2a24f0e7c2d48568a24b1a6434b81a503460134058511b8a9e15d288ac7b70ff1352e2bb857500ae352a6acc5491ab216e2889c2e1022e0c2287ec54921e71fc4878c8110b7143be1b185e501560a72876c3b1078600d2873c18324be12b286bc05101691d66047808d0eb13ad68c98eb507e6466a859c5490ad634f669e87fa8417022404685e304160a7a855c315216142a63e387d30985351e0478089005a00646a384508ee319c43b850a78b4a15a2852c66f0e193c4e047808b0a1a1402787d0a51e2610e478750a5887610f481650998cda1c32848d18520460c5c88a508f8bce1ae26c8c5d31b2142262089138a10b0e8c83fc82720f71f3c25350778f9e209a83ac5db0d3941ce28c8454a0e317d430b4f998a0e3e62831c5110bba418a837c56b20d31fdc3b2506785a20bb22f8c4690be141967ac827521b1418e047808908a941762a4856a9f33023c045852f0a013e2e0468f8b20ba05ec7cc505d811202347795059849616ea826c41109dd4126047808b0a123f9a7bacf751dd205ec7bb50458cd20c8281ec7cf1aed407e33481370986404692684a8a00f092c20890072285403612584112171401e807831b21f13ff62a4824b1fef10442df4ff5891249227f9c2ed1fd71da43e84749811200a400c808b0e92067a7dfc089011a3efa7f3c4930a053f4624591f09f7f177c14e4fb984960cfc2dd877b902e1dea7d8c7f70ad13e2e046808b1f153e8640b85ba9f1b00e435fc4650d7d3e0e047808b093214dc2824d91811e02346c84eaf9f1a3abc7ce4f218dae2102770c5f70c313abe0bd8ef89cd319cc35b4e4b80a202c230fc61f0c4a13020f1c1e303ca192a6fec64b03ca48aa6bdc465070e0fac6bd841c9bf303ec6e54df7a11e05ec8314df5837a4bf26f9c439087e3d5a141c0ef050602c26e6c34b02dd34ce151827f03ae09924bfc04900f920be4178d331b9a25fa6f8c6bb183d34ce299897f86fa0a9c30d482f8396135469c85131b2e254c26d882e92a71264677482f856a0df46cb84dd066a34cc0e58361252e34e419b851312a620bc48289e092a74a5c1b085130ca61a7415a837d0ce6365c69c86030bee17f42ed85df0bba184c6f6802500c60194033893b04ce0904269922b03d212140a9890f094e1f343e387f724a625fc8f88953131715242b6497f92fe)) (q (ReplayFast.packedGroup 6 0xaac675459b8bbe174c2ee84d70b36031c05980b11136007c219459b8bbe174c2ee84d7081e10bc44d801f0169135e2cd8945016102de2e980b686e7013c10840b78f6e020c04080870e9e3c740428f3909ae3db444385df0bb633dc79980b701a2099c13481d706963cac7ab87571ee21ae41b94757810e02042ff8f6f0f5a24721b9c6a7130e07b445040b78f6e1d3c05b80810f6e0214043874f1e72177c2ed8887018a099c0eb8756816f02040438f6b016e3d9205dc267055e0a8c30d40b7810202140438f390bbe33dc7998087010202dc709806301760dcc4c0c59f123902ee0408087010a3ce403f9052816f02dc05d808701020fdc2f785871edd259e207842f0926224e1c484ba8e9f221c26b85df0f6e224c21b86970e9e259c040808501063c6477981850a85259e041808119ee2574068847304ce09a401981e5086605ac27f8f171e3e3c6c31d88c292bb103c2178033071e33bc135474f8e9e1edc04080851e76259c79b895d1c12011c77949678f6e020404280831e323bcc080812092c308ec30d495d816e00041fb8071016e02ec1ef4945803a007c3a8c26701a210ba3a7c8870bbe33dc3a78945055e1d424a2ccf7112610dc1338033085e11cc3a8c5db010e02142cf891d0ea2251245dc6970d661ae431d881b869613fa3a8c81b0ea222ea4a2c54d0b7d24f62c585ee8f6f221c26b87b7127a1a5c0768542927b177c44984370162013404380851f7610dc058804f008a007467b895c916705ac28047b7910e135c44984370d2e22cc06380eb081e10bc019801f07120e3c27f85df0b3602d40c684bb110e224c21b80b50bb608443db48b3912610dc34b85df1c9602cc058801d003e011402788b3086610bc06882670f6d226e34c8697112b05ac445c4ff0c9248aa3dbc8930d2e020c04285db0f6e222c82381870a85222e204888b127a0e744b0488b83da22523dbc083010e0204042844520a21ebc3dc816b0eea1d44475888a8e9f224c0438081010a226c2ed898103da09ec3a787b7088a0e8c1cf896709c22512475c083010a1e02459c01f009a3494219459b818a031c1338033085d135e4438893086e020c0438081010a177c47584d720aa3ce42cd804f016a06347dd459b810a021c85c85db0bbe22ca26bc8eb110e177c67b84d7018a099c0eb82cd0bb6021c040859b0eaf22cc795459b81d6090226bc8870bbe33dc47585db0016021c040904f1e66166c7a1931103ae08441338f6f0092015c1578e131eba3dc426b85850ead166e040808719ee3ccc30982a31ede3dc4133858503ca166c48e531180fe0904031861b20af11d4829c2af01a522ce459888ea09f33dc449843701620074022804f12bb099c151824091d7221c44985df086e1a6405b8001010602040428471085e103c019801f07120e4427d88eb1e32414482980b1052203ac82b904f1ca20fbc4aad3d900e123ae041808119ee09ac13380c5055a0abc05883511e3e3c6c78b863d1187162c2d0891c9137177c44d48958746225245dc081010a223c4578916916707b448b488b81020214475888b115f07b413d48ad82d64bd2449c5db112617744aa48938bba177c04080851126174c0f6895d04f61d2c3a348878ba6230c2ed88bb0e8e20643db80870102177445784450bbe221c042881b0ea222b42b3827a915b176c45d85d311861d1c40a87f50a9217744578569073e22b41d184e111654c3e1ac834ea61b0d441ab835b19f136a60768da8a617191c2ce53058aa217542bb46cd81c217be2f786cca023121c8089300a6070e8c4c55301890e131297fc3f719ad4be6915827f10593256570832d13cd31d664a83a318e90da60758368a41b011c90652f5892613fa979c55b00694bc61c28439082d33de0ee8cf6a5db010c1fd8567075121d6289836310e94bae0ea8226a5d3097c14c4fbd9f7a388c11b8fa8a5cf014405652e5810603ec0d992aaa5c7162c10c52e18a3206a2397c6eb0e5e07ca96fc51509754b762999166a5b31224253456f83d215ba96ac4fb02e10a1e1a182869e6702040438f32a5a70fcc8ea4cd799ae0ff41ff91e09cd708d42bb4e678a1611526c1c1ad1b0521c606181ca886b399473583ef1ccd004621a801100c621c47628ed307f63b5a438c06310e247e4766487187e20fbc43852cb87f63b4a963c1bf0a36150a95fc6750b394a861f78e44a3f30fd495f4e8f9d0e3a141f88e8e886b47e41ff83fd086a478294dc277013d47e621a801119af472420091cc92d7176c88d443587f20fdc1f991d5002300441f68027002e47e49508435079e12dc965806307da009c00b83cf096e0f4403380651c36388471784bf0b0e4a6c6cc84e312d6153c2bb8207066910d68fc83ed004e008c00b92c7096e335c1e9812705fe10d42bb52cd8f9212aa21ac63f08694b1e95092cd258e018c71552cda542018c1fb83f51c5d4a869508fe100c64b3471352b38312072a956c1cf042d4a860318cd307da12dc950528d8fa21da417951f980c647e425b8e231f860fdc7e351f980c647e494692d91d614a368fc83ed00c60fdc711806319724a828fcd19700c64b4c7564ced81c21e9c6e586db000601b266cc1d316e92ef6834856e90eb177c34e486786ee3ae221ac4b719d90046008928d07da018c0138017086a219c66c8ee307de) (q (ReplayFast.packedGroup 6 0x29bc53481ed07464c0c3fc84dd0f9e48cc532531f912a47f27d5c1ed05a234f61948d3d260531ee168832905d52256286835d112925169bb84f7128a2bbc0bc840b263e31ec5498099182a0e8c283938898f713dc5438c6f18f6141c7d551bd871e46f24a2d37712893ece95e8d1f8b3e08a430d49458a0e13dc4a2938f2716102c9bf81791f66026468f9389073a4e5660b84e717a93ece5f28fab83da4d3c27b868917d6206c8f5842f0066007c1c78129042213fc7d983450d4a3eaa9c7c5072716102c27b894526fe05e49a7938f0132347c9c48cc9073a139c626538f98fa31cc0f6881b085e00cc00f8389025208447d683a109ce30ca9c5c50709ee2514205937f150e05e49c58a8f07464e3a9bcd37905d94e3e9a784f70d122a5440d91eb085e007c1c78389025213fc7ed83450d4a3f329c5c4f7152d4e2622287b30f721f2c38f84ad270f0604242815309fd4dfe35d937da6f62fb404c8c191a3f07b41d18d1ea6f71aec54b5379a3f21d9a4a2c94526ef4c3440d842ea6e715342f485b8928b141c27b868908164cbc8f58aeb0a922b8c1d18a71013211143d788110b72179c38847518132111226bc751128a135c1ae816b024e069a9b5c4ff26cf18cc34e53578ed20bc29a8c2d105e1407e53b8b29160e02641d183d70e8921c627b886f903610bc019935104cd206e23986148ea300bc018875089ef0d6c344808f10e2407c40d886f23d613dc1a99357240e10bc01382cb0c394d5e9b3837c90df0d6c438901f10364d9c344935710de33429abc35b10e2407c40d93670d124d5c4379320a6af0d6c80f93670d1221bc1ad932f26ae193c9b5536fa3fa294a9b5d36f17d64dac60b536f8d762fb460c936b87464dac9b1d3030ff71fe43fd87690f9e4d8c178536b83d20b2414c486f811e141c827842f004e0b2c437829ca6cf031406882c3085e0a7400f80aea6cb17a457653638c5212b29afc5e70c2947e63e784ae9a3f4c0c88a84449037347c8fc881b19a1347e68f91f98c9a4d5a68fcd1f0c9e4d5a68fcd1f10370d6c344850726ae47e4319881a9a3f4c84124887108164d645f58d1f182d4d6635d8bed1832347e3a283a31a3e20527d3c5e706ce1ae21b4c36905413e567ca8fa702f63c1a9abc50716c54d3e250816d09fd4d26164861ca66f0e8c919501f8a1a05ac80f487186b6142c12c889508911b7e2398610889309641ad844904b21b7c5b186350a860d5499b81ca8893112443846df84b2023c210850b0dbd4d1e1d0920290e30b2414e46df86b6150c5b18635069e21c416586df056a186236fc2cb0dbe034a5b1c68916c54d1634186730c954d0e1648618a67f0a0430c5339822a00d28f2c5e923c9224e04780350242224a99bc171018e00c49e24bc98a2a0f1c5e45335902a1fd4311425d924a233c78f88f484b3097412c5319a6321852980cc111ecb1aec60745bd8fc60cfa12cd3010b7a0d6c34482590a2247ac668cf6517f516f61ad86890492102c12c851123d61a74327932119a21aec2de8c0e99a3304460c848919a21d122dec48909521f343e3881724a616f435084ee84b30d6c34482590c5a47ca12cc35b04b21a2498a831d0d6e4f141a3838f07220e243258ded0d26029c22c532f9e362bc2996c02f006209b406893c4a65700c400f8126a63b0ca45a65315804e4c5298dc49b00694c6623993c50712230a98ac0cf27894c461658618a6034c0430a530f8f9e1fe2980c473055e4c022d0c6710b414c361c883890ae94c06136803327894946168854d24a14bc641b87610f920bb431484a8a5d3153c94d529d840615f2668ccd11029479628f91e4a53719b42cb51e587ba479275ac5e91d69498e1c780310cde495699884d2a40f19ac18e520389121cec92a84a6a09f413c18e51fd8d7629528fcc6b7209f18b434e442588e6186212ec42504b93cce15691b4884b109428591f8884b023c212842123fa02ac1b18169240609b482782a31e651e063c0926326a9480e01281d705960a828fec50b02d647e68fe84fea0a70f742c65051901620542df5047874248ca12ec25d0a1613fc28586870c66411c34e504f84da033401a50478502187280fc4ff0c661a1c5b14f438652419a163c3bb081109762108f430a160d6c12e816d084a023c2a181cb0186029c1635011901620527ddc1cb0a853d0e7a1816f005e008c1368cfd269d3dc616489868eff1dfc19f4f6d86522d427b5d28d095d3d9635d8bf89ebb1aec60c4f5783ba0aac1364f43818a09b4017816e9e7719ac35b42c7858e00d2799c20105410b1e22c8057058e0a8278fc329002134762438d1d10293c76327869c9e371aec5794d2181c634826d0c689240d1b9e0da86e68e6706d439940ff81fe368278bc65b2021379606d8de49beb03a415f4d5380be37d2293c1bb0a4d3536323930c9a93196c9804d478bb24ba26a1c03f253535061fc91f89a4f14446a34d0b836e480a67cc0dd1a4d33be15393ec99d7121c80f4177837205da4c3c5dd0c391cf606e873c9077039c41d483388ca20ca418c061106122ce28688b2915b1424456495388ba4bc2461c5192539228628689529047035c41148878106021c6a68d49010a350c9bf8d4127ba354c31f863711851ede16e930e8f5b17546854287855a0a1a105c35f04151d5e2e28cf88e9f) (ReplayFast.packedGroup 6 0x25746398a5f12ea05fc344851109ae305c54a81ed12e5135e26b854298e705e40bf844918b7103c554c2c9084929be6398ca9198631341ee839d1fa9297e4ba817f0cf2297c5379301091214442a181bf09521f4438f81830122206c3744a6f8d76102c219930d26f9297e0bc817f08160d6c224840f08660344212803107220e241a0824904fe15ec9ac4a3584ce0d3a26bc511103647ac9e284d70dd128c60b8922a92eb05e40bf868912ba112499787b990361ee24aec17f1036103a44dc62d0c62165a400d3770dbd1ee69e286e90a22150c8f584d7803e36a21a0c17106fa0d4a0bfc3410d221a5c2ef85db0bba05fc26b936322ce2b945fc87b395122fcc5fa8b4703da168c16883292491135e0bf83410bba176c2cd85df09ae1ecc5548c9b18b6297c64780990d76326427383cd187a04941cf8efa8f670d042ef85dd09ae05fc52387b3068205fc20587b90a9220040f6889b013244541cf894599a222ee2738bce913717745ef48018bbe2a223dcc5db17e51ece1a085df0bba135c0bf85db0b36102c5398aff162228d458a8b0f0132152435d8b1309ce0f3457b839f088a3d843d786a121e105fe1a085dd0bb6177c205817f11161ecc7938a508f670d042ef85dd02fe222c34b869126c6176c3d988010f72294c7d58a4c91171a5c44d895d08e622ea3dcd299011e177c3dc8a3090034a640478a330f731a5c44d89e111751ece0bf83410d2e1a442ee936322ce4d3c2ed85df08161ee440087b3182e29bc79647b38f66152453789449003200424c867324a91ee68b385dd0bb6177c34c869726e621c45838b29203e02641d18249088a222c3dc815312e94dce4388a76a6c71a243358f3b240e1acc21791bb071e13fc1a4864a998f09243a2417f868217742ef840b09ae05fc52885dd0d2e4d8c6638a6f17d1331e2ee85db0d2e31bc66380990d764e24662839d09ce31229b1c5df152505fe0bf9373271e4e540f683a326c54e561a085df0bba135c2ed8a4d271e4dcc1a085db0d2e102c04c9389073a4e6c35d9394901b20343ce539b8682176c60c538f82fe4dcc1a085dd0bb64e6c5f281ed271e0e849cf86bb17d54e7e2ee939d89ce2f329cdc5dd17d94e3e3fd898aa6e74dcc9c783a30a920d042ef85dd09ae102c9cd86bb0bba176c2ef8a9509ce0f3409284af1fb61f343509192a7370d042ef8a96a71f0d042ef85dd150d4dce1a085df0bb62a3a853c5490bbe2a4454a937309ce205454287f5214d47e68fc87f882ff0d042ef85dd09ae28cc20583410d2e1a642ed938f15d64e6c1d18099088a1ebc3dc88110e3e1d14124888b02a605fc0df86970a854e6e2ee8ae2a71f0d042ef8a7089af1a5c26b889a9a5318ec35b4801952a2a4453c8a8b1e8619742a682d11a5116460f483951ed50c665768acb15ce2b842a68667090e0f742dc88150fae200440584c5063216421a0d38f06814e662a6939385a2199c367538f8a1643cc9b2538b859a1872829c54d0bd2414a9c3c6270b7133962be8577079233929c0c2d105d54dfe83482f2a6ef4e0430e536ba72618729b2c5431f7603d430e531f859a034a879c68906ba05ac9b549738a8606fc4b984af09520e842438bdb09b630124b9c7cd0fa21fdc38f897313153fce1798f6b0ece0e5438e84590122060a40cc71d103129167f98d7692e7060c1ca809108b12256166897290df4d9457944f78b52450a1a2c66b0d650d0627b834526ee0d044378bf708162fcc5448b4703da0b44792876505d60c9419487db17f121be9bb8ae5068313dc1a2886f06822254528886f08164c7c5268a53146229142a4866b03da1acc98185e721e54c7e5268a311f5729147d58a38912b28cc437c6890a1a0d7444a904f12b90d061a2916709ee102c1a0886f17d22a4c60a8c1b074607b404c8547222b111488a856c9e4f30545f48a930a0e29be1d18099271121be27b83450682102c537886f1e4e3cb62a48beb168a2a1c33582d103da1acc17885e723261d92793c3a31e4a1f342574f258a92205c792486f88160d1427b834114de2f94547809902f2023c60b886f10363cec21783750066009c018801f01a6084405a81291dde3bcc13882cd1de929d619287da94df459c28387b30a9225141d1938901322a4453c85a31e8641a4311494597ce2d1454385a31e8607b483747b3969a2a3c5f28c1305a219747a180990a9a1d7c3b386cf0e3a4e1a1a0d16708160d045828a75164e2cac1d180990a8e11143d987f50f9615a42d185a5165e2bec26f923316310d068b3840b10e225142a48a6f07460d0404c84450f5e2044792d35f0b710d06344834114ed29be3448341160d25163448b290683193440d866b1e7610bc283838f072247ac1a0864a90e32b8c5758a7115da02641d185a3088a4454311434590e222544a28a4726ee2514572834514dd324e02780b4868b21c444a84f70d123344544881b17be2fcc283842f013207b48f58033003e0e3c05a821109fe3cb41a286a51e4929be4a284f710e22994572889518be32745568c93013207b46498c5f103610bc019801f071202d41088f2714d30e7c2738c3e94cb19e4668494590e222544a28a5126ee13dc4388895128a28cc98f8a31081629145328a4d0a9207b41d1881b260610bc3f88033003e0e24408821121c21a842dc4a65948a)))) (q (q (ReplayFast.packedGroup 6 0x36863448da0a73f179c28d8344a737042c0a0539589364d129c7c471081d3fce1ae82dd214e00d47f980cd06fa1eda9c4c119041e0c229bfc12723e94df68fa8051034d4dce28d85b90bce0d124a1c01112854d9631e870c9abb48ac6ae8350a6c709d4222535986fa492a9a3c471085d4c661ce9232a62b0314892530d8bce1aca94cc6030c294a560eb8f1ea4d7176c95e52638c7a1ad2928c5db0af9481641b867ca3eb068c0d380ed016147be24491f0a3cb007401983cea3972f4c1ce8be2a1e308242be50e5992a2f6a870cf2d138522ae00888aa84c3022c0108fba83cf00940f3826101a53fce7f98faca14f022c0158b8c9e5b3c94796417f82fe113a83dc6571717197432c8b8aa09f103c23884730689407e32e865b15a1271609b89c49fe703341334fbb86a20d4c0468faa892312449a24fad86ba3eac01a816782ce2e327d5c2e305ca00d27b0c08b0112069a799c65d0cb62d22796cf2d16a52886510841114193cb619389f69e4b0ca419689ca9e3f0a8c1334da1869e1d5c32548db91b63c7c4a64d2f8c520bb265fc5db23d532ce9998408995f1d843ea4ca5871210ca63cd295106d224e2ef8b628f730b1411e444982fe1944344808f0f724c5428785430892103c21980d1006600c400f838f0712224c25d835d030a1a742ef8b8d24960df431e831c98df00c400f812098b7013407780ac971b48ac1a882ad04cd112628a85dd0ca2297c5b184489663191c1a744498a2a17742a184491b412c9e8fa867c954f15540fc8576953f2fb404c8a968f7305fc45684930a124d3c3dc85dd26c925169bf898a8f7311242178033004e007c4494449818e3eea18cc5090926015c02984ba84b3176c986417f82fe0c645fb417f8892251412c817f0bba1a243dc4449928a177412c864d08922d8a4b9c5db0c2925160bf840f04b2481c219839108e64a6c18c9263128a2fc45fd8bf523ca2fba40dc48b154d096618c817f10362a7c5fc897306322d1c168916717ea1534194817f17e6168c59382590f652c9e32e8bf1081e0c743398bef1643122c9604afb906a19f254fc31919a129be1be834e94a30b24150481b95ca0c660bf8973063205fc98a808f10363cec903837514de103a40dc81b063205fc3448a9f0bba09642888543037e3684827835d15de30845498c1514a23db40f68ff2953f206c18c916702fe103c18e86550ce62a7c5778afb1eda2a4c60a8c1b181a2d440f6854709120b449364afb995e332c5c68cc518f2121c2a38ac385a2421240dc31902fe2b0c4b9881a958705fc3449207081e177412c87b8903705fc18c881b0bba144412c8f24957721c43114ab7890e2a961d0914310e341ec3fc481b82fe0c648b3840b081e10cc0688473063a00cc00f83891a6e18f432a8aa50422099c438881b0d3248ac0a98ab715862aec6074ac38e76480c3ef83a30f9635dc5f04abb98162a345f185a303da0e8c8714ab7982630245a6848924a21cea518c69b0a2628c2559c4891553121c6504871863a18f443886992456054c5594871a2ce1a245548d2f10e228ca559caeb15d20d045714aa986ba144c8274aa582fe2a7e20785df155125ce2ed897294df034c2ee938a8b371a6c22c44d78a3249aa12cc5dd02fe4c54344808f06b6112412c904f05950d061d19202863305fc26b86970d32177c2cd85db0bba103c2198473006600c400f83910712084479684e725361374093831906822a7c537895d1f5a07b455d8ab30a3e3f6a537ccb318de329465f8c49073a29ba54fcb21164e2cac58c8afb12ba29be28f83dd23950d06219801f006608441a08b30863305fc26b85dd0866007c018840f1e5a049c34b84e709ba0e44239929b0bbe00cc2ed82110712166c34c8319068229bc54f81ed18b62f8c5f08be723ca2f3254fc5dd08660e442078473253619e42ef840b150e0e8c8534a6f82fe135c34b86990bbe166c2ed85dd0866007c0198211081e3cb427384dd0062049c18c8341072211cc94d8bff17aa304c8f28c08868310cc1c8840f08e64a6c068803304ce0e24018840b153e29bc0f68aa502a6069c1a04aa5954a0e8c7d64aa598d64d1c6194a9f95862a9455b8ac7153e0e8c1ee8fd486331774207843309ba0e44239929b09ce102c43783189e5b135c0bf85dd0d2e177c2198033003e176c10883890062166c34c8f2d265e1aec60b8beb152a0e8c0f681271f593cb620780d1086600cc133801f0062102c60c83412602049c0d3815324060e8c5f64f278fd61e7262dc3a321ca1a8487044d782fe135c34487b902fe135c3268b630892316a4aec3a3074230ba26bd32102fe1a2426b864d12ba14445b187b89ad712241d084a694bf1a2490244498a32112226bc17f12e6135c0bf8a5f1ad61444792c543103636826b5c4330066007c1c48211265e3c943448a53152a2fac6b58c169e4b1aec344936f152e2fb460c8d6b86ba144c1d181ed1ad61a7252fc4d702fe102c980848926de4c647928beb14be305a792c6bb1832297c5f64da1a62a023c9e286e9003e03b46d48da123de02b431a922b1e660d42697cb2916462c1c2448a5e991f054c124922a98e70e8c6974a5f87463c943e684a684b3112412c90ee92eb00cc13344d798e6135c0bf868926421ee640d87b9081d135e0bf84d712e74c3440d93c489af) (q (ReplayFast.packedGroup 6 0x2940bf84dd09b620741ae8a75103a0d7485385331a6e19cc4bb8489198e24c24bbc51312ee278253aca75260125a605284dd06ba429c4b48cd0955b4d8c4c5496992d2286e28988a18a66278469b481d8a5622820bfc0a509ba05fc9908a9502fe508466885dd0d124abc980932f03da136c36883a117b51b4640e92d882ff0d7485385330ce61374492942e814b05fc05286d106ba3344a10930114ea4c824cbc35d0a2605ac9d88b8c89e70e7c27946d18da24fa40b5815309ce30344cb895d25b21f1c9298c03091613c428f8c22932f286c64d46d1a7d205ac1ae86d110e22ab49f4815306ba122c4cb851f14d2331c27887df0f964b641d0939c94d3122c49d8ae4932f122c9f4815306ba265c4b2ccc717d921c65fe854910e22fc4243866117c62d2c5618ae890e331ac55f8c8b164a0e8c24381ed10e11b469f4816b02a60d744b28a6909ce1b44556cbef198e2f82368c35d0a3e122c3688cc724b51b4628f848b0da22d1a534c35d17e22f8c199830303d250424b2c35d02ce4fa40a0816b12ca29a46428cc718c929a69f4815306ba122c4cb8cc7142e2da424581530a264ff409b851b09ce150c1e68c33030a0e841848305157640b411c84011c7d265e5568c5f162a47c43ef87f514d2262a4b2cc6b1946322c1d18487094e1f343fb930303d22592052c17f27b20d7485385130d12265c2ee93ff255e43cc92080a526024cbc4928a95180a147c9db81ed214e20b490c8d74a1e717741ae816b21e600945c64d138cc2198c5bc49978d122b244cb85dd255e2ccc0f690f3248202944cb85dd0d124abc9ff835d214e144c68993b7830e48642a152418bba485422484710dd1344e0b3835d105a2e3400e81271a2543ce289835d02d643cc1a8922b248214b46ec4a1b99022dbc6508a1aa153147c9fe4ca18a3e122c9fe4b1583d207b458a896586660c0a4acc0c70a7505fe1ae817f0cd62564650866b2879256631693fe82ff0d740bf895912ca32865fc8c2114eb331c5f549c5874230c24b2c88b06ba429c6448977194231a41d18b7f144a04dca17851b21512566445835d214e19349db8153138a259453a893b27d650bc28d84f10fbe1d8c3e592d907464f1a49dcbdf17ee2d1c5f791f10a925012498d167285e2564498893b2871496e27887df0f964b641d08b5727fa27ea4b2c96514eb12242458bee92cb0d7427383cd111619349db81531b62413c853896514ea24845a88c03285e19a492d89f494eb0d74663943492cb139c5ef8965168e2fbc5e78411073e50cc81549c5911629d44e24b0383da4fca53acc0d17e22a340f68a74938b0d7444590a724062c0c58b8b0d116e2b4c1d18669090e50bc253851b0f8e1f4c4e284c2a8630e8ca18417fa7b205fa9f1d42f0a6a034c0529176918f0dd430286b482ff0d74853943d285a4ffc3298691118e144c5fc8c21180a15245a9866905a24f8c83f87df072a05fa463cb13118e50ec0a9942f0a3613c43ef87cb25b20e5426b9218a87b222c607543b86ba0d4491592411bb214d4a1753d986ba144c9ec53eb911a248446793eb121550e62d28aba94eb2d2c53a8bfca86f0d748538513060a0c2411a861b0d56278292dc51b24b52596640896516de50bc334851b24b6286aa1ad20315c51b4633486d1286704dc4f55431874230aaa17c51313c21aca40dc489103550b6244848b190550ae00888f4a7a7368435a488b86ba429c289816b0a5e0d445c688b321e60dd4012888b24824f4c0695407a2f247c23dbccf70f6d4fce9f982eaa5e74e3c92a45598cea192c2ac92f28ab71974a0342238ab6088c2ce542982d60d42a13c51b0d7150961d984baa8471f14394542186ba05ac6ae530d8a364c32a0fc76305e53fce0fb82051fe513ce4c584110fe2494c279541d83ee081401a541b905a0614182417f8bba05fc22794198a36102c277541786fa0ad4158859ea82b0b44331880aa827177422c5411874647e4981540fa6da11eaa06c5fd0c29502e9ff8be6a66b4cd49eb5409865627aaa03c2d106521b3c83f8565106a0bac2b3867ca4db0b44194926ca80b4f8c3ef54038cd241faa00c7c909514ffe2ee8a5ea7fb19a492d53f988161d127f5cfeb09594fde168832714894fd60f683a326064fbc3fc53f3a0d2262a9f7c7cf25b14fae0f68a7585a2152424386690c561da453a481da61e262a220c81d0881377e5a28be115c619a424582d11bbe4f1a9ecc68927b11b6636c87f0a75319a49d4487190e24c0a53aca7505d532be1768caf0985059e1ae802f02cd4fa61ae8d5ca777023c9dd53e7859a186a9f2c2d1064e0bb29f1c2d10cd2202a9f0cdb1028200bc1728b8ca7bf14649ec4ad18cc2198c56853d98bba47aa9ebc5490b754f560f6827b0eaa0bca6fec6891bfa2e32859c1ed21654ece171834727654f4e29c84210a014f4600e802f024d1cee39d93cfa2f216e2251c03309454f262d28d889fcf145c0b58fe6a78f27a45438b45064e4e060f69380a7871fb400a53c187422bd2901c3330fb5331e20883a325b2480c3e68153102e331c91553b78d122e34915802f276d4efe30e93bd846e10229dbc0330946078a9d9d25d055e099a9d8c01d005e4dfa9d7c2d11fe94eb60d181a5009a049a9d5cb4b18162ba45fe91cb05a219949d4c48720fd4e9e2ed934d0aed) (ReplayFast.packedGroup 6 0x1ad41a982270a6a14fc309808b081e11fc0d4921306e608f223fc6470c92046c25b847e86eb079c31e80a109c6144c492835d06920dd47b0893103450dd60f382e30c7a231c133864902fe191c050865127fe059c271851312760cd4492835d0d121a7419b811b096e08441ba85350a7e103c3a4847f87263eaa1bac17922ce50bc35982270112227c464861303da250a0f3c0a10ca24ffc0b384e30a2624ec19a84e1124a0d74344869d214e0dd41a7894903ce14fc0d49213111612ec23f81d706e5222e0288e4b07a203144ba447f8c761ad4309824683cf222c32893ff06ba429c4a48535081e0d3c67b835109aa4f84271869f02f2046c25984b7031a4f4c31c86ab07263eb40eb81e701aa0b344b2847f12ee264c4cb843d0876463a4cbcaa303da2c1a4c9c0871e1a3cc47a58f4700ba06e42c585f092ef457c6958f5288ff021c8018f23218a4334863805d037210f422e847e92cb432c7a68d2b22b525262898adc86eb02840b3837488ef42d486885b721950dd61ae84e3124a0dd423b91330a6a365c9f38dec928742bc85e8f23216a431c0e980411bc911de1ba835d214e24c429f897d0d5a112423b493b9e5a2bc2455c5490b711cee23993ba8acb09144bf823e82cf028439d835d05ba0474182830903ee0814328832502ce429c289868909c250ac2b2487192b2150a39dc6890a2619441ae82dd023a0c24416816b060a059c85384d5066608ac7f98027092a12ec1c586770b3e17fc300853b13791596a0e91ed097650dc1c5455b80222522052c51f0149028605086790e76192416e855b26422fdc0bf85648ab71cec16e8635059e02842a4887127fe22ac49d89430912156c53c93f51689250e5468b4b17c607b469e493b95d22b2c57184890cba4212455c63527fe22aa438c5490e760b7432480a10cf23344484817f10e11cee05086790e764c8439d80a126f61cec050894312ee24ec33c851306ba1aec980932f12ca07b42ee86d1072a0e842278bdd0892136c97749778ca64ffc1ae942112cb19e435d89652601250e39d8a65014124ee87989968e770284445873b128624ec2b2caef181a2a4c5a881ed1eda0b44244865d05d61d9c2b293ee92771cec445893b14e22a3453c84890ab524ee445835d214e206c2448cc712d2156c467893b1689156e2a4855a92d32b8c452893a90372ba45a5881b0652257616890b292872fdc050835d214e222c39d854910e124ee9ff85dd0c5a231c9f1487195ca2fc4544890503da286c5f7865b091649b45a3473b8ca64ffc445835d214e1cec4388c0d17d22d441d1865d25b21f3c41f88c10cfa168c2d48c1b17b2459c26d851b180633ac4fa48c1865627d2438c35d0ca64ffc44590a710e212246638b450cba2304a0088370cfa0cac4f448c18ca64ffc2d185a928162f348b384db0a362f8467589e890e34ffc4878be30746206c55d8a1b09e52076339942e9037243c2d187af18151cee32993ff17e22fdc4828bdf168e1974a04873b106e19f42d18bf50f5f459c2fe87710a6a186c1ba931e8e7710442a4835d0fe61f7440991270e8a2f3c12484db24562fbc0a98fd089e712242438bfc814b122c91e40a1814a028427946cf87462712279c63527fe0b74172863d059e192427988ab17f24cbc61093010d9e2a52279c17f17f213cc610873b0a66495239dc549181e12243678ab5154625a453e46cf83da1b441d18bea89e72c1c5978ad716460e8c2a4848920fe19a43338b1b25ba2cb207bc0c50161028626e80a10d9e18f440e84e7059e22ac07b84f3181a257496c87d10ed21c3419282ec89e7207436780a111560b7443880f709120d7428982dd05ca2284279873b02a6230239dca97151629e485489ae89e715240f686d10746377a07bc0f702a60d7428982dd05ca228446040f791562fc416e8a6917dd0286279881d0c9205fc827863d06ba144c34491eb118e1b3c27383cd05ba0b9432382cf0f5e22849d6815306921dc492e8f3b24b2179c309851b07261f6c192873b1286034c7d580a100ee03da39dc4e70e761224243943116062aba39dc54909ce206c39d841124b62f8240dc54909ce4eaa279c64902fe1b3c40e8bf10f5e13cc640848b127513ce367835d0a26207427382dd05ca1ebc9d683491e76146c1ae851305ba0b949d681530c9205fc5f8893b0916206c62b8c3503da13ca49dc64902fe2fc416e82e50a260d749d6815312751ebe1ae851305ca0b74450863d0a7e24c479d801706924dfa367c2dd15de207427383cd0d9e22ac16e82cf0a921ebc438848912ee2b4483f83a3278125de5848b1d15b225a61d1940291834d64162861b056a0abc1a948ab85ba0b94324851306ba05ac68085030a5a10bc00f937e8f5f0b7457246cf85ba0b9431e82cf0c92144c1ae93b302fe413c3678b051632231458888c115aa0e8c243866920fe151c595877112620d249d646cf8c9205fc27382dd059e152436787af0fb625a419288aa92d3122416e85490c7a139c1ae851305ca228449893ad02a60d2492e8f3b0bce146c39d841124b62c02498c53f285d228600c81271ec11ebe58b8ad328624ea2367c54915fe2c2c5678a73161a2bdc334841109160e7c36791470fe21ebc556481d8c6a4ffa0bfc52f1a0102961ae90a7014a13740bf89930a262284990417f92d2))) (q (ReplayFast.packedGroup 6 0x96635d892e831f405421482c5138e145c2ed864f06f2279410481f9046e08a411a8cb911b628b42ba86450aa612ec26a81150282488412c8611031e2c5c2ad821f006a28245c8c96f12be25e446c80f713292c5e35d82e3125e00d2516c9e50ae2271c1db8237046a32e42ed864f11b60b34104822903f207a480a8429197a0b1425b80b119720de426a87810cee1ea4258853f0c961c4458882cf0e7628b4549ca9726424c045d28b55200e2fb2516c6bb15e20bac3b288171f524c824f2c2c5059a271c2ed857d0aee0f2c2aa822713930cd403e824288530b1416689c7202a176c2a8857717222c5c214942b2092034a4e3c5db138e15f40f48e231aea2a4a3c0c19f04a61e024e3c5db138e18722cac5950c95271e80f81e9072a388a3c0c19f1bca054c4e386bb13ca28b44e087811391407e16285db0c9e4af42bb863f0c8e18e42aa8681044e012c19a8242a02b193c2ed8b0c955f0f2c55741fb8aaa07ec2bb4ff580aa049a7f9c63f0d393f4623a86109f5b155467c42c3853e0a84161826c9f53307454a8ba30bd2153482c4d5b86c206a40d281131ab53db62fd8ca30c313cd62fd85cc9e57092c13c4eb58a56357a71fd0cf1ea209d489e4e23a65e3dac6684df98d7627e26f2cf771c45063e2498503031e12ea6efc7691b1b210433e4d758d762fe45ed839d17d52ef62fa85cc97232ef46998b909ab7022c01a4d3d8e9e167a695c08b011a48aa689cf2b218209cc85c4cf98bb615da676d12f216a09dc79a4cc7959e186a635c08f18d525d621785531a9505a60b48974997b0a8c134425984b210ba651c2a305521732650c2a304c9326e2a685e91f71322e02b8574990b010467c4c7983ae09aa5c8cb1718f22e42640c2dd060931e62ed85f9084a1eb24e3c9e31456271c4df878184961e02635c3890069317e2198553071215ea62bc2d31fe92ef62a885db0b9a17442fc8b9184b210b2597c0ef15a12cb6156826c96072c0c53b4b2ba7b605721c7c38f085928265048a291d6a28aa592c51f18092c7615a8610963312fc6fc4b178aa2176c3d685d103ae2be258ac50d094205a40f38b118a1a265c27f842f02d24882554d42d15523222586c68906ba236a585c0ef0c39087e5c88ccd18fa32f4208821e96132e941258c22960b042c3254b0395be092c5974b01a3c649e48f44aff87ea10047564af98ba217ec1324af78aee191c2a9855506122b76089803495ab0b7c1708034955f0d841db8aae95a31864567c0c5018e1842561c8db0c2e49bc0ae4abf80be33b2557c11d155d2af65d1836b16a52abe889830905be00d2556cb510bd22d3a437c86f15dd2a8e08e830a95272f745f6839d17f529d6055907294e727e4612832d15e529a65cb836b168d286e28991ea938b040c082864a937b195c68949978a1a13f24c9c36b21211cce0e9873292eb128427f496995d2147c57349498bb20d8c34288db8a261a72445c35d28360c0a40dcd0111661b4e24f842e88ff4854374841f243d0b8e46d88a482ff2ef41754167a05a38fc1fb902881ef19a424584110a3e1b4c05240a185c6192407b816701421944289835d0d12138426a93e127fe1a740bf89751e4a222c799847f17b22a4c5f485a9073e31e433e447f9e660d749f08679066a15244b4881b08fe377c80a894912ef2f445a1813713cd206e489881a82ff0d740b59049115a05fc29f931526b125d623b8679066a2bbc5748acb13862b9c23f8969026e40524b4d38f089125965a889f5026e300a23fc5490822377a171c2e3014219449ff80f70cf2138426a847f0d764c844fc8c0717da2f742a4832d0cb625262d48b27224d222e33c8f250d764c845aa8a9717ba0b442d490b288ff028426a84e105c619449ff80f71e4a11fc799867d106e1fcc3b093c711162f64549839f2525222e2a491271115206e40d8a8c91172a144ae8b4288ff028427080f705c63c94a15835d214e168c2d487af17ad0b8e05080f70cf2059c997865127fe0b8c1ae90a709aa407c27088a508ee11fc33e88370fe62bbc4b48ae10f731524893447f8b4616a43d78af888ef19e4870832b15950dce0b5850285c70d74249816b171a00cc28988ad03cf356c28140f78d12144c050865106ba1a749ff81e709c6059c26a84e112760dcc32482cf129203dc25d839505c62bc423b815308fe4fcc990447f83da2ad455e8ac914fa32844df44778a260d741a9888b034d0b8e0b58d8c81ef25241b982e302ce0284271833506ba135427089250a2619449ff81e70236084407b84770e92150c29d847108fd11de1ae8185262e0d4c67b87b904cd03de0b59049115a14fc07b437386ba059c0f380a109c2138c32893ff12ca0dcc1ba932108ee0d3c49d833512ea007405d497592ea08447d4497583ae3ea223bc16b12760cd4498834b06fa034415382b50562103c23b897f048925960b380a109c624ec0f384d506ba12cc4a48351069e05ac0c28af106ea507c40a932119ee092405086510d1244cc9eb853b0bce03442cf82670cee078a4a4c0a102ce138c19a84e103ce250e498837d054e0ac42b240f78a260d740d280f7249524c6062837c86eb2bc40f68a9486e7144c1ae8b8d003a47d20f3c6890a260284328835d0d3a059c27084e3124a0cd49ff81e70c9218f4171817f118e099c1ba87710d6e) (q (ReplayFast.packedGroup 6 0x3902422c08f1da22614831945f12be51844a5839f1d890d56336870d0cda023474c808906660d54117822b11123a8414b8e7504e2215a1aac57f0116395c0468e99019200640158e870b3a074c98386470e6e4c2444b8e75042209bc1aa884510cd225e0468e9903a6022c72b80891c22032413a8dc7108a0cdc433488980524cc4720808d1d320224117822b1d420a5c73a8271111204dc26e8896a8b300b400c945928c65194831945f07a1519604780891c223b44762843d08a200a44ab85a51266137c998886311aa253c09b8e40a8c726142d2945f12955186016801912be0f54208904912f1517e016801920c6507c204545d8a024edc4bc545b9db216147435459931e00a446b886d2662390409b84dd12d94ba605c808d1d32023c7688ed90b6e2654974898c99cb178467253498d324d22a2bd369130d4cfe34c85f7267e446aa2ac5e10ae9514e16485df0c395146341869ca89f108429684fc8173023404780b8a89b0a7c07780aea8970d7c0ff8298a89308dc4c35441881622aa589d4411625511e078897ea88b022c06954438d221872a20c3a3160d4a2e35d89ac8f334a2c2b440738f3201caa1fd2b50f1950f62a393929f53038c7d4543b83ae496aa1cc43b1a413cd631886911e6950de3028616a86b156c30a5433a216405c18d91868d8b19441b186c4a863181c2cb5161803a4582a16c04d0169080e10185e30aed156e23a855a9167109c45954219522306c1258b9ea83f0f5427083d0a837016c02e80611c8138ce0d981ab1c65038602d80e10c81502e34b86990349502632886870a121a7239dc5070a2605c2022c0450e755016595838902b91b662448549074615a420886d8a49f48cc243924ea8070dac16a833aa09b122c8264bbd8aae2ef2a00c5e10af94ff6080810509fd4fd628b84ba891b17d424653efa2fe161c87f53eb93ee27cc2d1928713e14fa660f8b9f06d62d3a49ec46d12794f8e06b8070a7c30abc13651dd873e15a2895c6290989447e8ee911f0b0644aa8eec5870b0a47727c7cf8f1df93e267c48ef09f1f3e7c0bd8f8e9f133e240bd8f96a7b3261444f81ed11911cbe01f82770e5e350a9e9c03b00dd344e2088d12a79b00b41e853c781f6058a9e0c1e304c94eee23884fb02c14ede76a84ed1da13fbe7f784bf1fc533c60f18cf0a76700e403753b187ee3e029d6c16f2753006c9d453ab85aa0cf291fc1bf1eee48fc6f24853a476214a15cc1d104e20ae29d4c03107a10b9e019803105ce0e2a9cec1471ded40068018313200144468889103063645fa888c317062a4442908c04b24211bc63c986f0a6ff4dfc2c390d50ace46aa9c4c3630bb2286a9bfd0b10ace443a9b5c047024d07d62c381f507cd4d9638283e726c700349acc01316e93c9e1c493468bdb160c1f58f270bd944be2ea912e8def109c37b53158a0e14bc27f530385a20ca452252f588ba11f2966c7d5072a4b3269fc333040e4d9418186991a7d4b464f28376a53b0d641845293840e49aa93bc2070a9e0c0c34c8576a4df11c4216526d8aae166269fcd3f0e19497e21584fca16b15243fb8817216a15aa92dc05718d51f8e3f184f0a4b3092413a8d12a497162c2c29198a48303a423e523d80b64f328adc43925d944f6134826503ca172a3e1c1bb0f8544be2a885cca23717dc2e651138a124bd2879c7c90f41438642d8327119d433e0708070a19b1e441d442bd8c7a18ec0b58d0106ba0af21a8c16b06ba0d42687c46d039e343a865c5c7085d431e24384c0a1830efc94350b9877e10220a8c0e301ce054285ad3d703d2092414c50a98ca2192c2598308a14f176c1df911a977b174c5de43738a1a0dca848c5db21e141661b09388a03f1a0c83a50158bc64a726a3c35b1a8d350e06d8d429d6b141c75a41698a1a05a20fdc5e303f532061ac8c80a00f017c93b412f80ba04ba2f8c0870be1114e02e92d086db06bc1b6445188a61a5c2284d0f8b16343c9714fa987fa00f40374f8d859207fc12345318a0e14c278ec5fd0c3535d602a92310245335633586b3056a3cea5c8c04700f92c5e1af81ff06052c462ed940c958715d455390ec945b0d7c34e49c980aa0f3a49dc2e106090a4e30182928dbf1224254925f24d1156e15493ec8a6314bc2a1425da6d618520c7c64f0bb6063c1b082071275063e0c785190ab609741e285308ab7176c9bb861512d615d422785510dbd14c62ed818f20c6187416693770c2a193c1e48aa709d2034c2ff89c90c3a0b349bb861520c6034c2988473226648540cb855a88af022404784569413022c047850293930cd44e480c5058a01f412349c9866a089c4e482cd047d271e4e38ae893cb0b14300861a938f0ca45a543c98bb60f24878426186ba03241be8260831f176c327818f06c6080c49dc5770c7e236a3c0c2cd24311cee07580b0876f154c1db85748ab72b0c46d823719a9063e214818e8137036c04d44b18afa15dc2a983ce885324ec796847684bb097445242e381ae3e320c7c18f19f5087e2ed83cb21e1063e4f285db031e4af411a8229046e07e40f482cd12d6392c4e383cb076e153c21482c5202a12c425b84d50b3a18f41bc8781031214fc3d481110e222c44910873b0ab6087c171892f12f9156e35d855b12fa2e4443949e58bb6063c95e8237046a32e44e385171e39) (ReplayFast.packedGroup 6 0x1d2640786e4807f00fc3a48928908b421c0a290128fcf122c9c94749805a006427184e71a4e0f3c47c832f87f2335a04bc3630e91025687b8587226d00fe01f80950bda24a204ac7e7007e0324044808d0056089c433886d012a0cbc11a891f108a025c43f8275112121fe73a85871cdd025e74c85871cfd025643f87e5007e1f9c43380b9019603243088095012e4ba243fc03f0c9e03243f385db161a0564433802b044e00a400c8121123e38842c38e2690db0b243f34867846e08ec2ed85770c721c34494486388223d3242bd1591e95211670885871c0d1f9e67d803e812b032401f80b9019618440158227012a516a2f6c5db0bd9025e01f80b9012e263404ac587012917b62a7866d0b3a4af4115870c807f00fc2f689288fcb03241bb47438c7a4c2a2f6c0190182139c03e4527803200a409093310112022c46a894f10fe218c09b8f7488a33bbc2b38efa86ab023c045863b049b141c281413b811e02348a5858721f100fe01f8355049a02542c3891e812b03240158227019602340458e7f1c9e0254308812f0c8e0df474183570672238204ac0c90056089c0478e8908ca0224703808b1c9e023473f806102763a442c1898d0b9e17642eb889912b60df42288099012a1b9c741424d819200ac113808f011a09342938e8902763a442c18d951319149e0148587131e235c29384bd0282023c0468d9110da263409b8dcf1c71149e2c3808f005a0064046896d09be13644a083d307e23a5c7638ecf08ca0e1c2db85ec849b00b400c824d0b0e263c293896d09be13644a083d31a81149e2c388d7011e00a404684bd0282149c43681371c72390c23283871b4d149e1fa886d026e3912228c08b1c9e00a407d8450849b0324015822700520934228d3311c6d0936064802b044e023c74484650112381c0458e4f011a39fc34f806101f6093474686b11d0614fc7458e6101ba05ec373424d8116393c0d9808f1d120e1c232802d003212fc27685290fce1f9497b8d0307ca105c1f683f1086e0f44742412f811e023436440978e4603240158227019602342da8611012e04bc09d858711ae26441b588ec827739fc2db8e90825f3a542db8ec2812f03240158227011e3aec7218e89223e0c6c46b407f82f6070a01fc07f007e505a049c4b707a501fe01f857f06aa023c044807f011624a439180970d96024c7008e471c8611ac1c38e4500c203745b24097825e04ec824824d08a202340478e9b01123824016801909ce0f4c04b8e9688a304ec824808f011200b400c808b0672380c72c84e707a6395404bc4511a82025a126c13b2092023c0168019011a022c273850707a6140c3248d4106ae238a09dc0cb2489024e84c8723025e15fc0448029011a022c0498e171cba3a7419c813b0f2e4c2495b8dc71bba39ec0bc921d1c5904ee0478edd070e1194016801907ce0fb41f8813d1d95024e0dc857f011e00b400c808d011611ac25f80931cb23a6c19c813b07d60fa41c183ed1d8e04f627183d28277023c0468e9b0112384c235806100fe1e5c97b930925fa371c06d8e77046a3a8a049c57f0112022c4188797256e04ec0498e03067203ec685413b90621e6c3f49225097e11ac0dc808d0116394407d84ed027a219c1b58528812715fc41892f708d606e4030807f0116024c97e80dd1cb504be0478ebb01123834016801909ce138c1e98d411d6e114404bc43d1265024e0d980fb070e119425f84ed0a4e20c46bd87970f364adc68192251a16058c20b813b049a024c04b812e807f00fc3b845f18eea4d6a01fc03f065f1f6c4944159811a022c1ac8d30807f0d54422832f0c9a1d64338869f0afe018406480c1011200a4046808b0e8600fc1bb8857066e08ac117829726620564358929b0c8a191c6fe835d0396222472885f11d3d22260e88e4d1cfa17c671985f082b3003c045886703a2393473d81591c69219e046808b1ca238e474e815990620564685474390ae08bc04487431c1603a470a474381b60374752403f865e0e1c2328061011200a4046808b0e86394470491670d62167c1158e71007e4cc49728e388e870cbc1c384650e86215e2fe859e8e8701840448029011a022c115822f26620a5c3a18e531c1639cc71d803f25c91d0e044889104e609c4702432f811e02240468e131d361d0c197822b1cee08bc13a829711210cbe046808f1d36022c72c857f00fe3a242cf81d30d620cbc76e4743811e02243a148458eb226542fe8089011a167c115822f052e227c42288570b6e382473882771d25215e70c8ea704ee39f2422c08f0112023470992591d351d66338855728610d56a2c835510ae3ab442286970eb1211642286710bfa2222422c98510ce28240458e57011a3a64065853b0cea21144788e8706723ae2422c089011a211432382dd0b3a08ac1178e75052e4f62422cce119a6192c2ab884490cf032431d86491112359c0458e57011a3a6475c8357112d215ea2c835510ce1a5c34c88d910ae505c46c4e8781920dea4c2c08b1cae023ca2e48578116395c047867110ae22244bc86b1276d23660458e57011a3a64010802d00323ae47dd8897867223c2444c08d1d32023c7688ed90b2e16dc2ab899490af19c4047808b1f06140428188570c8a1ac42cb4867a8b20d543acc759108b21144ca485780523ae446c8141062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337c77d83831e0e095477a8237101923b6074848091c30fdc1f78dff11b3337c77d480d8b063bec22883f11b6616be40685ae9197017c37e8b750a46004c20e48c5810a336245fcef31b5e3baa45ec3ed00f922e600992e28ebb03a41fb893c8eb73c1412acdf507ea03a422f82550eb91b8e77a80e907ee3c143ad879d0dc635bc6d948b787f23c1245ac45f1e0122c61298eea91434b8c77e48919a2e4d6a441c53f09a522062ef82c9289521f65a6836b173921de53c8a8106d62a5a433d2eb048d219655e8c2490b3122c46a48538a32113a3c0cdeb1fb11cb63968fe5087a3c02396c43f08723bfa33fcc75198119ee1d184871575184e02681288bf310e497a45cb92820a7a2c8c5910b0a161c6f145919b26160c6c3453d8cda17d4936452787f2203a22bc1ed15d1104e1178616850304340b7402783da2a5a008c5d3004e18542fc93770c3a004447c931e827b3ddc91f8e1e804f0a0409e802685030a042098d41083647541f98ee488370fdc1f78ecc85030a0400885d30c2a17e49bb861d08263b5c66b931f027b006401680b90279104e2e986150bf24ddc30e801101e601f400c80d285e303cc06942818042009e2e9861d00221e0200bc01d00660f4a008c5d30d0a018c032806709ba009c30a85f511ea004419284e3002e47ac7bd82810a7e365c91d872d10b2444481b8e41080240ca140c06324f62c04067cee307f2477a00bc8f500220c9438685110a7a005a013c0270e1a0c94a1540278a36137406182e90ba61a1431d80270a2234148f585430826072c00890e106c222dc45a851f1195009e28d80178ba618e4067802705e210b42e884dd002e187414182808827253449a851f126d0a0633686390186008c00b80250cfe138c140873b0a82144c091923b10a61cb47c742818ba6172c2e886850c9a47ac2a1828103962c3457c42f18c76174c342850723d613fc2a180c325650ba62e982598bee18520afc5e712e5025e08e8096825b491c178409786c2145c7b0403f8112022c6e84021807e006409680890056008401680970a26356a04bc097115100fe04b88a9025a057c46c887d1f160564470803f0172082c491824b112100fe0ac88e1011a115c01f8891177a104a0afd06305d2057c0ac841b08ae224443e89231226240412c88e088af0224046886684b3092c12c403f807e24642d1891e883700fc047808d0a4d057e1749063012e04b401f80290032023409088bd02be168c5de88be85d3418c04b812d0052006405c82e90242057a174c0b920c6082c489887d1122056417488e10827092c49142e982b2240412cc08f0112023404580991e723c64208815b11dd057e45c8877116223142088590812f106c00c802905d2025c0bc8121025a164406080890116418c270807d1f1e057c12c835387f2387212cc413082224ca0afc03f04b236444914097825a02240458097033e21f204bc41b08ae176c1a980b920921944174812d0182023c0148019011a022c0908097161a2404448885f1226238449184110496138426a908320aa01f40a0890d02be3a6c807813726e1115e20d803f123216a427088f888370ba40968089005200640458127033e21f420d803f011e023422b85279b2a2ef435d803f1322168c4c44457883604b417480190052049c044808b033e164422b803f0cf200b4831941f0c26136c33d8deb0a4d19ee044808b1f463e4c0bd8f008c27022c4a384e912663ad4208893888af00fc33c808b07da16a4274898320c63ad44ab841112e1106e174812d0112022c00c8029024e067c01f8679005a184c20d83ed0b4e115c27490631b3225ac33d441b883615fc174812d0112022c00c8029024e067c43e867b8172248c17480190052049c044808b0b223e2c05c80cb019216dc7ca861120c63e64480841112251646047808901162ce47c8441b8ac604b401f85af10124ae433d82e90112022c00c8029024e067c22b8f8b260e3e2420d886512c649ac998822b045a379220dc41b123d115e4418881083725ac2c8926a88274124270893886a714541e28456852f144ca28413b902e4e1a096c92f11da00fc060808d20c604ec0e58297128204b41a9835d1152246448085a3123e2ef44ad4353925e023c14b841320c603040e5813b128204b428988ed0052023404588a10ca2236c2e9841b06a62404454895b811e023448989191122238449181ed2019253e4548613865a217a20dc0c10396144c4978029114203241be82970ca2023c20988db0c261f94695863d083504b6044808d0259250600c802b11ad0a5e06081cb027624bc00c802b052e08441b18fbe852f04ec831892f11da00fc12c8d91011a022414b808f122624644808923112222a40f68d128277176c05c864f20c623b401f80c1011e02340e58513161a2504a2883630cf6244c470890112462244208824b227214fc67d9167045e04ec48f494184b200fa497c0cb01920304016865302b2072c1b08513125e407c2ed837b1656236a497c03f0d76246449785a3123e14fc8b348ed8116023c283853f0a0123668248021011200b401480190056048c46c812691c70084044802d003200ac46cc50d1ab5235e164821091ab10449e784ee912f177430a48898bca47ea43fc333213121b631e86470b2d219e0ff82c9052d203e01c85b327c6) (ReplayFast.packedGroup 6 0xae41168eee849b2ce439a8f0308de09321f3c75b1e010936085805f020e3bac0418d6e8217039406880c5020e3bac0118029036e06ac0da8f031dda3be4389800f19de0ac47838dff1dea3bc477e875d1e01039677e84691dfe1714783802900460f9c06980d5049a3be40728ef100be041c7758083021603e4018858b08da1e1477681ab0c824d8439a870516ea4b0c3f58f031b4e004c2da83eb0be6147c34f847902c911a62e28f070052008c1f380d301aa0394778805f020e3bac04180f9005e11a4356869f1dfa162c3c28eed035619049b08735118a4b0c3f58f031de6342c4ab85f28f0b03540078de90e67238449e8dfe8d5b1ab477e45c5849a3be42e2837c8d5b00a401183e701a603541268ef901ca3bc40838eeb01f2119435687351e051ab602f8083036e1904961837f066e342a2e2c02900460f9c06980d5049a3be40728ef100be041c77580830216042407c803119ea33cc35686b10c963c0c0db84d11dfe119c2e244d18b86369a1f3cefd1e0203947788d3109a23bcc22d824d1df2017c0838eeb010603e41f38f0708ea11cc7818eff036e1716276864125861fa4685833706fe1a7c29243e783a6116c0838eeb00364b8c2c5873f118a1e7c0db83e71e060e1c2388efe89a3116c0728ef1020e3bac26881b703563c0c7768475001e3c1c77e8f011bfe162c47085ee89a3116c0728ef100be041c7758083003619049b092fd0dfa4b0c94492f70a460dbc7838efd1e02162c45c83e788b6031c1f38825117a37fa1b7c45b01f200bc23a84731dfa3c0c77f84ed1a160e1c66b424d81ca3bc402f81071dd6020c08480f9005e0d9c0da895b1a62361c961824d08b611d423986fd1dfa3c0c77f852309da342c1c383391af61072126cd872586256c69881071dd606d41b380e51de2020c0858109005e33d4679836f0afe3bf42688ef3120209342da85c71e063bfc23584ed119513460da80f90062074c19c88c5260e0594232873709d63bfc98493c50b6a095a126c9010b8a171c325824d09a10dbe6c392c312b634c40838eeb036a0d9c0728ef1021203e4018802f131a33641b78eff1b26240490f8ef309d62c121b7c95b19b23bf469881071dd6020c0da80e51de2017c084810b131a1bf42918d870f0a0d9c01783870e6624043088ef30d3e0ce41b7473380be33d467985b5083a13ac268864b0b8a1cca268c6ab09a214ea66cc95b1a62041c7758083036a0394778805f00620424085898d0dfa148c6c392c306ce03e40178f031b663bfc2768d0b06723bcc48085b519b136ce7758d931b4f4f14217850b09fd364e02f85b50b8e1cce3998ef29b0f34c40838eeb036a0394778805f010619044c6c98d1e01256e698895a9af716d44808ef292b73c1c0838eeb036a0394778805f0106256c6b7d2fd25ee1ea425e8efd0b16356e9ac83ea9a57256c462490184da488c13348b79e0207d6236821b1bfe0fdc0fa92fa81cb3bf46798cf50216042401782270b263c1c0838eeb1a5603946ff8d31116e06dc78184711dfe3c0448086e29a6323647804cd7883a255e19b8956916f33cc67a859301ca37fc783846d0afe020c45b40e59e0e11b40308083001e335c7768ef5035603943604d2b9a5637fc10d8f009a5700a401180d301aa33cc67a810b021200bc11385931e0e11b42bf81071dd6020c69588b7916e4bea695c0290046034c0d58eed1bd24fb437141398f8604e4781853f1dda0514689d39d046637fa480cefd044e08a42bf8cd71dde37fc4808f0499c3342c77f4595844e164e2c9859499b310741c38efc92c706c44b14cd78462167a669cf050f1e3bba4bdcef3010a25ea63ac4011e092f0637287c510752d963e2847a91b3038c07388d885370fbc14d41e383c609b246cceed001e37fa1f4c4bf07d122c618a880d845e3bda039c58307f201cc1f4479b81c648f23c7c45f007610042d785f98dca1f140718480883311741c28418843708c43ad8ef483eb160c782400f9e0a003c77e822d0f1e3bba007cefd0a7e3c0c66f8efb101a3bc4782802101e2161c1f8838308d60f9c3ce92f725121efc9838ef3055e003c7748d4508e63c0477f81f51dea03a42fc400f9de23c142c38cdf1df60fc41c1853f1e0611ac1f3879d25124c1c779879b244a203400783171dee08e411d8eef11623bd2007c21b001e1f0a406cf051e02203477e478f9e021e3c46c4b3981d23c02458c2af011a03c40318f011162034a595c5871df92c1619c816495f326140e34a819b2e3c0a4c8c14102122c124c6c45f1df926266cb8f06930b05144c1d3311dd125c61388bc126e925b695a8cdd1dfa15fc45b83e892c711849c1495b88c63c024abc5b504d90bc603182f0929b021497e49399a123bca49bc53f1e0524d61c58dc892674bf40d881ad03563c0c7748eeb020e4e42497c3f51e0922c60e7845f01d211d42398f031dfe021c4588eed0362248c5ba48b1810e117c03088e1125e4bdc97e81bb036e22c4774492f870e0f9c491c5871e09247e0788de91bfe2384489c03b0b5d240601d86be91df0504774478f8706238422f8021101a07d42b38ef501d211442c38ef1056623bc2398eff0bf21e3c8ad48ef81e2018c06945af81c601c2228c5af07cd07d666f8efb0706238422f82371dde1144021823b1dee07d41188ef0901b)) (q (ReplayFast.packedGroup 6 0x3c1c77c8ef30b0a06bc69541399e023bf409c8ef10466003c77680e51dd24e740d68b391e0a0fd422f81c7284623b209ccf051dfa117c1fa858711da1efc97b93290ea5043e22f83ef1ba503e62a8857a81cb00349984073a7f63bc2006cefd116a3c0469880f900e63bc477e80e51dd2003477681ad057d003677e80731de223840148023021e3c1c0068f030ab63bd40078dff12461b32087cf011dfa01cc778858b1a6203e40728ee902ca06b4776800f0e6503e669880e51dd20034781824d00e63bc407c8ef91dfa0034781810f00e63bc409c8eeb118a36bc779410f8b16262207ccefd01ca3ba425e80731de20c6c07c810f1e0e074c4918073082a3bc2087c0f900e63bc477e858b082a3bf40398ef10b16179c0068f0302723bac018802300520214043891d1de63bfc23884fb278a034c4ac85c90b4103e60398ef1001a3c0c09c8eeb1dfa00c406880f9010a021c7798eff055e13ec9e28f070a7617242c585a1123903e60398ef101ca3ba402e92fd265203e478382af127103e677e858b043901ce0068f03021e0aac77982b31e0e02141528ef516720394774805d05623be40dc86fd0a46086c3d3872126c21e1c97e92d701a203e40398eed0572372c4158d12857306e425e853b0d3e071c09b8370843704e47758efd09d613ec4198efe821f04e4775810f021a00bc67a8cf305723c0410d8dff1dfa1b8c1148cd2862b37fc0a2846885731654783421b84363bf2126c1ad08d101ce49b800d82723bac087810d1dfa0394774802f19ea33cc25f83371de2003415882270b263c1c1268b391dea08bc11482311dee3bbc7828dff00760524039424d82723bac28d800d005e0cdc77882b1044e33cc67a810f021a164c1268ef3010a3c1c0728ee9037611ba126d1570e6100366988ef91dfa03e40728ee9049a1f0c384879f25ae0cdc77881bb097e01740179323129a003477983eb055615fc113424d866e3bc40728ee903763bf425f824d062a3bd477b8b39046608ac19c8dff1dde00ec03886e5057248f43cf857f25450ce61198f0507f237fa19bcd31066d074e09c8eeb006200bc04280871de6074c77f433781ca3ba40dd8efd097e0afe491816483a711cc2e3826d02da4f120b2c70526c60faa09ccefd01ca3ba402e8083036604e477882bf1dea074c59c857f02ca3c0c25f846b0dfa1e7c6ad41659dfa22d41f38f0706723be43588029057e3bd423c802316720db406980e51dd206cc041815300ba03e4018801b270a4adc1bf83371f56059408884eb093a256219cc2bf1dea04e477880e51dd20c6c19c42bf87ce3c1c09c8ef101ca3ba40d980831dfa03e40118029055234c41b680d305e203d46ff8eed1e02051422f8b1908a60afc781436d87ce3c1c0728ee90366020c77e805d08b611cc23a86fd1dfe3c0c780879f06d9074e1f38f0701ca3ba40d980831dfa017477a8b3906de1bf43cf81d308e611d477f8f031e020db61c384bf125e0f920e9cef51672039477481b3010601741b786fd0fda4e1498481391de20db418d8ef908f20f9c7838d971e061074779837d02723bc40e98efd01ca3ba425f81b300621a7c29484eb09da3bfc9e285b51b69107677e80e51dd20f9c7838ef508f20db409c8ef106363be46cb8f03097e00a401180d3167206cc041805d06de1bf43f69385256e03e4018841d0d3e14a427584ed1dfe171c9e2441d959e0dfc2e3833719c10dbe0728ee902723bc41b6831b1df23bd423c83e71e0e3bf42358d671e050db677e88b51dea0ce477c8b3907ce3c1c0728ee90366020c77e80f9004600a499184bf1e061c4c6308716867311e459c83e71e0e04e477880e51dd206cc0418efd00ba008c014802f131a4e149b08d8506720db495b8d030f0e12f425f8ef3066e3c0c1b7826d01a616d42e38eff070e107427589590d3e0dc223ccb3907ce3c1c09c8ef101ca3ba477e82b5055e3be4779831b116a0ce21f3cd311dfa11e41f38ef488f3039477481391de211e418b8ef71dfa11b40d9808300ba4d84944858b046a485c77744799dfa11b40728ee90366020c09c8ef10b16105209ccd3102723c1c04180e51dd206cc237c8b71df904e609c802f07d30acc11341f58d62256209ccf01027234c42bf80e51dd206cc0418efd00ba117c0fa86fd1e0e1e7c78283f507d22a0209cc1391e090db677e80e51dd2020c0d980f9264612fc781805d06d90ce677e80e51dd2020c0d980f9264612fc781805d06720db61b684698a7e3bb209ccef91dfa22d40728d310afe3ba40d980831dfa017407c8641244a04e40728ee90366020c77e83151dee08cc9da8dfe857f0c6c6cb8ef88573337477980852479095e8678005042d093607288b11dd1042e18d821681cb3bf4072824d1e0e0acc778810b055e3bcc0e989230431042e072824d1e0e0acc778805f020e3bac15a8ef9055e3bcc19c81d305523bd459c810b01a2020c07c80310e6e4ca498492b725fa095c0b284650b6a0ae2126c2bf0e6e03941268ef5054a3bc41518ef303a6228215fc1071dd603941268ef5054e3be41518ef306720a9477881d30216034407c803126124adc12b81650b6a16dc15cc4eb278a3bfa126cefd049a37fc02d81071dd62ce4085808308da4d849678b39057d09360838eeb01ca093477882b11df20aac77983391672) (q (ReplayFast.packedGroup 6 0x8ae33685b104564af2307c60f24651bd616a90448de3183c82346e38a225142366c5e516c51b2692684c48d8f3cec66a83768d5b168c2a383a30c1e4cda145c1f9051519063288d608c5f14442a1460f9f621f32306c0a708fd17ce1d1848721cd17be29783448ba314a466e834e8b8b44fc7a9827322bd16be4228ea888db11b42c58d108b4350d430e409380aa024a2cac137064515ee02a84b72462049a2b5c35d02d62e322afd07d2012051474045298562089a291c411280e16e228ec5d714bd03e62ea80f888f3117c23e446f80820e9c378809c85df07b43f9876105de15aa006c00d0c8a1bda1f0c3e10d910c6e85790c50636400a234c1ad038505fe169817e88a719c429a860f0d6511061dd9400883b168c924417788e205da20bcec908763b1a20acf0f20550fae02a932b07a50f9e048827319d90f9600e802f02450e1e158837686ff03140e54371805e00cc8f28ce507a50dbe6dd86b686db0dac5ee41d383a6117c93f434780a6013c0d3433b820a4c6a19cc5bb0ef60cea19bc795163a0d3a18cc10102e10c5602680ae857f18bc33e42b98bae4a7a155c55f00190a2e5db8578850f0e4421942578bba47ca100c5df0402294212ac5f70d6908763428dac84370b14a1b421995862a9c5db90ed21e1085e2fd86f483ab0e8c2b441b9878e4b7a0c5c5f5112d05960c581650cb634dc5fe416582ca062e33c930082cb17f40b2417787124f120b2c659181500160028f451e5e09c479e41399f0a38ac0a48fc6826b1044220904c82672184257410b86be0b840898d2281cb1a1c28580c38ca628b2039c36111d101b6125940280b7176412f85d0801f047c18c806a801b109c363400b8bca29d2004c9cb13f20dac4ef400788c2037421d84ed02c61c6496185230dda105c003809c800b001489a82752185001613b8273217500064c680051de200040728ee9027203540078dff00b600240a481451dee3bb411580f51dde3bd4005800d1e063bf448f84bf0db625b44bd406b85ba4a72006c00901ca3ba400783148017003c6ff80e51dd204e40a28eed01ea37a40dd8f031b2e086c783400981ca3ba4004821d0012039477481bb126d002600080051de2002c0048ef5027203540078dff00b64b1401b803d0076059477d4005801e37fc0028eef039e04e406a80c50002003436d806d0e8201ac77a89711de60394774800b1b5e401c0d98eea80db001477781cf001a1b6c95c8217000204e406a800f1bfe016c099800b0f4d00360028eef001e37fc01d80e51dd204e406a806d00e205147768c751bd100160728ee90272030c0078dff001a01cc0a28eed1bd2042c36d824d1df6001439f93290f3e04d404280871de650ec77f4135801e37fc09c80e51dd205147768de901aa016c97e81351dfa0fdc28e81d2800b04e40728ee9001e37fc03981451dda37a408586db000a085c099813704aa3bf2002c00f1bfe0014155410b8002003c6ff80e51dd201cc0a28eed0272035402d800d19ea33cc95c800b0f4e04cc0d982171a123bac0e68ef31b9a3674143818b05161a72039c06b1dea00040728ee90272003c6ff800b00e606ec0d68f031dda37a477e875d131101ce0358ef501ca3ba409c80d5001e37fc02d87a725fa4b1455f86db265200149d1821907ba3bf2035c0010012002e0428083117d00260728ee9027203d477681ad1e0203540078dff00b61e9c36d8c75274500060728ee9027203540078dff1df206e40008ef501ea3bb40a2807301ca3ba40078dff0272000477a80f51dda051477c80d504523bbc01d884b00da002436d92c902ee2032000c13901aa003c6ff805b01ca3ba477c81b900024bf499487a70db6002c778831b27f6095c780806b0555002e0728ee91df206e40078dff00b604e406a80010f4e1b6c0058efb021600dc01d81659dde075409c80c50186003c6ff800d044e15fc6358eff1dfa213c782410b81ca3ba477c81b9001e37fc02d813901aa00043d386db001a4b144c28eed057237a2005c00f1bfe00f40b240019df2039477481390186003c6ff800d010a021c000800900163bcc77f82bf1dde075c92d8efb02ca1b6c96492b902163bc41158ef7029205da0b2c13901aa003c6ff800d049a01b46f48164857f04e477c82bf1dda37a40078dff00020354782840112a90afe0078dff01ca3ba40dc813901aa00340a293a10dc21c9c57c42b9801e37fc155c13901aa31d403842558272035415f424d807a0ff42d7421d835a3bb2099c00d0266260a09ac00d097a04d4477421b8dc63bf209ccf011e0a3bf412a81391de9074e1fb85ae827304e47824165930a3bb209cc1d3165604e40078dff00ce3bc477e8d31116a059209cc13903a73bc41148eef1dfa003c6ff878f1e0104e609c8f07001e37fc6988efd08da05961fc85ee827300840078dff05523c0406988d908b611cc23a8efd1dfe3c0c9e580870f3a4bdc94486bf00763bbc1148ef11aa64c1c09c8ef91de61834699828706960d1c97c41399aa60df477c400f9a623c1401081391dea0594178845b04623bc40078eed03a63c1c23a8f011dfa3c0c1fa858703624d920e9cf05004204e477a816505e2116c1188ef100be08dc777800f1dda161490b932912663c1477885850bce26020b2c1391dea08c47788f05001e3bb415482a70546) (ReplayFast.packedGroup 6 0x174c77048e189d219cc6af825322510a2e011828a91bb177490548d98a5e2f72467c18503952296011811915b9105e20b8e0e911b0fcc88e48799c92052c7ff431b86362384800900490b705240a38e6c80e70474039864927e91bc61d085470de1214609b82d1195d1d4e08e93f48b23142469245518c9212ea163c1b1038509e629f9238819b04741b093f500cf1924182406380c64322032c1471cc9008e011890f1235018e2c590d080b3177c0614023919e01642a8802300ce018c1218245056e0b24032885b00ce232a032c88d03d2016447a855100ce018c2d18591122a176c163820711fa229419482d105d61d943a6827d04f202641248879225e2c344908f2b11b901662a88753019a0194011806700b20d9c467855110b650ca066c05906ce1c0c48588f50bee24842a6802300ce233c2a880630b4603341218409122a24145198207090e1f1c9c988a4819b23d42a880630b4642e448a4059919e23d42a8802300ce018c02c85a3048624540f48207081222941ca83bf06523dac482405991ea0fb40118851019a0194031805911b20df43588925234a468c8cc90171d6606ec25f846b01c63592492c85b0aa12366011806700ca50cc46c911691eb154447a942a921f1544917875291eb233c42dc32b10b51d4e35d892a8aa3008c066806700ca24942a8942b11ea137448587530cd619b41be891b119e0f74888901d0626402a3a9c0230e1a24922a8c4e71249008e192942b13c224ac917891b1482242c01186651462138449289050cfa009641b87c91aed008e4f0892b245e246c520890b064a50ac0668063004600945188409124a168c48a82c7274e25cc67d8a3311fa19142a286470aa246ec2f382c90f9a24844468267102e16ec2dc824b0822237448787530a5e13f2520c32509b650aa519c395077e48cc48249e1864a2784518c4e7285528b61ac825693c31aec49242638c922554131922a938f192c1a693c08837106c77292d323c1106e97f841b1dad263631c85788b6f47148df85b72289262697085190d3211624c2c6910c29026e0bd809a930709c479145e187a60f3c2f092bc930310fc02083ef0706043ca1f83a892f73d9c8ec843d239113e627c8471071d25c61ad834e904b196c412445d88ba10ec23d936d013d25b65fd8bed183250446114467a3da12ea232c4652062119c81a446588d6119481d49678bbe185a4adc48b17e1255e343864b12ab128424f8034882b3c3c20a8f11087e40e24a7c6b50a7524f623184809273231460b4937926e06ac0d98ff8926f410c7f849339c4a05247e0492f8f3a0002494c7530a85248e23990ca923f023482b491d8106353a1a4c3490501244e6168c59074231b2480d2670cf923be2d18aba91db19446f748e988921e3a470c3172155236618b9024919746a4925910a918b4c7457548bf86be07fc18548bd8a22187422a80ef089d08362f1820d03f643b245cc649092a125ca0e8072916f0e8c8fc81d4916b11c4939803127b5113e22a92e7089d22c66378966880748cc87984029143031c0e548918b4a151c8ee488b8cce41fa43ecddf26b91f8e00c93cc8d4b0b2467d420d841a15d22f8c249177908365db820d0af90cf60ad84890fc64eaa038c3ed00e1059626a84dd11420d8c1af835b04de1a940b28a4b10fa291c5208c571465059626a84dd02ca4cbc5748ae515b619cc29986b30912056c93086df0f8e06fc2fb92530c5e2bbc27a841115c5059626a84dd0be205945f88cd113d62e5c33985330d6e0cb40ad83671121059626d84dd067a2f4c5cd89ef26020594196853322ce4d7460587690b4e363219ec4db09ba122493087c70fa21f3c92987750ed220fc19e8ba51726277c299832d22ce188433e85a711150cf6169815b26ba0cf42788a7306ce146c73445f189aa13746078bf9184a482493086730a661adc0ad87c706ce17c2352c36306be09bc34f88b119a24cbc98086bb09124824930815b0f8e494c3ba84f10d4a4d6a458c69f26dd22861b1835f06b61374450936f09b610a426a8eb502a614ac4508cd1265e22c45d28bdd02664d741ce876717da1c7431781bf02f922c645086bb024a0de419a8abd1f81228629b867306dd222e9ae8b9e90fb28cc4cc832d14a521868dd84fc83330664894484f82de3ad20ccc4cf0332357a425c87d1831211631e86350c8619240f1483382120502417c16f0a0505d608681749057122c28f84c0904b197432b8b7a80ff06ac03f441b87ea106a070c08501c11dee2319240836b00bc3bd40a18ac6028204dc1b50135203623292968fdb1004489429b88be0a6a072c5e501c91fae28a94248fd3141ca2743db8bba0f6a3e1c68527111e7e06b93b28f3b00e49f147958ba6446a130c02d04c11e3e2848b868f0f061418c45d58baa3702198c673066112362e9848c8f0b0d8457b47838a2627823bdc01b16291d760e4882e8eb70b7444540a58cc202923a9c507146103fe00d80fe84c3006413047418ba63db239fc94f125111de7928476888f16d422441d9938e303a06cc05303b101fe06c807e87a301441c4844707a11cce27d921e8e630abc2e387728e43176c2ff8fb28e334a3c8cb47098a221e0a307c5470b46183a382c3870ee11b162ef86c48dfb17841e283b7250e19142aa93f517924ce22d8c5390639)))) (q (q (ReplayFast.packedGroup 6 0x23645ec91670f1e15241258bd70816168c15f85be867f066426a85ab17aa2f4432d8b9317a6056c30f833f16852cc62d1940d17ad1dfea038ffc8c3f066426a8bd117a6122c5c986510bee174c30f87590c722f5c2e68b430a8e092416a877f0c5516ae5a185ab1486066426a865117aa1a0c43a8b39103a2e4c5e88ae1150a4e040f6875f0ed61bd45ed83670ee22cc22d5cb4314860664287868300b22ce4328811d06c2025c47e88b917aa095c9fa937d02a620742d54b3986562f6a2d5c19909aa2f445c98bd5067f2a1416a869f17b215242d5824b1f72122c19f85e717a61de446c876f0d720d9c37a4b3185a610745eb461f8bee174c445861f04aa1acc156c2ad11dd2cae245943c963b279c58cc32b1685214612587448d7f038c35f44178cd20c9c4284415882a105c0a48869963210e6434843b08723d22434d18d087e3d3220bc41710d210e421f8e1296333d3c8ce843d231d2c5693881a6960b04746404af984862b7411f4af7848608fc0258add81e601f256accdf24260f62561c3e50611119e07780b2833306645e74343868623ba011c02308cd247e011891e957f008ca2249578046255a4aac02312a9036601180d89173008c45c420d804608322d0c0230b411bf601186fc912b008c44a43e180460f821b8c02306e10cee011833a957b008c8da45598046156210bc023042d24d601189349577008c92d4aaf8046366a54dc023176d0a4e01182928ab7008c2ad4219804608623c2c0230f092a660118c6a8f5f008c3d74a8180462b5253ac023155d297e011941c94af008c7d54a5180463eea525c02321d929060118cfc9467008c6ec4a31804637b24f0c02319dd0b2e01182ca8df3008c37c497d804625f23c1c0230f051c4e0118712928f008c90c46bd804647fa069c02301a500d60118034881b008c8f643458bee097c4a34199946213745e88a3103321a0c4f3840d145a27841a2440d80461a0c0cc8bd51462193440e8bd1090e12a43e3925311f219ac1c688c70cf21a7c1e68bcd0746480c09286bd0f82290428d852f17a6034c7ec84ef01aa1034240434580461774335838d118e28cc1a24a418f523f547ed84bf1efd28c60cc868317aa2f6c5188a2d15c229045e88d770fa21da47a18b429483008c3418a2d0bba19cc19885331a6e231c519c62f0bee1be42249214945b194c5164a3193ce2f341d184af0f9a1fdc5188bd125ba2f5c2d192829463183c5eb916713c3146c6758b42928f23bc359481d8a260d7443a821d01411836011852f057a50ba131c1590a5e098a1c7c3a313f5030e2f280c283330e3c30681988da714bc98a86d30a011ab681e882683330e3c356881d0a1614bc0cc481d871e207427446ad8d5a2f3a49fc0b301de1862495c2d520fd1ab6356838f0a5e141c0ccc4e90ce60662356c38f0a5e459c5ea86ad103b008c7cc852f10391ab65e68bdb17a21ab45eb491b9a721c0a47ec65306c20872445c5f70a5e243c48d881f0c761e546d793148faf0b542a4824b06711d2e7f78f868e0f1214314917326291b1e63992048c1b14bc36344f18046418c2ee82cb0c3217dc3068292884b0ca462b438f979e2e4c1c784250c3e1c1c5ea84f10e962f4a278c51109e11d2e2ee8ae117b22a140f6824b0da20e5490588530122102c457874b0e891c1e30f8bd517a6122434185dd255e290c0ad8bd9150a16ac5a1461f8046418c2ee85f70c322784410881e884b0e3c2888b93084a13c65e984891486056c93087c70fa2494c38f84f1258e49a2212c5dd0156002c16484251dc21ba22d5c2d50a92092c7dc833f0bce1de469b880b0cd22f42246c5491f71114e0288da8871f114c5e642ad855a1a0c89e838f19e1114e2468453186e30e41748c3d175216ac24584dd186916ae20885ab187650348b385df0a362a6427791791ff916ae2a4841116b20b54333880b0e0e20549b94453891a0f342d582e90c3e2f4c01183a31256251c3eb8c4f0bfa114c44a861a8fc303bc0d247d789122d7c2a382d51115187e5d6892b176516ae33c8c43175e122447e857f281a459c3b887590bbe146c9c78c4915364a14208824b09de45548a387df0fc216ac96e87d7102e202462091510b7e4ad4087861e91fb008c5d78c43091224fc3358c4705d23124208854d11fa0d1428d84ef0fc2205c1c685bf04962a6c2ef931091fb008c49f85e711aa148c28d815b0f06295a477cd9511fa1e52246cbcd17a612345ea82e9179e122447791670a362f6420884ef0fc2503440b85df1ffa2a12477c48907462f6c5ec88ef17ad278629a88948e5710446ac448d975e2ea45d68bb5074612242468bb308221cac5d891670a36495a395c3a30c1e168c5d586730e5512365d484890bee4b643e392531a6e2eac3078bb122ce5064246492b88220e8c24492d90f9a1f1c40b925311564e7c277472b88220e8c36c930d1ab113e62f38d36894700bc251438f8c760e3c27c872a924b475c8e884ed20d91bde01186f702da341421385d306960f842e787130146399a1a3c25f1662016a131c50d00460d640b583471a020464131492186ba489a459c02312aa497c01a434780d60b741ac816b11660d1c68a91f49237141c29786450c7213f42e1890e922b0b9416e8120921f14bc359490b8a16333a482c3a3179d23f62ae926e91eb) (q (ReplayFast.packedGroup 6 0x25604a81b515c102560da81511a2606d433c8151026616ac0c790e50ca2176c58688ad066a2a145ec8bd717262a9c10d824b04d6089c04a460b915a0664305415182a21a942d5c1b50da905460da8bd9036a16ac0a88a848b5706d4521415182a21bf42d58133036a143c48985db01b202d419483b70cf2026451d8433066a218c5e94a3b8042176c28780d9154e0edc01a8cfd06ca5022489c1b5179916ae0da86fd026605442ed83b70cf200845af8a7b14762d5c10f8aa7013202d401a8c95000204042d58b5b0866104419a8f4c8dfb05446a0813282a305442d181b5122505460da88ad14b22a7458e8c2d0132313c37e8b5d0d7605446284b1d915a04cc0da8d410dfb066458e41b5915a06d42d38aec836b16a40998651115a19e45da8517036a177c1b18d2528a22cc20dac133176a145c328867900422ea42ed83b701b21bf45868477066a176c2d388ad00422a9c1358035036a10cc60d8be7284242246054bb598e622b45d48d150b4e306c4568a4f026635044568df117ce054404c8a9082a304cc28785db0ca2514406c83b70652350405a88ad0cf20d9419a815118b22ed47a64d418bb60f144c3920b26d24942689c3630cf2144c69286d48267344c09986a50da9348e28388609a2704cc639c8ad0d4a2eca099c13315c204cc5e788ad02662f5c2d18b430652244c5ec877f20ce15343af9393090e31cc5e84913915a066459841338b4e22b457685a70b5204cc34488ad1226144c1ae90751825244e48985a71a25244e2d388ad169e0ca41688bb31836419c9bc8765072a0e7440b928717ce15145c34425873a244a099c13315c2109433c813321ca2f3c33c86d5031e34e42898b4305a22e4c9bc8c57072a2f4c94388618c722182212c133179e04cc5a186d506ca2e4c3bf901f084a141c5e941338266169c4568aec826704cc69185a71a260b4419485a7115a19e45d4818f1a722f9c1ce93789a730084698c8971a57261c3018894975316a44568ba89a4b407c0c74d238b4e22b45a74133915a34542d385a91a260ca435d8c1306ca307c5cf864f0bb61b8c80f8133084a141c8e54d158b4e2d3a689c8ad17e9344610d82269a1717fc06941fd83fa103266cc153030122b666c88ad16221dfa476c5e511d9342602c888127ba0572680d21304810cbe1978d4125963b1257fcaff1d620fe48cb4cd999b2176c30a85ff18df00846374cfd82da16aa67aca8f182a092c5ce4cf3865627c266cc0210e0a33622d5c50f0926444c281852d0b5533c6938852f06dd33be092800099cb141c41748ad915a0084382c5fd0b3e1ebc3824ce1818a08942b24cd98b523d72430c6450a5e2184487436986d2090266bc021071a31ba4e2c9c50245334e05384549987013c02981a8995f034c63ac2cd19f531ce010833118df225467d45378a66150a0f8c53703e10cb61968f6a98db4a346bb4a4b94962c3435d8bfb15e6301c4358ba49497049435d8a4a98d70d8446d4a4b80022a7c8fe43cb8bb6187400d83c3277a292a06cc01b0796310c1db864f004215d4322863f0c72036208ac11527e9292e2ed80210afa3eb45254c59a68e1122621c0210afa15dc1e58a9a876b00d454d83b5250d2f7660f85a717b931066098bf317fe30545f28c09090e30ee2a688d49873304c5f98bff151e30545ce8d770a9a092c7d087cc9793514c2d18c0118362edc2708bf4976f15245488a4f1aee1f343da8817170e2f9c2f98099074606fc2228531176b10446054b87912e17745c388bc976716a45d44bb18b4637c25d7c68910392eb686b804508112eae3448a2c9753304c2d38bd49003225c2ee880111792e1e2f3916c96f722541204b758592351a5b1d30f0ad92ce6283869c96631aec59c460b9662182a59ccc4d0b4e330a598c5a30b522c7635d8c508b2316449d69112963320bc080850291f3174c2fa861491ef186c99d94430b25128624f84a1085e05bc28048f38bba22f23dbc65311261eda2acc11f0ab11cee39d854291d317744c380ef08fd236634b861481b3036425d48ad8d7622b2458c5ff0b3d22b65ee85a91831156608b8034825b121c096449b89361562420c101024509e613c88ac8fbb12247f5935c8f631b545ed477f8d762f723b4cf210cf91b5635d819917b9187e2ee92ae81871444061460b8d763132304c6090c16034a1b6c36d168516f601d8d8286db0db45c945ab91624d1a27ac2d504960b5a011d3a900450ab62fb85d3055a09520ccc19909c6003a278d39315f5110e1259050867f056c245877e85b30b4420e42d78822122c0ad85bd09e90afe29a84f0801f003c4f34151911614bc474400f83321354287865117aa003c872815111262f6c47c8bd1150a2b8432d81ed05e61da4420867d0b460b5a0a8cbdb057e177c00790e517aa066426a8bd117262b8432d8b3110f9003e5ea81990a1e16ac3418059057e2f6c58e84d50a1e1a0c02c8179145a2a143288359043a056434f8bcd0132054424988d9262a003c8b38db1016a2f5c4bb85a31e2905465428bd917a62f345e888f311ee2d0c4bb815105af1ebc5eb4151891610442a4865b0b4619f441b883f0fe61ec43ee881310521b5482e9283088647c482688ab05ae0b640f7839b02a2118c0db92aa857f2f6c58c819909aa2f54542869f17a22e4c32d833f1116) (ReplayFast.packedGroup 6 0x22a40a888d30e0922a62b78477012a3ccc33e88370ec219e42a5d06711510e5e1cb854b0ad128c60928fca945b04dc3d4901691534cbc454870492d70d6c537496780aa23924adc39f13d1231e04b8a74915b177c32048a5824604046ae4867a3723b041f991b08adf514c2b74825a7c2167a37fc05507a915be94986fe892f192424b849514be0c1a28ac51509761fac0dc83950ade0c1a37fc8250d1228b40ac87af0dfe219a412c6ff114a25b445688970bce209433c86bb19a23d749908151180e1e245d284870a924f5c16a9010915b025433c86bb19a23d749908c070cf62fb2452d2dd10ce225c83189870bfe2252433c09510c319e435d8cd11eba05444fc8bed0cba0cac36346ff8dfe1a240ac8a2d0f5e135427081510d76025441286790efe3d749908bed13f2152438491268dff13544b686fe904f218454346ff904a025433c86ff012e047445c93f5072a1aec7ae932102a227e4311870986562c9a37fc825012a19e427086d50d763d74990815113f21524195867d106e1fcc40991dd170e2fb232dc2d5164119661b08aa282ef05dc269462b8c921fac0dcc2df0ab206e4540460d826e44ac822420f92b62fba0feca41069d01ce08e807327ea083c0fe428d851a363a1d5c031085d005600a879307550efe1df92508c170b244b34095a8a60252291c5a327d10e668c19181230a416c0038f4681530d8c054820086d30b242ef835f110233740ff8368812b182c04a432d863237f206cc8670489025606c80950bb64a64010821b195d09ee2a684110885025619680950cb2036426d8d3904f60284609802113e22fcc5ff8b4d182a4c0c09b854d15d60b743d4865b17ca18346048c1508222fcc279835d1882148c28d81530f062e3481f8033086509ee38483cb022a02541f689f118262fcc67a8bff169a2f945ce8c15151e04dc24382d50a9a41fc37f862b104e110c1cc874d102e1b5c3ec843d04f616ec1918d0f1a911c262d18be70b4604546008b4f173e306c4638bf48cb30cb404a80d909b6196469c8bad0e122f944f88bff169a2fcc6098a8f149a026409b93031e2e0004575858707ca1c0416e83590ba23c2a384c32d012a036426d85a31802306c5db8bf48cb30cb404a84db0cb227c45ff8b4d17e6304c61c81370cb7160c78b4659812a0cb406c84db17910f2e5188ba11149045632c865a81b30cb404a867912d622b432785db161a036435d86150c3a097423a847309b64a94899870902ba35541e5811514e6292a08ac021147503662ed80210a2e43041df80d90c8a045454d4a3b840e1e12518c8a50b4633ca4b5c32d012a19e40108801115a176c30a937704ba2b3c23a84730d7625ac10c8aa701760b9411381cb06fa150c28384db0f522a4a4b5c6bb012a0cb445685db0c2a200456780b309c2193c33c8a7309b6292a456c32d0d763d742d18c1e914b04cc5a743c1959e4f9a172c2e506b2081c5c6810100d504ae0958304865b0254270832c875f04741b080cd060a0f041d78a808f6f2d546038ba50dea27e23c4cb09152d1c862ff897c8b631e2410281f70b6116ae24c816924a90cb601087050b56144c33c80210f6e193c2ed872112d649ac67d861526ee2af41ca81e904524fc434e83610d764cbc668832d13f11ede2d58513012a22941b089e509b622b416e8a3106fa50a43db88b10a7528c62898021157a22c41be87b6915b02542d588a5115a136c41286bb16aa2fec6118c07174a30645f688c7890e152416a9084915b279432980210bba225c4c392af27fe17fc1bc8abd280a4fc41188408914b025426d86bb180e2bcc5aa930317f51e261b087890616046454045b186c2229454083048b5716ac94985ab115a503434c85b112da1dc42fe93e7281a1a6433882dd118e28c430d822f116116c63b885fd27ce19c44b682dd118e338c6408a31105a16c418c496da5a21dc2489c32b147122b633c936f0b5602544568689145a138435d8a9f17da30641ac82dd17f625b41d181e9095e1bf43e88b8d0e3e3362431c863151122b604a86bb174a30645aa8c2305aa15242708b550cba2fec26d8c071aee121c83b476786fa1d9a431cb9700da2fda430cb9500da2fa23b3c2dd06b2338c3b9834e8dfb0b7c56145ab804216ac33c86fc8b5702542d5926b03d225ac1ca8b11214e19e40a883291c451bf6382932e8c17138404a45ab812a1384010870514ca00843828f1b0042182c38288610652419c3b387cf0b5602546bb83290d763dac43183a30df9218e26d8c6490c30ca483387670f9e35dc04a82d106521aec9bc85670dfb136c654460b80421c142d5860b0d762e145c7941116d1182e35d8a7f03da2e122d5c09509c21774a06867919a216ac2ee940d0cf24cbc19482d10c160e549bc460b812a32cc46e45ab8bba50340a8c6bb16a902560a880950b56081c67c863919ae1dfa221c2d5088516ae3058151915a025416b802102a22ea42ed82070f0a33e4323905885af0d7c2ef888103fe0b2466e8d01054105460a885ab0b4e025445680210a1e2ea42ed83b7040e2a9c67c855900d613545f386bb169e293c60d8bdd173e5084600886105aa0b5c605465b8cb619745bb45ab82a2169c04a88ad1752176c10392010962435c02a8be7149e2a440dac0990001054645680211a622002099c32b13e5))) (q (ReplayFast.packedGroup 6 0x24643818d370a660ad455e4215812a028410a832b135e277c4f4824b074613e499a42db8d06187a105c1eb004a11dc1058f5d012a197433e88370fe613dc26d86d48417025432e84770cfa20dc3b081eb004a082c10ac0950cba083633e88370fe613dc26d81988417419c57541ef8d762fb20f5c02503d6017c105865d012a19e45f98a8913d60cac33e88370fe6204c82e81e919a234dc2f393d711560924125840b172e04fc1ac82dd014201ac9158ce903dd016634180588417017c0f5856f0cba02545f989eb065619f441e81ff06be0b2444085df19ba42d411f82410bce25820f7c6730ca60b7419641eb8cba025423b867d106e1d84a29805f17e62a249c08ae480bf1354012c02516a207ac2b78115004a017c5fb8095118219f441b87c91aee300a0f5c02516a22bbc23b80950cba0b4433e9237106d07561bf86f882bf066461f4157854a089a07ec15905ca0862012c05f0cf213a4799805f012a03f45a3815111a62d24341870528a629e4012867d064a11dc0ab8b4d0bb6081c0c1810b154e110467190d7122602ec5a287471669055e5a78b490c1e0e8c1ca8b450bba23740858cb281fb3ccc02f80fd064a11dc195856f13d627cc4f6848728a615344d7815719e6081c0c18ce3072a24ac4ef41578a9a121c30783a3072a27a45d583db13be102c22140fd9e66025433c867d106e1d8407e856f0a9503f604a8f330cfa20dc40987610fe61aec02f815717de30044868c070a9a514c341906715ce03f45f081d517fe31d42ed820703063eb4725810b043202ec172885082af0254799867d106a1f4c3b5883d100620dc40987f30d76017c33c8157004a057a0c1c5db2401057e668890917ea1a0c2a685eb28a62a240af8bf30bb625cc10c8aa70bce0b942dd824b172d057ea298a8917ea15344f5813707da4174311815f148e2e1c5ef8bad01321ea478a415f83de07ac09b89071206194c1b0881d04ae2e5c5ef82d504960e6c19185bb1a1e14920abc0950cf20cd40ab8487145a27cc9cc89c282af0cd451689ea8267176c82c87848217194c63540fd8bba4abc5c340738416042c106405f812a19e4454811500be4c845a88965183627d4601832b0cfa20f441a88030ed61f4c2708bd907ba183426284c706ce189428d908f0b19017e454809500be0c9423b807302a2138445c80fd02be2d3207ecb4f16922d0c1ee89cb022a025407e83950c461fe43d28405029212dc3d48f8081fb2d245a183dd08ee0c9404a80cd122603f43ff87f31026188c3dc8133168a179ca2083da81fb29e40ab8b4916860f742a689cb064a163c2c685e7026603f431187a10ff2101438e814b0305055e048809911ba2d12099ca7916860e7c5a285dd11ba2eac30c9213166a32f4125914d07fa3a6207ec8d1119a1fcc82e8623072e07a402181eb255a338c39b8b350d86123c098815705b603f2039c477064a1aec08a832b026627e445c84e100e6057e1038a3a80e7153435d832b13f227b423b832519e61b541ee8073072a188c3f887750ffa163c189830f0f32122c4f78707096e32044ef4073865627b41ee854d08ee0c940af87ff100a01cc3ec8629062213120afc477064a033419589ed07ba143c2a6858f061e0c5c03987d5098a121424584bb13de1c0408b931502de40a45d5895a80e7217c3f988290f72121424589e90a2a27bc48588dc80bf22a408a80950cfa20f4401805f00e62d3c5a4854d09c2057c5a1407380be025445481150cfa20f440184e10bb62a9c10a83c509a201cc10382d721ae33e42a2863f0c820d64135875310a2057c5f38a91149e508404c8f3c90a32a2c5f08a490e8e2e620afc3dd02be16323a9ca85179a290c5c987478132092c79e44d1812a22a402f82150cf20cd425b8fca842b045433e84e10bb6480441b87610cf20cd492881e918f646645708aed07ba2b9a02fc0951152045433e883d100620dc3f9805f169e2d245a68b8109c22d0c1ee87b90b1a2d142f3889680bf025445481150cfa20dc3f984e10ea61b5410a8623072a017a10ac67d106a1f4c3b5883d10063d744f88bff182604dc1ee854d098e1634306851b1f4d017e04a88a9022a19f441a87d30ed620f4401883710261fcc35d905d0c461ee41cb804300be22e4463405f8e8e152426888b900be2a2c5f083db1756102c4288b9880bf17ac1ee858f00be08542928b8713d1149609b860d098a131c247848b037a4f0c2924753812a045433e88370ec21d4c2a48a4b10de2bb49f289f290df20f44018835127a21bc570475398261d4c575486f87ba21bc2c647538a9a24f2268c4d10ea5292e4f693e515cd17ae2a685eb07c61632437c5e70fa61dac4e1886f026e18342638367284d28ee67c85db043e15546888af880e7081c03949998d061b12489c913133124f641b8761106a34bc9c9492187ba453a485d3410a61231e5f38bab07b650849fc48b98bbe0b241af86510a1e224ca2883791a1218620dcc649037120ae34489208fd71a1c48542bf8a5e0afa37dc0e912790dc6330882a838b00ac1b841b18c8a071204bc0e7036101ce463809700e50ebe04b83ae868f0d6c1a344d1812e22e224ac19918990f9e24a87ea853f1a3c34582a10df60a7a0e9c3f703a50e4615b83e686e300741b84007836e001a0e2c39109a106c60d881c49153) (q (ReplayFast.packedGroup 6 0x944ac886503ce1b7c4fb406580ca0b746408ce3040a024c452413d8a1e150a049c0650a1e0b7467181f7162e194c10e8767058a019e1228ce10ba101961bc8065003200a406081cb0e46048c2718065003200a41bc80c103961c8c428812280cb3e34033806501260c1431e870d0f02192431e888309d1024e0328067027a34fc04988a106f24d04292865304ae0f941bf887f044e228426e8d3f0ca615041bc9341271a02f429f832f0e1a087431d824309fe07a4307840f082a1e1433d413d80ca019c274813d040e1af4181863d09e504f603280670a820de432987b1027a16bc012886501260fca09ec065017a019c2748eb50ca615044509341271a06fc1e6821d004a103c21a89f680cb0194182863d0e1a019418282e100ce13a499883050c7a190c324830b06f2194c09e8009067e05d412b8c931d5e156219fc52b09a50196033833f1a7e024c03245af8d0a333a032c33f09ba1c041bc80650b5d214e3438b38867f019c19f820711ca0cb4848433f80ce024c3d8938d00c9019e45c80668373009419f40678a1e0de432984d509c6214c185830500ce07dc10382050c920b8454c81b90f620504672821d004a219419f8855926604e480984af1c79214e271850f06f212dc42988a12682149442a802510ca41d41f987b090ab194c10e485389c6214626a850f0ca6087401283790e0221940a589f6907b150c9c783928e471c8c044808b027a00247578854906b2fac6f98df71ea91ffe41a91828dbf1b7c3ff883507ea0fec8d54835a042051c84945af86da279c0a5c5af106a052c0a38e3c906b3fec0a48e62904f4fa42d2884a80cb0de41f980650011204e5de85f51a7920165138cf313ad1ffe8bf83f523051ff60b88d5c8dbf409484a8147230d0cfe51589ab144628944f18a27142a0cfc4df448594c22eec5558c5d1912121404c815b1e110e6e1cd8c90886b10545dc8a5d18ba1b7c634433d935610d451289db143a0cf44f147f9999a31f464e941119911f6616a824b0bd20ce23dcc5c124551e9603d82448a97152c759908d028a405a3d0c97f00fa011c1854789a05e0fbc81b449b893616c2346c39f07422a82279d38d110501961cb84f300c9149634686870d161a140ae94050a491e164fe8a03282227ea3bac775065d1e069c6893b26611dde979803108651dd625b8d748ea713b476f47479f4a05147c3471994ce32d45e186df19210fce3a3871907e60ff48db4747a35a3adc1fb91aa88d711ac2308ed28e5b1cb43c08fd68e8b00c41e945bba88e16ea18ec40f271e0c7239bc53b0a851c6675c83ef1d791b0e2e58e8089a30c5c0b3c16709a21b0a383d33d159110d65118a250a3e28ba032c43500ca051c361d2a11c8119ee6178415140d123e540848e80cf019c25d462584621d0a30fc79b247a035c7a7460f96ae30cc5d385eb1325183630685850b0e466a306d1030b0644322f5cc331856147c61445cba2060fdc88345bba62e0c2a2b7ca07140627fc4fe867b13f5156694589aa8a97216c43c441b88363a3a292c459081d1456018801f024513e6472830a84ff09fc94a41e3815e03140f144f7a1fa417220dc41b07fa0fdc88c441b911a44820e3c0df038d0cbe197841a89e70524268816680cb01940b344d187fa0fcc819415589160552257c14927610ece57f84ae872f1c641cb92a91d6106e625b83b30371131e25f919a895f3acc8d183f72331124e3238392891f15641824485990604dc5b843c584962aaa1cdca6717862e0c19e8cb4872f4a041f78eaa82ab0f740aa409380aa024c0188122865b259c18541e78926079c1c4850282870acc35a412b828604aa189c5df011a02242e5829c83e70e7c48240bf817e07ca188c8950c310c3e2398894841f13cc10742e591d2251a16dc4fb25dd06e60dc830483cf124c0f39112841b0e8c395413fa71e057202fd21f0891009602f8b5128a6083402f802505b6176c1728151168a0cc496e84db09aa34dc4ba8b4f16862d1c2f3813f0a9a0e745a584af0822464c3e642e58bb6418c45e8987112e4ddc166847301a50b6e02f802502a22d3426d84d503322d1c27b83a123f1083602f802511a60544105cd370a661e0a0e9c38303a507ae921934481fb081c67c85530bb62a9c9008bab01fa2724035405f8416025432e81eb118219f441b87c9004a017c5fb84af072a08340c18c14841b0e8426d8bd88417025432e81eb118219f441b876115de230483341eb841608340f5820724a233e42b786a50cba017c2a985db154e009404a86bb05b647f44008a9f21ae000402a8d9885b70e5469b87030bce14a416d88370cfa0c9426d8af685b715143e48813170e16e469184af17be10445f8420d8cf20cd423b80950416009426a8a30841719e401281eb0bb6193c586891b09b6063a0f5c20b1eba07ac10580950cba33cc33e88370f920094252867924c2302429984db0a0e2382105c20b28a607ac01280950cba083417285490cfa1b1c41b8813170e07ba106c65d041a0cac69b85e709b606641d08aa51ab21224205813f13dd085644a89868417514c0f58025041608547ae802503d6514c105821505b60b961958df885b702842b7865d012a19f436388370fe61ddc4098623072a0b6c2ee8853081622ac3a287890bd2508216dc82717d9085616d82150662) (ReplayFast.packedGroup 6 0x3fe42583a10a950336103930480f72d141b58b9480cf164c57c4065994a3c9c2c8402d8ca60194289821d005a0b746718893105a1d9c3ad816b01a2019c26d873680cf0b7467182c5018a07dc3d08066805b01942898653043a00941bc807b005a095c31b870d10ca51245e2402d80f6081c0ff8065063603fc2898653043a0de401280cd09ce0ebc432813f005a27dc391822d06f2219439184071f9a3edc7e786bd1fa500b6066807b040a04fc18d84e70cee081c03283af0a26194c10e802510ca07dc0f4837902260bec0f382370c3a186c34585e70f0200b43fc89bd06aa46f424f8957132e151428d86a9109a1fcc5f585f30ada0e8c5fc43558ff226f44328cd115664c0425487c710922c9435441e7978a10241c5941e827f01942898653043a009406684e710ca01ec10381ff063603fc1bc813f060a1d0c116815f8e4627da09fc0cd00ca144c03d820503ee0bec09f815f030a14fc789895509fd057e4f2820503ee144c471854312aa14b444a80d311ee1e9209fc0650ca60de403d81ff06360334089813f03222794289821d004a139c4328c790a7e057c11b8bc50e2a347a0afc1e70c360084390413f8a2608743bb8543027e236a066c0650a26194c10e807b040e07fc18d80ff040a0f04066870d09c61ab431d863d0c720f34182815f06aa16c41c987850a26069427d854282bf01942898653043a01ec10381ff03d2081418d80ff07820334271870d0c7a0c1438383cd0c7218ec0fb83790b76057c2d8843300420dfc20a856e82bf07a438383cd06f220f429f815f0726103c1978473188e312450184950bd217aa0afc3cd03d20e4c38383cd06f2103c19780d108e6089c307815f074650448d791b30d4231520afc15f187a30dc5ac89fd01ee30d2066c379004a144c43284e9023a033418291f515aa0b3c0a9872313c628ac51789bf193628a21e0c07b040e07fc032831b01fe144c329821d040a0de4012887f10ca13a408e80cd060a47d456a886d059e054c39185e713c628ac513848d137d0c6e26d80650a26194c10e802509ba21941bc831b0bba095c831885302ba2f142d8841f24261ba218dc4dd00f6081c3d880650a26194c10e802510ca13540ff8c79040a07a41bc83cd02ea45041e2831b060a044c1e081750be647e429143c19b8a194c8d8802109350c6e10281ff0a2618f417082fb0a5649c48fa407b86f201942898653043a009418583030cb21924321863d05be21d446d825720ea1c3443286df09d201ec1e0815708da0c6c2db8785830a362a2dbc5130a86449490884fb09250c6e012837910ca13a418d85f288db01942898653043a00941bc830b0606190c46d825720ea18f438688650dbe1964274807b05be044c08c85b10f0216da18dc3ed0e02101c2498381081e03442398227063611b203dc6530c8621d432481130cb2144c4f287850a861ddc2968a0901a6225403d82468f0b279431e870d023206440e487850b620f54010885112bd1e160168d0b10d91dde289854312b249c489246df80ca144c181864320ea18f43868653043a009443282570c920de4295877709b60c0c324863d0e1a191c32c8025079a1b7c3d8472392663df22f5c5eb23110e66365901320b603ec1cc45eba04e052476145bb8f4216ec43844158296064429f872307e610542f547078a96212c1b683a10f091ab614680b1008a1ab22d5d14121a609d47aa41e783ce1c1c8e1452b8a5616aa286c16b0a1a127c215850290b703441be45b78042023c0468379132a21942db43c599320f145dd46ad818a0362249c64909250c6e356831b0ace46ac687910e8d5b46cc2b390da88db47148dc90d91a1e445a18dd0b121aa0c6c23644359096152c9f484d10a8e121c33286ac86ff10d41bf91ab07f646da21ad1b9086a4702428cf59238210fc8d847859096152c9f484d1090e151c5b184aa8f0316c491080c90c211afe01d86be8e47408c75f814923091b7e066839302ea16c401091b08d7b161c33f44d1980e2d241b58b98819f033c20092791da9106e2d385a919190e5e1cb84d1083519ee76091c107ee46e2196d44d053105d60ba832d192117ce0128c168ab34dbc54a809917d5152e5348bfa82af091c0ab82428a4705d49e4898b19950cb61ce83a118e105d61cf83a118b901de44f824b11e1019603b806519c608140ba412b8a0e4d3a032c06509ce514c09589f71bf204ae03b8065065a081c03b8523025600946688525a64221946028c2516a6305c54a8ba319d6152412582d50d420ce2095c06500ee0cb429180ff06f2194c10e88f918c208dc2a0812b0126152a291c4db00c90cb619684f900f2102207fc0ff028113ce6568a6d158e31dc2f98c96825704ac0a5440d8c8a04bc20641e7a28a458c1398f588127212c291886480ef1384032c0650f4201dc04984f903fe01943d08077012613e410380c71262484c29280f30b76079c43f833e886b0fbc8d8437f87ea0fc48d6433f98c2331a0f3c4f903d2194c0f3825718c227c40128a2b143a504450a41e782ea1ec427c812b0ca6095c63083cd004a219436f417585ba2294640412b81fe4cc2049c0650f4224c406286530a1e024c16e8ce3069e2c5c0fb821d04cd024e03287a1025613543d484e30a1e031c49892130a4a03cc2dd865319f6095c10e85430f62))))) (q (q (q (ReplayFast.packedGroup 6 0xa84026822d027e2eac56880ae80eb0b740ac8075019a081c09940cd80ea03343298689005a0ccc40e85f2819b01d41ac86890ca6174c46d4075827e079403a80cd03cd01d616e8359066e034403a847308ea060c017815f0df9079e2e983590d1219042e9802d061a079c2e9802d0a2a2eac30e823b0dfe1022186d34d00d5079e1ac86530ba6214c5d5802d066604fc0f38c1719a24c0460e86cf24c21f343fb92830b4a2f6a0f3c13f17561dfc5d9886083cb00b44b0830d03ca08d430d41e5827e0b741ac81590d1200b419983170dfa079c12084d5058a19dc53781e52151079e66e81e6862f174403a8b7a861b0d6432988d90439059e5138b83194e312c09b8166860f07ec0f282f986322e320fdc319245504fe3448653027e21d447c813f005a0ccc94980250142305a09fd45306b20b7409f860114de09242f388f9004a00b4199877324d62eac6ae8153182e4dbc9908559030220649eb413f8c1623e416e8359027e056445881e3912a186a039c2070882194c1af85e300e6405410181fb0786191431c82c303c60cb217bcc531862104462242c1974a0b545aa422d85ba07fc12f8d47058225aa0f3c22114dd076e7ab8824837300946108b53152a01b45d141838ee629ba0afc78f0ff904fe1128cf714dd047e2ab8dd70e9e166203cc4750a7501d6068885b1469019e3a38e2e80cb1694941402d805a0d7c1b0869b0d320194033807502be01e408f8987077a0eb4166844f011e2a04183823709ce1c4434c847304ba109c1dc835906f20d8409f84db0f521c8c6fc833c823f01d40338065005a0d7c1b08699030610341e9811e8307138c03a806702be01e41e383e700ca00b41af83610d1e1a6432984d520c619dc24b8a810c960c1c0ed85610c2a170c45e415f840e33e4323830680f301e4273807500f2019c032802d06b20de4329813f080e047c26d820505ee19dc0f3411f860e0b7c0ab407980ea01940168699081a01e41e691e5040e055a03cc4e300ea00b434c806500f21f8c206916102ae194c34793a905ee24d426a867680f3081c10f815e80eb047c016869b06c20d7c032807909ce01d203cc98728260b349999369015a00740ab4075805a0d841ac837906be01940338183023e01d409f86990372187430a84db0f5210249df807904620c1c323822d00422a04249847304ba10ac9f58fcd06f20e2c0df82f90cfe4dfc38c42f987961aec7ae93ef09e508b68c38851222e409418b8b4483734e2c059413f90ca00240498fcb0656054203ac11f09ca01d208fc18300ce0194016836106b21a6c34c811f0e1a19bc31d863d09760c1c09f84150372515c90541b986f23f4c1168fcd03721ea4391422d845a3adc1fc91aa845b0ffc1f88eb8837327f41c78a02827f0c6c1b6411f805a0d641b0835f00ca019c03a87b10d32047c9059333065d047e3d8811f06f204fc7e681750836169c212413f8f62047c1bc91b10f6221840ba411f904e152c42583a102ed01d6033802d06b20de41b0869b06aa04fc012808b01120304432888503963aba033c02d06c201d4180811f00ca019c1e04177a7d22194004884b250641ec384815082bf2a9c9c5807d02ad01d6016830100ca0d641bc835f06c21a6c34786990ca6494403383e5023e0fb4273861d0c2a055c62d8231194201e490684db11ba210409181770cee04142da89c523762c6403a815f037208b419e88dd06f208b417c81bf0e324dfc60e422d879608b48c142f986f2150c3ff851b045a0e6c41a937f14d508b61e586bb27de10e463b41b9a36243648e08f59228a010c06e906508b9057e43b8865012610d471f830d02a1047e0168699023e011c1e2411f805a0c041b0806707ca01940ab4067805a0c04032868f0d32194c08f84e109c6135433b938b15f201f40ab84b303c10196016835906f221fc03288f9004a136c43287a900ce06e4203815e8373019c032802d0d32187426d87a910fe0d6447c802510ca0de40dc823702bd06e618386250811019e032802d06c21a6c34c861d09b61ea430a835906be23e4033887f0d1e194c17c830118b649dc0bb840700aa090c09181050b2505de012851509b6504c20480791082048c08283af03721494242406789c20196016835906be0d8434c806500ce08b41e9817687e7012c03e43d3840e08141e683d3071222f20bbc81310fe4af418383cd0c9218f41708177117908b61b0830100aa14542f04067805a0d641b0835f10fe204c032802510ca0de40c187b100ce0fcc99988dd0459105611b861c845b0094432837902ea3f32033c18306be0d64409887f06c21a64180938b17220f94135824718b623740ba85ab15290196016887f06b20d7c409802510ca0de434c8067096e10341af8359102621fc1b0869b0d32019410386150f62179c26a80250f520ecc42a88051456276c4df87d713c5019626a8813257a019418388bd0c920b840a0882f0e4606e2033c02d10fe0d641af8813004a21941bc869b03061ec4033813f045a0304010897f10cd019e347865305f20c0408f84b300ce1c42206c04b078b4e2c03e43c187ca101c0ab43afa7fa4d1c58c438b9f823e740a38f7c86ab08b425d81f7040a103218dc84b27d2209c2a586f109a105de274884f266205da032c08f060e18ac032422d8aa20c1a09fc4970975) (ReplayFast.packedGroup 6 0x2d6060807c812710240f34059801e01d401180cd00b20814049811d016a34dc3818533066218143f28abc816b086c0b440938a260d8418291f505c2050c93840598046003c289868306c2194c18583030232044c31e82df024633c4156869d00b2069201fc03f162d01d600783610ca6144c10e4059808a0a4411e400f804600b4007802300b20b7458b8ce3040a32041ac8075108220b203ac07500460164671820503ee0564049400f80ea008c02c8ce3040a07dc16e835902b21a243298509091e480c007867323b607c2007c0cd0046016416e8b1719c6081c6408359040a045c9c681f70ba20564247807512aa07a4691931509c214bc0ad84b7001e102c39d9229072e059c53e8a3d16ce2e242a38099073e445203ac023005a008c02c8ce303ee0564640820500ea0cec16e8b1706b207ec32993450eae34da03ac023005a480c05a807500b20b741ac80231902338c0fb8b1705f2081c0dc40b589c201d627480750046016425a8c8080eb008c329805905ba338c0fb8b1719020d6410e82f880b3008c016891b00b101ae1bb825480b30c6c90180cd00b20ba4011806b043207fc1af84f9009a0802035c0cd00b2008c45f84e9175a0c5a02cc0cd0a1e0164271833c8047514c03980230ca602d416e806b0932348c9a2406b816a0b741ac8159004601cc329806b0266082c183849107ca0be2035c0b505ba0d640ac80730046194c035820700ea20b407e817114be34dc38185330eba4e543ab892880eb02d4035807500e503f624e81ea816b01cc48d8023833a02d43298513112601cc05a819d004614bc13182bd071a206a011c0fd00e6194c05a83610a260674011811d05ea1a0c19980cd11fa068e40e8c9118e2329c6628cc1196a10446bb854d0f9a1f1c40b92530b7e323c8f740fd833a02d4011811d05fe4c1407e419d816a008c17f836100e6068c164819c834702d401180730346086e298852f030a0c341b741a380e602d4011811d066603341748169952a2d4c60e8beb1746083c6078c210cce09ea01fc2c90bbe220447a821b1089008ea298023016a0d84039803f00d6050c184403f816a008c039852f06c200fc11a87830c35050e29781690c9218f41254023816a0d8403985131ec2008c16e806b03ee08d447e80bb0c360d3c3c187170525008e05a83610a263d84199814303ee081c102823923ea49c4018802307aa0cda0a1c0b506c2144c03983090c7a0b8493882ad034502d61b480b48247089c2948142816b01cc19582ff05fa0bd41a98159016a048c37e85d111162e340808841008e09041668f1f112a233c29c8928824702d4195812300e613840cc8531262e1dd205ac35306560bd417e82ff00e602d437e82e905f102d619582fd05ea0d4c38080cd0666048c05a807302660be42708033086606648b082d7137e28545148a27135602642d2839f1ec50d4e039831b00e60ccc066833d85d2086219bc40909d1008e28784e100450cae0668333016a0c5a18dc88b0a6214bc28388a109421b4c27e83ab02dd087e31c879484332a545298b5317d630145d18c0f09ea30820b9c3531f1d048e03982070bb6494410d817305fa015480f84b902464a6463a802901a505ce1038cf90aaa01cc2ed821b044e1ea419980cd00d6087c4fb8cf924a2176c31c86470c8a348c0b9811106360cac0338021043213a2195c40708190c6e1b781cb0182168210fccf90c8e191492885db043e0efc20682411a460b340b981111536310c43981cb00cd0c5e54a8a53036a2faa05acc9308ce4ccc05980b50482031400e8226833b01642ef819d05410c3631d931485af2a545298b5318422fac6028c0f013204dc2088f10855b14fc1b7424b99e24c52116c5cd0b9e15742164213a60a00920f3c32f0331079616682168373174c32981b90dfe2c3428a41b98ba64efa0c1c2290c2d057e0af812e806b00d421583e082ef0ba4012415f8c8a28220adc4b7072504fe33886070aae16643038671070e1ad2099c5d304b201ca095c5f7055a1aca066c02500e617dc01280af8ba61852049c52f0a0e04ac4594075846a23d2039c0af0126081c67c863f260a4a4c03a807305ad02be016833300ea024c103930519f21514949802510ca2a5460e8c2116a630943ec8ba2812700b403a80af06662194425802511f2024c9f486bb0a8e03345f688b719a213843d8839f02ed03365aa8075174a0b04057884b005a0ccc432802511f24fa42a3809320f60c940668c11246a0e540bb40cd90ca033466884d50cb61342066c489258102bea2980cd0d0a174c08580ae819b00b419980cd182e2a545a9807517460b546128663064a30840dc854904961de419c876f0bce17a418f8c1d0426167a057c0cd005a0ccc5298c1700ea2e8c5a989f7064a23e460e8547015e4c0409987790efa1dbc38e86f5180a3ad469a81530ab20602099cba3184a2d4c60b89f728064eac12481531d6a00346028beb0dea1db43f987c9112235dc3d884e119a102be16a8c250cc60c940ad93ab0ef21dbc40586f5091202bc60240cd80ea00b41998325004a1a142e9810b0d7630645aa865d14aa2e9401288f9183e168c06687792756054c0ad93011d6a1da43db40cd8b462d5432e88390cf902be26a8cd080eb01d405786530d1221d2057c07503fe01ac1ac85df0592)) (q (ReplayFast.packedGroup 6 0x79c4068003220a3ed427d830b0e02412c49b81628577101c02584cd0992192c2b882bb09b21ec20e6c0db0376440c0e6853f20f907367988e81220e117c18680d5037e0ccc18487250f7e0734880847b00fe10dc21d8251a0964eec88241e781aa0274406830e839b117c21f847c8377036c18680eb01da3a0483e8309274a441c881845f061a03541ef410786363cc206dd10922060c6c79881e720fa03c406d83112209036e0788e8100720cb48838461061a348407a90fb01e23a040408061220e118418680d5018e10dc21f8337220243dc1c4842f0b6a036c9849397270a47dc0db832a81b709cc03082511b7e07348578abb062e036c0db81bb2096041c80441e7810201840f34337886e10fc491838922010cce03481bf061a4c94183879e865b443419690fb01ea018483e808103cf441c18681e6865b0204030910708c20c3406a86fb0f761e9c48e81bb0657412c1299008863703bc0758244862f4c943ce43119d0200e48838461061a50e2187cfb506164412186d10722060fd4885430b82f205ec825810125a90c262af84cf0e023ed2183c55f060b4e347da4303912a1bba16ac66d0cea13a20b6ca33123e253a01ac16d006901b616a806d06d61de43b7904485ff469c263901885fb11cc8dd842d250e00cc00f88d682231914323811085f312dc7fa42f584ee0204030845f24f90b8e17182f50f12410217ac3f107ea40b2171d03720660fec8144221826e1ea481b41df8442077c53742e1801e4cba16cd19f08763d4205ac01901690b5e52b83568587023c2ed8cfb061e185206cc33501b106a60d481a502024daa0b5c8f9004902ee0eb851305861a241ae90750422330c0e480bb011a174c10e816b042e211a0b5c5d302d50b0e0eb82651a6631e42fd85d30c2d08460eb800f04210b061dd818e857f0de40ae42bd83da34ea15cc00f0669036e06d894c81d30fbc23c404581d249f4958826f086e0112037c03d00de3ea406f9080855b10041fa8eb88523006c3a2428f8cd60ab2146c17117190a2e153925c84f7150c6308fd10c3509e62c382e284c7141c27e425f804202344c7896f1296248403bc077132909661698338848f4ccc2338c93048d092e2ed8aa707920ed2120d24d24c1033e0678b00843f09d4898421b953211520b4c5d302d108668fc9282841707b454142078cca16948a18d7320a508164c381ff879a0cba0c5c0e30e1d05661d0839f17bd002e0ac8027004a0b2487785d7001605ae2e3861482b300942eb800f04b205620b4c2170c29046e13c816b0a1a3f9c08d8a570f71055626984e8804f009c066c00f08ed01d633c800f14e5009e00780cd0b46009401386bb00e9054615b898680eb01d40c58c1e819b009c01281ff02a2055412f8d95084603320aac027004a05440ff82bf103e208447a415183fe009c01285d70d0a19e42b1851102a20814103907b02d223b40b284e10daa4d0c2f393010d76307c1608c070a8e0552103c5d70bea4d0a102c35b04be224c79a863514dd054683185110bae109c0a88455014e0a3c10b861883ff07fc0138075004907fe01281598d7623e40ff41518bca142c21387eb0c620ae4669821680b7109c02d83470c8a1bda013c00f004d02ce32e867c804f11dc35d80b3004e05dc01281e902a20b4420e88f9183d02ce35d802505d22bca013c213004e2f940078213004e009435d8c1902b202cc54741598426009c0ac8a4d118a1aec60c826f0132009433c85d30bee24fc5a68bff13e20cd409b80010e023c320acc4d5001e084c0138aeb040a0254462815917e5081610980271eba08062fb8d36823b047416141f78a3e21620f0c3a3095904ce0f6890081670b2447a40278cf2003c2148027004a23e435d85a3004a174c30a85f7183d009e01285d3004e02cc35d8133281a2fb2099c025001e2b8c5f685f7111634dc09940b3804a23e435d802516ea174c00786150bee02cc57981e103ed07fe33c8151265e078660f81e1152d009e012800f0d76009c5f685f7111634dc3ac8ae3026704545a28be70266151c278413397c6122c5f04027804a174c01382c9033a3b84099419d8ba641c2099c00f033a04ca013c0250ba6003c342821311f20d9432080270bee34dc08a86c702ff1ecc5724027804a174c342800f06ca19040ff8ba5004e05fa0ffc00f1e3507ee04c84111edd07de53f8a3f03da0264797402b803a00aa0d8c473036107c62038ad483d74d4c4e341e781ce258a015c02b051507860f682d88373153442c417f85a605fc20e83a311f2325a0d1c08b011e1402059c467067e02ca08ec04d0239067641b8761174a4d7457941698cf24cbc0ac8cd082cf006444a415b8c9e3fcc2bb41598c424bc433e414389a20db41ee93e882672e2c33e411d865a0c54062826c8233141c27f411798ba026455541138946078207ecbb908222efa039c25f043e0d12027c04f0519003e07e800f00e605643d740fd80e625b4007c00f00e503362ee85f71b220c4203ac5dd04b101669b4861c807f0b3430c400f801e00b644b90631a55008e3ea84c4801f008c0169203004600b40078023007e32040898ce3040a07dc0ac933100b219cc19d853309a501660668023007e0b7458b8ce3040e07dc0078b050d120d8432980750ad6068a01fc023005a008c01f920300b1) (q (ReplayFast.packedGroup 6 0x5e488380e703861c94992819b000635fc6c085cb27a642bc6a888da807305e403f9101012e3a0401c907d220e1b0c06b80070f3e015437091090e4e0b1a01cc09700fe44040bc8185209600e49c6900880733a04883910b036600e406b8007080201743cf843708761b6c372910508621f149e384eb02c2116c240409780fe440400180da80ff01fc06e910680ff05e4001807f1722441c88183ed08be041a03fc179000e3a0439e910680bb1e7c06b873880ab039c00380390f3e1b7437093130e4e02746f3807f086e0942029ce81000e35f200ac0e7000e11a408387291e621f1400a847a8093000c21b843f062a3cc2022c5db12e600443ed847521320972021c47104b9004e5108a1e800f441c0248007008a41f40c88fb4800f004c8808043060a402402e8f3101ba011483e80031afe36047da805500a643fc0e588cf02f2064c0ca853f20961a7488480fb08c2001c373910521ee0e242e082a3050a29441344053854e20841be800f0396233c1ae82f9052e00bc08185d324560a1478f4049808a41f400181ca8087004c880804520fa337c1224013802601061fd910a80273cc421f80410026010c0248053011e44141c283a7001e12940148019024e3ed2029ce81087e0374022907d013e376c126404980263a04798879300a5010e0098e8121f63cc418b843f0dd61eac3df88231a861dec1378273215e443487b81d70e620abc13391050b6a1062009cf31087e0104021801900360124857910b0ace025c87d8d430e5e1bac00990cc812f440c21f8041008a41f41c18981075218343c6855b256a442414d84bf097a05048044043808a41f48858021012e027c7988237215e10fc021879125da0e0c8814043887e0374021409f88c61184886855b2211025e798843f0082037487d823f03ce11f43de9313013e09bc13990f719f60842022c003012e3a047da80db008e440c880910707060fbc22f800f01ce038482580451e6205ec083404581aa40247da80971d02011c00180db2202441c881838307de003c07380e1209603ec041845f035a017400a80e9012e3a0400180db2202441c881838307de039c885845f046e42bc976879100871efc23d4015a216000c21b80b104de011411b8283002a42bc87b83a3074a074405f4015846e0a0c85790f70086159c0e8801481d3020c022c04521f503860808121024e05e40c684a51e6210fc23740d581aa3ed206dc40700962be411b856481ab025c74080030183011c1274097837e01a4183406f801e0492029c6e50f39000e02980031e6203ac18380031e6203ac740806f2212014c83e9107061a2f049d2400380de4424029907d220e118418680d5018211ec3e08727012e3ed4029907d000605e40bd80da8183441c21f91010006441c06384370876058488240539f6a000c03791090f0e412c0db80c5018e1be4798808101e23a0401c910700de4424230830d0c3d000e07480e120960304798817b20fa3ed407880f50006014c11e4003800603a40708fb5020601bc8898128818301bc001864901c213fc285869b0d2e444c28280e902f203047da8103009a50b430982fb05ba2a0416f842b023903860748179220e01bc8848461000604341a4816f21fe0d340de90f702123cc407580ef01da3a0487d907d01c21c9c18381c68213000c0748179021a05bc1a690f7010a0d2487f806f221206f40848e8103ea3ed2084d10700de4424230830d00721e6a074c0e91e62441c037910908c2000c18680d5020e058c8804107887e503c64240e9800603a4084933081d303b483e80eb01aa40242af84690e4a4c940dd406f80060c3406a80e90a7e41f40f581af2202070474081d300de1b8439381c3020e06bc880830d0a7e07040e98e8100de1b6c3c581cd20fa000c883817b021e412c882810d02e213ac4a941c1839a14fc83e800301d63cc40e0817b20963ed414081f5808e24520e0d10701d63cc40d79101190a1bb439381cd000603a429f907d03d6191c31e80d51afe360452481c11322402409b8a38839b06bc880853f20fa441c0e6904b03ea03ac798940b008210fc26b88fb03ce239a0fac179035e440400180e90a7e41f40f5830d01aa3a040e9932700dd07360bc81af2202441c0e68e8103a61cf408341cd82f206bc880910701aa03cc07590fb1e6232140e692da83d706b4419900883a714fc07480030c8e18f46bf8d811322157a0e6c0030c8e18f432480c51afe09bc13981cc81d3074c88181af220203ac7988041220e10fc25e829b0f2e340c98980e883a712f40d79101220e3a04881803d03a5079e22f9102839b07ac87b41bb9d020c349d2412982f2003c09441af8006058e7da800f02060be2087c30b1f6903a60758f3101e241f47da80d5013a079c0bc817b09d6036e18c904a8007036c88380d52206018422f81bb1e620734078907d0006440421f804102c643fc88580e90f7e1ef497b8d0326260a6c08781e7097a183427581f482c703c483e8081061a441c06a81af2561000e0e681bb1e62441c0258407000610dc21d910507120f3c25b8fb48007073407990fb03763cc4883910308be0c3406a8003215e503c6a14003839a101c07981bb1e62440c06d830d1afe360415d8003033215cc30e400381e241f4883845f061a03544ac84eb08f61ef495b8d032626) (ReplayFast.packedGroup 6 0x3f1413c8fc280371834465400d80b6003400d4035a4c60d5a006c5dd0a16109c0af800d0556173c01a82170146485200dc01b0a16177402d868700c2112427d806f0d2a18d4915406f8d0e142c2ee8421011e0c0c34e40618ca648b202dc01b0842023410a401b8bba399c285801b0bba016c415844f0bba016c28586870d3a03bc377405b8bba016c733405d8bba185a02dc63306e6006c28585dd1616113a00dc5dd06b6006c164805b05420a64053891f0c31016e02d85dd0a160d6c343869d20ea039400d805d0512399a02ec2c90c6a0d6c18985dd053a25c405387130c31016e210808f0596261a00dc50b0346006c285868706b617749b384fc8037016c0728448800f0c9400d80cd000e276c3ed84dd09ce138c386866d13ba274c4e689d10c7618e432a89d907ba121c02e924f2466146c28f85210f9a1f1c4ea87a310061f4c262806113ae16942a38403080a062c2c740618a0e13f42ed8d4b0fd2341412e405d872a0e841ce89d728aa273a003c0cd0036001c192805d13561f6c26e84e709c61c3433689ad1342266c4cf863b0caa269c1ee806100de269410383a11352493c28d851f1a0a268a037c01b000e033402e89ab064a1c3431c806128aa0e5403784e7133619b44d384dd13420f7432a84e3133e1f6c4d6924f0a3e23cc40084271345018600d800700ba0c9406689ab09ce266c386866d134e13744d083dd0caa18e431d84e3133e1f6c4d6899d26320e743e6924f0fee146c28f8891134601844d2405d80360c9402e80bd0fb6137427384e30e1a19b431d86390caa025c4fd8a13142e2834505809d013e0e54943409f803627ec1ee8a0b249e146c28f85db141e352c131409d942216943784097817a0c9438686370cda138c27387db0c9a006c0038511012e030c366806f13e604941bc800913ce27c42d28fd2812f006c00780bd09c6137404b89c305a226bc4f589ed025a07a40f6930513e1025e05e83250e1a19b400387db10010176a29805c80df0c9438686390405017621b80cd00360c9402e89bf0fb6137427384e30e1a19b44e089b5136226cc31d86390caa26ec98c83dd073a1f3492787f70a36147c44889b71372018628385db1a9613f202ec0bd064a001c21b8247000e003c27181250369006e00d84dd017901567c385871ef1006e0038325017a1f6c27384e30e1a19b431d8655001e006c5a18b49168e28e45aa8b4f1aee121c1ee87c70fa21f4c38f90c706e2131428d8b4b028e141c27f815302f9006e1938ae115ca2b9c57684871aee04dc1ee86c8800f02f400d80c701a2144c19280bd0fb6139c38686370c7a19b4003835d14de47ac66e805500fa00742b2828519cd015605e83250e1a19b43ed80d10c7a001c1ae8a6f19ba144c31b91eb00aa174c13f824280ab02f4192870d0cda1f6c068863d000e0d745378cdd09ce031c2b24007817a0c94386866d0c7218dc05884dd0f52138c27387db0c9a031c289805d0a8601bc34e8d55032618542399215012e337c003805500c1025e192809706da1c8c4f34097864a01fc268800927d2027409c406f817a0c9438686370162144c336863909ba1ea427184e70fb6031c34c809700de0156197897f172215e402a406f8d32144c9ef8cbf0799017605e83250e1a19b405884dd0f52138c27387db0a2614fc00780bf0d3201bc02e809e817f031c0658946817b003c21440b1864a1f6c42d406fa42606a200dc01b064a139c3ed83251285006e28983250e1a18f427384e305aa13743ed801b04c20d741a8834f19ba14ec2a18abd03920a8c2b2401b864a006c27384dd0f521f6c037809f801201fc4f3406f864a006c38684e709c60b5426e87db00de04e439184d127d20db404ec3dd095e389a037c3250fb6137427384e30e1a0b5400d805d039214fc28981790caa18dc0c880bd032601bc04bd3df197e0f34030406f8d96033c03f806f27d101fe33d82ad236e0fe475e406f865e0e54a0d84d10a96121c1ee84ab0f8e1f4c2628149026238442358ed31cae020406e86c10dce3a845208e9880bb0c94899814b0a3613449f4854b06da121c93292cd065d006e192870d09ce138c16a85130fb6006c98b806f1721006e19284e70e1a138c16a85130c7a1f6c02e83790036337c908806f818a03cc13d401b864a139c90984dd0f521c3427182d50a2618e43ed801b0d3215d422c805500c32f341b6897717aa07cc80d405586fe4fa442585a500a9006e19284e724261c3428986370c7647ac1ec853f2452006c00f8b152522265a02ed213016a0c941ae83d901e248a4a23801d0ba208fc4f081fc80ab3e1c7f68fe307de3f740f88cdf06ba3e941bc814700123f4a029c5db277d013697582b30305012660e886527de461a020c34b1659000e0018fb480731fbc3df4015889a0f32003ccfb046e33e2001c003002a00e474091030092441c361845f01c6010488084b7000e10dc23d80530f7d001e020910101c6005400380030de6272479883890f3e4414372843b16c90126270801500dd010600a800700923ea49dc884280732e44270806e802b001c001817900723cc40268191031a41f4825808303560154880910701ce070c39293251f523a0402080c122064024030838308be03ec00a40558006015406d8e8080ab00e4798819120fa063482581ab000e)))) (q (q (ReplayFast.packedGroup 6 0x14bc28386b70d7200a431d86030c0a13f498a897d089205bc0188987085d00a607a852f0a0e1adc35c863b055213f42398028806f061c0ea40299f3214bc55f8aaf1a524c52006c00d00bd006605e800a8027144436640018002012467d8531002649ac2a780190c7608a42ce4019809200042838cfb0a8614b4504889480270004283804900c2176c2a1852d04b9000602585ed09c6176c025800119f2013c0148043009a0184652804500b60f3c1c08013006e0e5426e8679007200640248563001e15ec02c80550b5a202495a805107f238a471688311c350146028845116ba04dc23240558b0e0f7402a8f971c420514028405997a20fe47148e210b0e01e2028c059140a27f4503854d0b0634742dc401380860184027804b09ba00e4014801900920144271801280b748c402d4013a46232947f48141002500de01b80511fc500de01b8051809e00a4021800f0af500de01c804b09ba00a40218061009e329402484e31fbe389c7cf923102823e040a2805908023f82000c043009e012c26e802909c648c40a08037009e012c27180430c9e18fc32380290c721a0402892310aa627242a784dd0ae2155433c80390032012403080130002019c03b8e2d1c3612fc03c85870b0638841f48e3080f332ac64f841118c501de2b1852680cf389c7cf8f811f5e051402c85bd02f205c40b940599402281c20889fa8027019c3a58012806f012c0148639001e013c27180430c9e18fc323868100a200dc9188553139201846528679007201242b1805b00b23fa202dc4dd02810166714805b02f2120c02c405b80b60fe449787490b65016e84f8d83206101660928001101e38a2029c3dd0441013e02584dd0052176c2ba800f09c6018402182870afa07a400380390032012430e9133065e013c0928bd10e5a2bd46368c26809700e4014804300c2012c02982f7065e0184021804b009200648998053001e150c287869b0052001c1ca923123ca01dc02c8b0718d2317462b937900b603f203bcaef1976326462b9379178e016e16786a5051901662088b2319124de41688b7e80a70184021800f0bb6185430e807700920064899804b0a86143c09285e7005200e402d8c4514b630c457e8059072a014c62940778bb6317c65282fc80b73fa47f284011c5101662ed857d05fa013c3964053800e010c029805905da1d943da84450d4a045a02cc2d116e1014e93087cd02764de2025c061004901166458576807300a400c80430092176c20a857724a2154c025813d079d00a600c804909ce001c89984e107da01842b1800f024a0cd47e48fc71f963e6c41d80950071006603085db0c2a33ec23a82a900321844935854f04524afc0294019808a33ec15b85db0c2a11d463a84e1001e010c030938f0a3614cc1498c6f09ce00640148089000e049c04e822903d208d402d910a808b010c030938f0bb6185430e84750592011402c8533112a063c0448076808b176c30a84750c3a010c2718045046a059c25840598bb6187416482cd0c2a11d428d804300c20164588809d112a013c03c802504bd01e62ed861d0c2a11d444a82c9008601849c7864f161a01de012809e80b3176c029c0790c29010e02480430a6218bc83180610bb60b92021c0490c5e01842ed804309ce25cc022937708ea08ac30840438086063c16080530881010e030805924d61a942ed8043165e0f24056404380b2012431780610bb649ac288804308a90166024862f20c6144403085db00ee016422a88dd08fe0e24399800d128e1a9493a8365004a21941808eaf14a501662ed805880ef012431780610bb6193c429805908fd01262ed861d00ee08a411a8007014618549bb853f00fe01843278025014e2c344be8783104217fc02440a78a82176c30e8077046a001c11b8cb920ea0824030827f0d4a003c05180f50c2a4ddc29f807f06ca228455f8aaf1a8a35341ab82d70aea192431e83b1076e0552051c5db0c3a150429f807f00ee418c0d1800f046a1cfc010808f0112022c8d291a3233e418416c84ed12a1027e010889f110a26544af81fb12f101fe2ed807f0aea25cc30e809f254e05742399404813f001c2ed807f0aea337c2a0853f09ce187407a937712e6137403b80610c9e32fc6d58e6b0fb642643d4825d06fa072c23983b302f22c340c4836d073101fe03b85db0c724d3438640778bb6187407a81cb00ee33e431f85db0a8232fc26e84e7001e14fc32786a50f5225cc2f3925119be0e5493585450c8a001c2718061161a064c0c4828f0222046404b824b00fe027c33480a305a2029c107941520fe1de443140a785a219a4107907f17f5028e5778af3041e2ba4571896911a9027e04f8aef15a62b640fb8acc80ff0de45e884d100fd027e04f886b167e2cdc5a081f71675027e5b78b6116e607dc5b5409da4d601842f3829320c6084c60e899512be25e40dc896e80ef176c04f8cfb001e25cc2a0815b00c249ac07a82c5039606243278b0d24a20b2422985e719f218e42a28645064a14fc08c81b108aa084c03b8603031e138426d809c80ef179c308897d0d6e23244ca88f100ee0d9c12c409fa4d6176c2bb92510aaa337c0ab409d813a32745998bcb10d632c204ecc21181e30140fb8bea812f0324065861080df0b340b4406199f60b0c05c81e50f59016e0008fcb1f7a) (q (ReplayFast.packedGroup 6 0x27dc037809480ef021c32686530852370c017862d00ee01244fb8095241e225203bc6310c5a08c42ce40498d261a5434880770e020122043c64d0ca610a4318862d1bc2370c44a80870afe36dc2ce889b045208c42398d6919b636f435f8db8810f378432686530852370c0438095112a116c1f68c1d014e000c11482311ad2336c6de85f90fd9021e07a816880f3031c0b4407780ee34b2017cde1005e05ac1648087011235a403c864d0ca60dd2044c02f0c6208a495f40878c9a02f203bccdb028a355a017c64f0c62194432982c9005e02340448021025e250403b8d791b4a34340188275012e227445188990bd237ea017c08701e600bc3268653047610a46e18db70006161c60e81690129021e017864d013a3074043864d017a028c05682351ac6161c6b640ad8006029e2c38db6813b0274166864d017a26140518021042e0252051cd79046a370a04ec02f010f07a46f08242810718c4097802500ed01e6327864d182d01de164864f0c9a194c010894127b235e2017c22f054a1a4c34a864d0ca21a4432980bd044e0074017812700910176330836b0641014e0078ae100a613745a189e717a24fdc271803680a700043d840458062324426e8029190e31fc24580311922139c0cc8a19001e2c3c326800d16da1ea416881370cd201e46468053010e0f74022900a80a72db40cc8a19191a014c63f4035957a44cc2398d5520e500c6018800d071a144c0148025040217dc12a8d910ba600d4359822d1b5e05b40e48dd50c320d743f040438bba144401482010a6e1be48bb40358bae17dc02e82cd008500c600080270062003c0148037169a2bac9d78c088063003c013800111890036174800c803f1f4c3b582d10fce04dc1918589098900363168083001a17949a486e2801b19ac3398671006e00a40128aa90002028c60e809d001e19540068199003e0e842d2879905a22d4455b8b78803f2e0c653893905a22912006c66b0ce600940008037014600345c18ca727ee27da006c66b004a308401b80290d3e0fb403b80830cd619cc0128aa9000219c460e809d0c5a028c0068395006a4ffc05e89450fba082a006c6830c5a095c2ee9063241600340cb862f0a6a0852006c3db0bba482c341862d04ae003c1b2800d088e00c496a801e814700940078af0806b129c01a87cc810719ac0128671183a000404e867300522aa401b800f0caa028c56b8b1b16522c8c5898aef160e1044a298a7708862b7c91987cd0f8e02843da87510105028e335802516a619ac01280290ce23074000809d0ce62aa49c9875f27ca27da04fc007270102762a3854d1989021e34181130245020e5338a3714c62cac51e40818b16000a02dcced00b6260c79f4037a8a6001c0008bf31512003c57281ed01022fe401b8bf5168e4e043b287f7279222ea040c00f02fe00de01b816b17f100de84c866d006e139c00784dd064a2fdc5728087010201e404e8bfa81032b945a382d109ce2f3c192800117e63dc44c38a89010608ec0f68080813b27ac5f78b47026e2b941688bcf0c9a00045f98bdf079a056407b8bf10d0e1ea49f981ed151221d40928f7e810f27ac26e8bef168e04dc1688bcf00022fcc8598a891ee20f340ac87a9205d014e25e8052808301046a940858a6a05b203fc4e30cd61a7c2b1807f00ee0fb4386823b00fa07fa041c2350e1902069f983ff07f639e203fc00f15d2514c34f807700fe169417487db064a3034546895d169501fe78e800f163e01fc78e8b7c80ff0b4478e87db064a1a7c174945300ee32dc55c81ed130e4fcc1cf8c6680fb0e34831821480f319ac38685fd0b3e08bc30d4077982205dc000819909ce303a033c00118110186265939a80bf09cc13b90b680b733b41c8827521790146328864d09d100d640b8b8680674d548ba8ffc803f003c28886af0d5600a4316921f089600cc00f9451015a0314133803506c9010602d80410106021c033887b0002245c00788a7004a2344005868511fe018444786c500be241c1a0805080c3020404288af0eaa4e0202dc06100b5019e0bc8041004e000448b406180820ca4468405f8d76010202dc00f114d010642e800f114e010438d876327ca2342020c0810082020c0c0404190f60104493405581fe0db2020c04100a90166014904e80830d8c3e18041001e0162020c087010202143448687110e010467f805b1a0d0106443934b0d0e1a2405592bb00be0104136815d01a2103a02fc887010e02146cf8d71116a368a02ac0870102021402a888726a633fc6cf92bb116a44ca02ac00f00b20d74453800700aa237a02dd32d24e5016605b8a1a80ab345c4754051922200a4496404f801e2b6a026c689057d012e98b807d01d60692024cd191a361a72022c5870b020682021c29301a61ad4153861880730aa414540378bea00da006c00d18b1006633c8018805700bc01540378cda14f42e984130e1900a629791670a623e6429780010052138c90384e70bde3cec55789e1033203c41024029911600942978507001e30740148039121e00dc31d84fd08920ddc15880bd066a492c00140398052003c7cc8603056a0a4c4f080f101b100de007888b004a14bc28386871a6e243c31d862d09fa4c542248db11b5e3754410837701a20cd40e58037017a21d417f85c5156900a6007888b1f32) (ReplayFast.packedGroup 6 0x9c2a4869909aa00a40018053017a009431e867101aa22442d287f124a620447fb8249007e47c40a9922b0066033a01fc6290916030c8598050804b00e4000800b00a60e7c21b85d300520c740018027082202f4012803f0fc6463201fc039017a00040058053073e1ad421b85d300520c740018027082200948d0918d22c24654382852901020352012c0390571006e21b86830036009431c800d267e22b200dc5f70402174c21b80290036003402e88ef007e021200dc5f70ba610dc01486830c82006c02e86b5068602c200dc5f70c7219c43ca80d519ba02f415c801a804b00a4039806b071a0092019c09303da00cc060404380ca136c0298563015a00a41008d3725ba13540218003004e179c06a80c90b4a1cac36880ba815b019426d805309aa334405e915305c1025e2b687d10c4e4d5a032c4db00a6158c06b86850ba6080406c809302ca1354056809719a2000c06480d901264b64164819d0f9a03543fb806481af009c0f484db00a602dc06c80930bbe0594056800305920a6415082490122035c4c380a2816f009c0298563001e00a469b92dd09aa000c2f380d50b4a514c02180c90e5602dc0f68a86808734dc3028331008503660f682e081af15242088ff7073e0f5a005c00b182d0116005804481ab002c60e40d38016045a067c00b160503360058b128197002c55440c9801605d2061c00b163503060058ba28177002c62e40b780162c1a051c00b17d502860058af0812b002c555409380162a5203ec00b14a501460058ab48063002c53040278016308200cc5a500a5002e00c84e10002002a012c5d904b617ec116400b80a2514c013809500fa158c33c800b004a1a142e988f9017a042c0188f1b01264dea04ac5630cf220dc005802511f202f4018907b176219f2018c4e10061024e3b082ef03da4e042d19355167901f6013835d0a260254050407b80f62fb2031c39d00a501662ee8062808b1dc435b86b5183a146c2f38c3a807300e405b84e7016500e6049853509ce02d4022803905e1011627387db0472484c05b807d00a6138ca2980bb0146030434680c322f643d47b980450e5e08cc0e7912c808b02dc03e84e700a6138c1ce843d008a479c2ea8058818701f4271945309ce014c34680b7150e0fc44bd839d00b203e402240c18146139c02980b724261f6c11c80bb00fa024c28d84dd28a600a400191d523922a1c06080010c3617f455883dd158103062d288f50c3617f456281351801028e26e84e328a6139c02980b724261f6c11c80bb012614fc060807d0186028c0648a8707ea3d6c21d91c711ea0162064c7db0472484c0298f6321c6473407387a905c606b417a40c387f61a341f78f6921d645c421f872f039e08cc89140bb818602ec1fd83ef1ed243ac13b91708177028c05d83f51ec609dc87140c3818603241f8916921be09dc7af40c9a2f643d413b8f7281873d9c8b7827721d1030606090a1215a0fc484d40c1818242741fa909681830fec1f790a2816f01f427384e300020f3203ec66b00f9024e0008cd50cd6138c273838d00fa0f3405b80930c3a02d434b8abd2436150a05fc1ed05e502ee86e82771eb502e672a84ed1d8d015e1e68057052214442f2821a816f02dc11d87da816f139c27183cd01670cbc029408580520212051d16b07ea4592024c007014601240008bff006a07b427384e300a6454c01b4035980a00045ff8679006a028e0078ae6806b301401a80248093514c5454035980a00d4003868502d6028c0438c01022a2a2c5cc85a3026500d60008048805f00bc01a40b1805e04aa056c02f10a5029e01785ae814700bc43a409d805e147204bc02f04ad0256017821c811b00bc1734089805e222203fc02f1aa901d60178b0c80df00bc46d4067805e3682031c02f0d39007e334859480330004005c01f00a616a401380250cf200640148063001602f4033800f0d762e9443e8af280cf41241ae811b2811002e00c802900de014c00f8037003200a403185a900161b1c0f740638cae19745aa401980a6007c2d48003003200c401b8d6b0f9e20fc35d807501662d5200cc00f005e014c00f8027004a25242d484d51e6619e405e867d106e1d843f9801900c6019c448816b1be1018e01784d51e66009c2d480250cf2252405e80190cfa20dc3f9876100ce0e7c5d7806280cf2d145719381150d018e941813f15da2a449c08b4e803f2d340078aeb0cf224e4028802500a63d7401484d500062ffc4f8801f0eb2304a00fc48b0cba169c00f8afa80bb17dc359405180623d72001c001181200bc5a5800f15d20b44001807f182201444f7800700c62ff491b876d175e01745cd406389ba000e0018c0f02d6302a001c02f00a23d946088c0f0062145c012821d06ba17dc4cc80890afe019c005812b0c720ae43ca8cdd0176000c03180511eca304460780311332003c22b8a8c8113003c0ec4087805e2eba041c39f00f31384029405180a227ba03bc3a100a501460288c0f004e019a028c4dd17fa138c028803727ee2d2a028c00f15d1004e01780128093009417480271eb900bea218049005e0142024c083009101be35d80748093378432686530852370c043802f00ee01bc0248231000601e40538c1c80f300bc32686530852021c6e1806f009218c43488095194601e4178406f8c9a))) (q (ReplayFast.packedGroup 6 0x478c00589f48057009c015854705a2197c2f3802d09c200da016c0790092121c414876d003e182c4d7402b804e0b4432f809f03da1d943af87f70ed636242c286a30011009e2f485e7000202bc60a4007800e02ea012c00700d9007e003801e8043001c833401d800e4de200dc0072089005e0039236802b001c7b54013800e0532001c23b00050046003814e8013001c18f400580ce0194000800919be00c4002829480130014032921b01650016a298003001a00541bc80090026150429f806500ce000400880b303b6484c11d8239000a0154023805300e646e2002c00d06f2005c0028095008e452486f916904e221da002c379000a21dc8d8401786f2009443b91aa802b000c009806b00ca00341ae80b3282e08cc2cf859d0e8600b2004c0650a7e1504009800903920052004c08b011e02d400440158aae01ac304859680270724035806500ce00041e68d27002a004c304809d023d005600b83cd011202ac02b829e8027019c0008065079a005400e8012802b01ac033800100ca0f3400783eb0a8214fc01080150036069c03a921501a20894347808d0b3a19146d340218312019c0008065079a0a4493980428037019c0008065079a349c00783eb0a8214fc00d80158d3200540d3401b803601bc0d3801d87a200ca00dc68f005e225a009c0ed00724b9a001c0810005002601380508007003c0338003024a019400380ca8007000c00380208007001c0328013242602d42898067001a003c004801d00060d740d481c90036020c01f885b13c2159200ec065001a0fcc00d893122fe02548c3400980ca016400992130a26019c006800f00120fcc66f80c501e606a41b1835d10ee050c42b802b04c9002603292130a26019c007800306ba06a40e4801b0012014c0399198801301a4032807d012a4642001c06500ce01640068379000608dc058804d0036020c0a180552315000e00680652426144c0338059001e00245c8936b262e4cac0638101020a44cc0d4805d00c2002c0014009803600341bc80652426144c00488c3131201849149447014e0074135805b10ee020a004c01b00ca484c004807f288e01ea004c00d06f201940048083a2fa01cc8c3407b80ca484c03f9229003a02a400683791f820034032921310ee01ec02d886904ca09ac2e4874080ff00341bc80592266067c1c582db10d201ea010c065004100fe1bc803f0a5101f68c583f31d5900ae00b81f900550046035822280170044005407989be002a035c66d0015018634c859a808f150c02391b68097094c39a8060808f47040358079235a337c75e4039889a01fa00dc00700ca00e400d8eb08073002c273800b001e001c03e8fc7008e422c5c8921315ba03147a7915d0072138c9b593d1024a0404289905f00960d8c1ae837b04ca460c04d913a8103002c85287a880fb002c078800709ce0fcc8c7919700d6468a033c4e300150196273800a80b31374005404d80162634386402b838a00aa010c04d004100b63228066804f009c016805900fa01940668e5a80fb473c276906a80b3020403980b8805b00b404080731d9500b6771806523a5009e0648925010a033a010cead003701348cc8081232d004e84c800b8002514c009801b0042028c00580bd001e028402c802d012d004e00780210016028c04980a1002601f404c808303da02f49ea80bb128a0242010cf71001e024c0528027017a002c01080a0814b024c05088f9001602f400984e101aa02dc2a380be812f0304169809303da0bac3b287f7057a035416993f31026009a02cc4e10025010e28c8058806b09040524013806e514c0218049090e024c00780a10026000400581ed0ff6025c2564013801e003401b80a1008600d4243800100160e8c05180ad0026024c06c84a9017a4a32056c043006a028406082d31e5a2912048c0d50be2009a026c04d00f20254758404d81223aca001c04d268e000a021c0430159033e83c91e909da479a066cedb09da3b8a014c00109b200a2030c061000502fe0f6906f017d032e7e58fc3012a3f1a064cee70ea6397a061c00f15d902ee05f9069057902de06a80190015024604891a2816313a416a870c815b0004005405387de014a04ac3f500a502461fb8052810b0ff402940818802014a03cc3f900a501ce1fd805280d70fc4029406587fe014a02fc3dd00a50176275853a800713fc00140518a02000a026c503000501162838002807f07740ef40338d060132018c20500a5009601280311e6e09c47a0403180be087a016c39f00a500a6021800a804b42dc7948273217d0036016800c804307b44a280bf072a1d9446e874d0122054413e400d801a00e4051401b810e002a006c039003600a40018039004e104401280330196003401886b30a3613bc3ef87f5071a0004005800f00421b6482e803f15c9008601081e2806300e40148003004e009400684110066032c022838d086e0004005800f0bce18142fe86b11156035440a87f50f962244029805100422af40f0803128a62eb40698cee80a31044000800b115620543fa84370c46417410680cd007f07b4a298094806700e401380010016136c96e8d3700a602dc06a85e70b4a13da012c029000600e4000800b004a179c2fe85f701aa009c20888ab102a1fd44488078804b138400780390c2a177c000800b0ba6) (q (ReplayFast.packedGroup 4 0x1dca298067000600dc004801d002a0b440f68a78800727c40038067006e000c6098009000a016431780490a36121c20b8b4c800f019c01b800917ca019401082d11699000e016800700ca000c00482d10015001e033800300020024003807913e2012401b866705a2121c09b80170e161db43ea80110026006c00f84c3098a037c1f18041264a01c401d803d1fd64d42003c007000227c2003c067006e0024001800700b20122003c66705a2121c09b805f002e008a001c001169a00b4004800d004a000c1ca80070031000e4c38003081100960048019000e0e8c5a24019a8a629e2006c07700320862004c067138600dc032802915960034579866328a629c40008aeb00b2012401380090186001447c8aef004a013c043812519d600d428d8045009618bc1e68f7e8013151c00c800900be15a46b9858c8053019c0008aeb006e019403b4027801e2b2c09b80488043018c00e4009801215fc2f380af1559002600780090bd22bbc2e9935e8013009c01480490012121c0164009804e00242c580210cbe00a402487d50d421302014c02b005200dc168801c805b019c01b40218ec20082015c02900f201dc01b4009804e0b440158009006e002e03b801c8013009c01580190a8e0b442f4865f0052012402f858f100e1b5c004801f0d4e) (ReplayFast.packedGroup 0 0xf000201940338003006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39167 : (runProg 6 (evenMask 217) (s39167,get4 s39167 0) p39167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h10 h23 h32 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s39167 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7202,(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z4841 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R (R Z5620 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u120 Z2858 120),Z6714,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,(R Z7418 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R Z5222 u32 32) u96 96),Z1104,Z1104⟩,⟨(R (R Z2055 u48 48) u56 56),Z5757,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6808,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4428 u32 32) u96 96),Z7589,(R u65 Z418 65)⟩,⟨Z1331,Z5364,Z1331,Z1331⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3422,(R (R Z6896 u10 10) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4679,Z7735,(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1659,(R Z5495 u91 91),Z1659,Z1659⟩,⟨Z2617,Z6412,Z2617,Z2617⟩,⟨Z3608,(R (R Z7046 u10 10) u99 99),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z7260 u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z944 84),(R Z4872 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,(R (R Z5648 u32 32) u96 96),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z6735 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z284,Z4251,(R (R Z7469 u99 99) u104 104),Z284⟩,⟨Z1128,Z5258,Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3219 64),(R Z6832 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4454 u32 32) u96 96),(R (R Z7613 u99 99) u104 104),(R Z487 u76 76)⟩,⟨Z1364,Z5393,Z1364,Z1364⟩,⟨Z2420,(R Z6146 u10 10),Z2420,Z2420⟩,⟨Z3469,Z6940,Z3469,Z3469⟩⟩,⟨⟨Z700,(R Z4742 u76 76),Z7758,Z700⟩,⟨Z1726,(R (R Z5517 u32 32) u96 96),Z1726,Z1726⟩,⟨(R Z2665 u99 99),(R Z6476 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3653,(R Z7076 u10 10),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7285 u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4966 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5674,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6757 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4298,Z7516,(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5298,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),Z5855,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z6854 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4496,Z7652,(R (R Z541 u76 76) u79 79)⟩,⟨Z1474,(R Z5430 u91 91),Z1474,Z1474⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6244,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3517,(R Z6985 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z779 u32 32),(R Z4783 u76 76),(R (R Z7789 u104 104) u116 116),(R Z779 u32 32)⟩,⟨Z1753,Z5565,Z1753,Z1753⟩,⟨Z2755,Z6560,Z2755,Z2755⟩,⟨Z3692,(R Z7128 u10 10),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u76 76),(R Z7360 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5019,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z5717,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z6780,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4372 u32 32) u96 96),Z7543,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5340 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z6002 u99 99),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3355,Z6873,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4567,Z7699,Z620⟩,⟨(R u126 Z1545 126),(R Z5454 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2556,Z6340,Z2556,Z2556⟩,⟨Z3564,Z7013,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),(R Z4818 u76 76),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u65 Z853 65)⟩,⟨Z1777,(R (R Z5599 u32 32) u96 96),Z1777,Z1777⟩,⟨(R u126 Z2815 126),(R (R Z6648 u99 99) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3738,(R (R (R Z7153 u10 10) u99 99) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z7217,(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z4847 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5626 u32 32) u96 96),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2863,Z6719,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4196 u91 91),Z7447,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5237 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6812,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4432 u32 32) u96 96),Z7594,(R u65 Z427 65)⟩,⟨Z1339,Z5372,Z1339,Z1339⟩,⟨(R u126 Z2380 126),(R Z6084 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z6901,Z3430,Z3430⟩⟩,⟨⟨Z681,Z4692,Z7740,Z681⟩,⟨(R u65 Z1692 65),(R Z5501 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z6424 u99 99),Z2629,Z2629⟩,⟨Z3613,(R Z7055 u10 10),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7265 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z4896 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,Z5654,Z1911,Z1911⟩,⟨(R u57 Z2947 57),(R Z6742 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R (R Z4264 u32 32) u96 96),(R Z7477 u116 116),Z290⟩,⟨(R u71 Z1165 71),Z5273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z5806,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z6839,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z491,(R (R Z4464 u32 32) u96 96),(R Z7621 u116 116),Z491⟩,⟨Z1398,Z5406,Z1398,Z1398⟩,⟨Z2427,Z6184,Z2427,Z2427⟩,⟨Z3475,(R Z6952 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z704,(R Z4747 u76 76),(R Z7768 u116 116),Z704⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨Z2680,Z6492,Z2680,Z2680⟩,⟨Z3663,(R Z7085 u10 10),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7314,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4982 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1959,Z5694,Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R Z6762 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4308,(R Z7524 u99 99),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5312,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2216 108),Z5862,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3324,(R Z6858 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z554,Z4506,(R Z7662 u104 104),Z554⟩,⟨Z1485,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R Z6268 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6993,Z3524,Z3524⟩⟩,⟨⟨(R u112 Z799 112),(R Z4798 u76 76),(R (R Z7798 u99 99) u104 104),(R u112 Z799 112)⟩,⟨Z1757,Z5583,Z1757,Z1757⟩,⟨Z2764,Z6580,Z2764,Z2764⟩,⟨Z3708,(R Z7134 u10 10),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4018 u76 76),Z7371,Z141⟩,⟨Z1073,Z5046,Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6787,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4392,(R (R Z7547 u99 99) u104 104),(R u7 Z344 7)⟩,⟨Z1288,(R (R Z5344 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z6012 u104 104),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3373,(R Z6884 u10 10),Z3373,Z3373⟩⟩,⟨⟨Z632,Z4582,(R Z7707 u104 104),Z632⟩,⟨Z1565,(R Z5463 u91 91),Z1565,Z1565⟩,⟨(R (R Z2581 u54 54) u58 58),Z6362,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,(R (R Z7020 u99 99) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z864,(R (R (R Z4827 u32 32) u76 76) u96 96),(R (R Z7846 u104 104) u116 116),Z864⟩,⟨Z1790,(R (R Z5604 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2836,(R Z6656 u104 104),Z2836,Z2836⟩,⟨Z3754,(R (R Z7161 u10 10) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,Z7242,(R u1 Z16 1)⟩,⟨Z915,(R Z4853 u76 76),Z915,Z915⟩,⟨Z1879,(R (R Z5631 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2877,(R Z6724 u99 99),Z2877,Z2877⟩⟩,⟨⟨Z247,(R (R Z4204 u32 32) u96 96),Z7455,Z247⟩,⟨Z1118,(R (R Z5242 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6817,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R Z4439 u32 32) u96 96),(R Z7598 u99 99),Z436⟩,⟨Z1344,Z5378,Z1344,Z1344⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6112 u10 10),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3443,Z6911,Z3443,Z3443⟩⟩,⟨⟨Z689,Z4708,(R Z7746 u116 116),Z689⟩,⟨(R u65 Z1704 65),(R Z5508 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2639,Z6440,Z2639,Z2639⟩,⟨Z3635,(R Z7062 u10 10),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R Z7272 u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R (R Z4924 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1921,Z5661,Z1921,Z1921⟩,⟨(R u121 Z2951 121),(R Z6747 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,Z4272,Z7492,Z296⟩,⟨(R u71 Z1172 71),Z5279,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2164 108),Z5816,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3257,(R Z6843 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z497,Z4470,(R Z7636 u99 99),Z497⟩,⟨(R (R Z1419 u20 20) u32 32),Z5414,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u112 Z2432 112),Z6200,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,Z6961,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z714 7),(R Z4772 u76 76),(R Z7774 u116 116),(R u7 Z714 7)⟩,⟨Z1741,Z5527,Z1741,Z1741⟩,⟨(R Z2690 u20 20),(R Z6516 u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3672,(R Z7089 u10 10),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3923 u32 32) u96 96),Z7335,(R u65 Z68 65)⟩,⟨(R Z1046 u23 23),(R (R Z4987 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1972 u104 104),Z5701,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6767,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4319 u32 32) u91 91) u96 96),Z7530,(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5318 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z5964,Z2234,Z2234⟩,⟨Z3331,(R Z6863 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R Z571 u44 44),Z4524,(R Z7673 u104 104),(R Z571 u44 44)⟩,⟨Z1496,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨(R u121 Z2538 121),Z6284,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R Z6999 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4803 u76 76) u91 91),(R Z7806 u116 116),(R u1 Z817 1)⟩,⟨Z1761,(R (R Z5589 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2770,Z6600,Z2770,Z2770⟩,⟨Z3715,(R Z7139 u10 10),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4042 u76 76),(R Z7383 u104 104),(R Z164 u20 20)⟩,⟨Z1077,(R (R Z5195 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z6794,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4416,(R Z7555 u116 116),(R u71 Z365 71)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5350 u32 32) u96 96),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6028,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R Z6888 u10 10),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u79 79),Z4628,(R (R Z7716 u99 99) u116 116),(R Z647 u79 79)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z5471 u91 91),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2596,Z6380,Z2596,Z2596⟩,⟨Z3579,Z7026,Z3579,Z3579⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R (R Z5609 u32 32) u96 96),Z1821,Z1821⟩,⟨(R (R Z2850 u23 23) u56 56),Z6672,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3775,Z7175,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z7256,(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4862 u76 76),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1894,(R (R Z5642 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6730,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z267,Z4236,Z7462,Z267⟩,⟨Z1124,Z5248,Z1124,Z1124⟩,⟨(R u121 Z2121 121),Z5784,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R Z6822 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z483,(R (R Z4448 u32 32) u96 96),(R Z7605 u99 99),Z483⟩,⟨Z1355,Z5386,Z1355,Z1355⟩,⟨(R u126 Z2394 126),(R Z6130 u10 10),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,Z6920,Z3449,Z3449⟩⟩,⟨⟨Z693,(R (R (R Z4738 u32 32) u76 76) u96 96),(R (R Z7752 u99 99) u116 116),Z693⟩,⟨Z1717,(R (R Z5512 u32 32) u96 96),Z1717,Z1717⟩,⟨(R Z2661 u116 116),Z6464,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3645,(R Z7070 u10 10),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7278 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z5666,Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6752,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4284,Z7506,(R u7 Z304 7)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5287,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2180,Z5831,Z2180,Z2180⟩,⟨(R Z3261 u128 128),(R Z6849 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z514,Z4484,Z7646,Z514⟩,⟨Z1461,(R Z5422 u91 91),Z1461,Z1461⟩,⟨Z2441,(R Z6216 u104 104),Z2441,Z2441⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4778 u76 76),(R (R Z7780 u99 99) u116 116),(R u7 Z722 7)⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R (R Z2740 u54 54) u61 61),Z6546,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3679,(R Z7101 u10 10),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3990 u76 76) u91 91),Z7347,Z88⟩,⟨Z1051,Z4997,Z1051,Z1051⟩,⟨(R Z1976 u104 104),Z5712,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),Z6773,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4364 u91 91),(R Z7537 u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5326 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2271 108),Z5984,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3341,(R Z6868 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z606,Z4534,(R Z7690 u99 99),Z606⟩,⟨(R u126 Z1533 126),(R Z5444 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2547 121),Z6316,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,(R Z7007 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4808 u76 76) u91 91),(R (R Z7818 u99 99) u104 104),(R u65 Z845 65)⟩,⟨Z1768,(R (R Z5594 u32 32) u96 96),Z1768,Z1768⟩,⟨(R u126 Z2807 126),Z6628,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3722,(R (R Z7147 u10 10) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4070 u32 32) u96 96),(R (R Z7390 u104 104) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2051 u48 48) u56 56),Z5748,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨Z3071,(R Z6801 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4424 u32 32) u96 96),Z7572,Z387⟩,⟨Z1320,Z5358,Z1320,Z1320⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨Z3386,(R Z6892 u10 10),Z3386,Z3386⟩⟩,⟨⟨Z652,Z4644,Z7722,Z652⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5479 u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R Z2610 u116 116),(R Z6394 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3593,(R Z7040 u10 10),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,(R (R Z5615 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u120 Z2854 120),Z6708,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3782,Z7189,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7205,(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z4843 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1839 u44 44),(R (R Z5621 u32 32) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2859 120),Z6715,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,Z7428,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨(R (R Z2056 u48 48) u56 56),Z5759,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6809,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4429 u32 32) u96 96),(R Z7590 u99 99),(R u65 Z421 65)⟩,⟨Z1336,Z5365,Z1336,Z1336⟩,⟨Z2346,(R Z6076 u99 99),Z2346,Z2346⟩,⟨Z3425,(R Z6898 u10 10),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4680,(R Z7736 u104 104),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5497 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3609,(R Z7047 u10 10),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7262,(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z4874 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1900,(R (R Z5649 u32 32) u96 96),Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z6738 u10 10),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z286,Z4252,(R (R Z7472 u99 99) u116 116),Z286⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z5795,Z2131,Z2131⟩,⟨(R u64 Z3220 64),Z6833,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4456 u32 32) u96 96),(R (R Z7616 u99 99) u116 116),(R Z488 u76 76)⟩,⟨Z1365,Z5395,Z1365,Z1365⟩,⟨(R Z2423 u48 48),(R Z6148 u10 10),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3470,Z6949,Z3470,Z3470⟩⟩,⟨⟨Z701,(R Z4743 u76 76),(R (R Z7761 u104 104) u116 116),Z701⟩,⟨Z1729,(R (R Z5519 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2668,Z6484,Z2668,Z2668⟩,⟨Z3656,(R (R Z7077 u10 10) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7294,(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4979 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5681,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6758,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4299,(R Z7520 u116 116),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),Z5302,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2212 u44 44),Z5856,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z6855,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4498,Z7654,(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1475,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1475,Z1475⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6248,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3519,Z6986,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4786 u32 32) u76 76) u96 96),(R Z7794 u116 116),(R Z780 u48 48)⟩,⟨Z1754,Z5575,Z1754,Z1754⟩,⟨Z2757,(R Z6562 u116 116),Z2757,Z2757⟩,⟨Z3694,(R (R Z7130 u10 10) u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4008 u76 76),Z7362,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z5027,Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5720,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6784,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4376,(R Z7544 u116 116),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6004 u99 99),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3357,(R Z6875 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z621,Z4572,(R Z7703 u116 116),Z621⟩,⟨(R u126 Z1546 126),(R Z5455 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3566,(R Z7014 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u76 76),(R (R Z7830 u99 99) u116 116),(R u65 Z854 65)⟩,⟨Z1782,(R (R Z5600 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u126 Z2816 126),(R Z6650 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3739,(R (R (R Z7156 u10 10) u99 99) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R Z7220 u99 99),(R u1 Z13 1)⟩,⟨Z908,(R Z4849 u76 76),Z908,Z908⟩,⟨Z1871,(R (R Z5627 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2864,Z6720,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,(R Z7448 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z5238 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z5767,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z6813 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u32 32) u96 96),(R Z7595 u116 116),(R u65 Z428 65)⟩,⟨Z1340,Z5373,Z1340,Z1340⟩,⟨(R u126 Z2382 126),Z6092,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z6904,Z3433,Z3433⟩⟩,⟨⟨Z682,Z4694,(R Z7741 u99 99),Z682⟩,⟨(R u65 Z1694 65),(R Z5502 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6426,Z2632,Z2632⟩,⟨Z3620,(R Z7056 u10 10),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,Z7266,(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z4899 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,Z5655,Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6743 u10 10) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,Z4266,Z7478,Z293⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z5807,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨Z3254,Z6840,Z3254,Z3254⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4466 u32 32) u96 96),Z7622,(R Z492 u76 76)⟩,⟨Z1404,Z5408,Z1404,Z1404⟩,⟨(R u112 Z2428 112),Z6188,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,Z6953,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),(R Z4749 u76 76),(R Z7769 u99 99),(R u7 Z707 7)⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨(R Z2687 u56 56),(R Z6508 u99 99),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3665,(R Z7086 u10 10),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7322,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z4983 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R u121 Z2964 121),Z6763,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4310,Z7525,(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2219 108),Z5864,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3325,Z6860,Z3325,Z3325⟩⟩,⟨⟨Z563,Z4508,(R Z7667 u99 99),Z563⟩,⟨Z1487,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1487,Z1487⟩,⟨(R u57 Z2515 57),Z6270,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R Z6994 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),(R Z7800 u99 99),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1758,Z5586,Z1758,Z1758⟩,⟨Z2766,(R Z6584 u104 104),Z2766,Z2766⟩,⟨Z3710,(R (R Z7135 u10 10) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,(R Z4030 u76 76),(R Z7372 u104 104),Z156⟩,⟨Z1074,Z5049,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),(R Z6788 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R (R Z7550 u99 99) u116 116),(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5346 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2295,Z6020,Z2295,Z2295⟩,⟨Z3375,(R Z6885 u10 10),Z3375,Z3375⟩⟩,⟨⟨Z635,Z4602,(R Z7710 u116 116),Z635⟩,⟨Z1566,(R Z5465 u91 91),Z1566,Z1566⟩,⟨(R (R Z2582 u54 54) u58 58),Z6370,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,(R Z7022 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z871,(R (R (R Z4828 u32 32) u76 76) u96 96),Z871,Z871⟩,⟨Z1791,(R (R Z5606 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2837,Z6664,Z2837,Z2837⟩,⟨Z3756,(R Z7162 u10 10),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,Z7248,(R u1 Z17 1)⟩,⟨Z917,(R Z4854 u76 76),Z917,Z917⟩,⟨Z1885,(R (R Z5638 u32 32) u96 96),Z1885,Z1885⟩,⟨(R u120 Z2908 120),Z6725,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z262,Z4211,(R Z7456 u104 104),Z262⟩,⟨Z1119,(R (R Z5243 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z5778,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z6818,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z472,(R (R Z4440 u32 32) u96 96),Z7599,Z472⟩,⟨Z1346,Z5380,Z1346,Z1346⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6114 u10 10),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3445,(R Z6912 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z690,Z4714,Z7747,Z690⟩,⟨(R Z1706 u99 99),(R (R Z5509 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,Z6446,Z2652,Z2652⟩,⟨Z3641,(R (R Z7063 u10 10) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R (R Z7273 u99 99) u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R (R Z4939 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1922,Z5662,Z1922,Z1922⟩,⟨(R u121 Z2952 121),Z6749,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,Z4275,Z7495,Z297⟩,⟨(R u71 Z1174 71),Z5281,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2166 108),Z5824,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3258 u128 128),(R Z6846 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z499,Z4472,Z7637,Z499⟩,⟨(R u84 Z1435 84),Z5417,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2433 112),(R Z6208 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),(R Z4774 u76 76),Z7775,(R u7 Z716 7)⟩,⟨Z1743,Z5528,Z1743,Z1743⟩,⟨(R (R Z2692 u20 20) u56 56),Z6524,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3674,(R Z7092 u10 10),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u76 76),(R Z7336 u99 99),(R u65 Z69 65)⟩,⟨(R Z1047 u23 23),(R (R Z4989 u32 32) u96 96),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1973 u104 104),Z5703,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6768,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7531,(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1242 57),(R Z5319 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),Z5968,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3333,(R (R Z6864 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4530,Z7675,Z599⟩,⟨Z1497,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨(R u121 Z2541 121),Z6292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7000,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4804 u76 76) u91 91),(R Z7809 u104 104),(R u1 Z823 1)⟩,⟨Z1762,(R (R Z5590 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6604 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3716,(R (R Z7143 u10 10) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4044 u76 76),Z7385,(R Z165 u20 20)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3056 121),Z6795,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4421 u32 32) u96 96),Z7556,(R u71 Z366 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5351 u32 32) u96 96),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6030 u10 10),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z6889 u10 10),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u79 79),Z4630,(R Z7718 u104 104),(R Z649 u79 79)⟩,⟨(R Z1579 u23 23),(R Z5472 u91 91),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2605,(R Z6384 u104 104),Z2605,Z2605⟩,⟨Z3585,(R (R Z7029 u104 104) u116 116),Z3585,Z3585⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R (R Z5611 u32 32) u96 96),Z1822,Z1822⟩,⟨(R Z2851 u23 23),(R Z6680 u104 104),(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3776,Z7179,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,Z7257,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z4864 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1895,(R (R Z5643 u32 32) u96 96),Z1895,Z1895⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6731 u10 10),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z268,Z4239,(R Z7463 u104 104),Z268⟩,⟨Z1125,Z5252,Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z5785,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),Z6823,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,(R (R Z4450 u32 32) u96 96),Z7606,Z484⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z2401,(R Z6132 u10 10),Z2401,Z2401⟩,⟨Z3454,(R Z6925 u99 99),Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4739 u76 76),(R Z7753 u99 99),Z695⟩,⟨Z1718,(R (R Z5513 u32 32) u96 96),Z1718,Z1718⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6468 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3647,(R Z7072 u10 10),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7280,(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R Z4954 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6753,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4291,(R Z7510 u116 116),(R u7 Z310 7)⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z5288,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨Z2187,Z5833,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6850,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z515,Z4490,(R Z7647 u104 104),Z515⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5423 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2453 u79 79),Z6224,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3503,(R Z6977 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4779 u76 76),(R Z7782 u104 104),(R u7 Z723 7)⟩,⟨Z1750,Z5549,Z1750,Z1750⟩,⟨(R (R Z2741 u54 54) u61 61),Z6548,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3689,(R Z7112 u10 10),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3998 u32 32) u76 76) u96 96),Z7353,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z5000,Z1053,Z1053⟩,⟨Z1977,Z5713,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6774 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4366 u91 91),Z7538,(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5990,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3351,(R Z6869 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z609,Z4536,Z7691,Z609⟩,⟨(R u126 Z1535 126),(R Z5446 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),Z6326,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7009 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4811 u76 76) u91 91),(R (R Z7821 u99 99) u116 116),(R u65 Z847 65)⟩,⟨Z1771,(R (R Z5596 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6632 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3733,(R Z7149 u10 10),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4071 u32 32) u96 96),Z7405,(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5210 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),Z5749,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z3089 64),Z6803,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4425 u32 32) u96 96),Z7578,(R u1 Z398 1)⟩,⟨Z1322,Z5359,Z1322,Z1322⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3388,(R Z6893 u10 10),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4646,(R (R Z7725 u104 104) u116 116),Z654⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5480 u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2611,Z6400,Z2611,Z2611⟩,⟨Z3594,(R Z7043 u10 10),Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z4838 u76 76),Z897,Z897⟩,⟨Z1830,(R (R Z5616 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u120 Z2855 120),(R Z6710 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3783,Z7193,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3791,Z7206,(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z4844 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1842 u44 44),(R (R Z5623 u32 32) u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2860 120),Z6717,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,Z7438,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R (R Z5235 u32 32) u96 96),Z1106,Z1106⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6810,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4430 u32 32) u96 96),Z7591,(R u65 Z422 65)⟩,⟨Z1337,Z5369,Z1337,Z1337⟩,⟨Z2347,Z6078,Z2347,Z2347⟩,⟨Z3427,(R (R Z6899 u10 10) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z679,Z4688,Z7738,Z679⟩,⟨(R u1 Z1666 1),(R Z5498 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6420,Z2620,Z2620⟩,⟨Z3610,(R (R Z7048 u10 10) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7263 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z4881 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R (R Z5652 u32 32) u96 96),Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z6739 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4262 u32 32) u96 96),(R Z7474 u104 104),Z288⟩,⟨(R u71 Z1161 71),Z5267,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5803,Z2136,Z2136⟩,⟨(R u64 Z3221 64),(R Z6834 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4462 u32 32) u96 96),(R Z7618 u104 104),(R Z489 u76 76)⟩,⟨Z1394,Z5396,Z1394,Z1394⟩,⟨(R Z2425 u48 48),(R (R Z6152 u10 10) u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3471,Z6950,Z3471,Z3471⟩⟩,⟨⟨Z702,(R Z4745 u76 76),(R Z7766 u116 116),Z702⟩,⟨Z1730,(R (R Z5520 u32 32) u96 96),Z1730,Z1730⟩,⟨Z2669,(R Z6486 u116 116),Z2669,Z2669⟩,⟨Z3658,(R (R Z7080 u10 10) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7301,(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4980 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5685,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6759 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4300,Z7522,(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5303,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2213 u44 44),Z5858,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R Z6856 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z551,Z4499,(R Z7658 u116 116),Z551⟩,⟨Z1476,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1476,Z1476⟩,⟨Z2507,Z6256,Z2507,Z2507⟩,⟨Z3521,(R Z6990 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4791 u76 76),(R Z7796 u116 116),(R (R Z782 u32 32) u48 48)⟩,⟨Z1755,Z5577,Z1755,Z1755⟩,⟨Z2758,Z6572,Z2758,Z2758⟩,⟨Z3696,(R Z7131 u10 10),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),Z7364,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5028,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5724,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6785,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4380,Z7545,(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2282 108),Z6006,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3359,(R (R Z6876 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z625,Z4574,(R Z7705 u99 99),Z625⟩,⟨(R Z1547 u96 96),(R Z5456 u91 91),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2563,Z6352,Z2563,Z2563⟩,⟨Z3568,(R Z7016 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),(R Z4825 u76 76),(R Z7831 u99 99),(R u65 Z856 65)⟩,⟨Z1787,(R (R Z5602 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u126 Z2818 126),(R Z6652 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3752,(R (R Z7158 u10 10) u104 104),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,Z7221,(R u1 Z14 1)⟩,⟨Z909,(R Z4850 u76 76),Z909,Z909⟩,⟨Z1873,(R (R Z5628 u32 32) u96 96),Z1873,Z1873⟩,⟨Z2865,Z6722,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4202 u32 32) u96 96),(R Z7451 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5239 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z5774,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3198 126),Z6815,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4436 u32 32) u96 96),Z7596,(R u65 Z430 65)⟩,⟨Z1342,Z5374,Z1342,Z1342⟩,⟨(R u126 Z2384 126),(R Z6094 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,Z6907,Z3437,Z3437⟩⟩,⟨⟨Z683,Z4696,Z7742,Z683⟩,⟨(R u65 Z1695 65),(R Z5504 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6428,Z2634,Z2634⟩,⟨Z3632,(R Z7059 u10 10),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R Z7267 u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z4900 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z5658,Z1919,Z1919⟩,⟨(R u121 Z2949 121),(R Z6745 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z4267,(R (R Z7481 u104 104) u116 116),Z294⟩,⟨(R u71 Z1169 71),Z5276,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z5810,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3255,(R Z6841 u99 99),Z3255,Z3255⟩⟩,⟨⟨Z493,(R (R Z4467 u32 32) u96 96),(R (R Z7625 u104 104) u116 116),Z493⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u112 Z2429 112),Z6194,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,Z6956,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4750 u76 76),(R Z7771 u104 104),(R u7 Z710 7)⟩,⟨Z1739,Z5524,Z1739,Z1739⟩,⟨(R (R Z2688 u20 20) u56 56),Z6510,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3670,(R Z7087 u10 10),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7326,(R u65 Z66 65)⟩,⟨Z1041,(R (R Z4985 u32 32) u96 96),Z1041,Z1041⟩,⟨Z1969,Z5697,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6765,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7526 u104 104),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5316 u91 91),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2221 108),Z5871,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,(R Z6861 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4510,(R (R Z7668 u99 99) u104 104),(R (R Z569 u10 10) u44 44)⟩,⟨Z1490,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6995,Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R Z4801 u76 76) u91 91),(R (R Z7801 u99 99) u116 116),Z811⟩,⟨Z1759,(R (R Z5587 u32 32) u96 96),Z1759,Z1759⟩,⟨Z2767,Z6592,Z2767,Z2767⟩,⟨Z3712,(R Z7137 u10 10),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4032 u76 76),(R Z7375 u116 116),(R Z162 u20 20)⟩,⟨Z1075,Z5050,Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z5738,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z6791 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4404,(R Z7552 u104 104),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5347 u32 32) u96 96),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2310,(R Z6022 u116 116),Z2310,Z2310⟩,⟨Z3376,(R Z6886 u10 10),Z3376,Z3376⟩⟩,⟨⟨Z644,Z4604,(R Z7712 u99 99),Z644⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5467 u91 91),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6374 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3574,Z7024,Z3574,Z3574⟩⟩,⟨⟨Z882,(R (R (R Z4829 u32 32) u76 76) u96 96),Z882,Z882⟩,⟨Z1818,(R (R Z5607 u32 32) u96 96),Z1818,Z1818⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6666 u116 116),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3757,(R (R (R Z7165 u10 10) u104 104) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,Z7251,(R u1 Z18 1)⟩,⟨Z932,(R Z4857 u76 76),Z932,Z932⟩,⟨Z1888,(R (R Z5639 u32 32) u96 96),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6726 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z263,Z4215,(R Z7459 u116 116),Z263⟩,⟨Z1121,(R (R Z5245 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6820,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,(R (R Z4446 u32 32) u96 96),Z7602,Z473⟩,⟨Z1347,Z5381,Z1347,Z1347⟩,⟨(R u126 Z2391 126),(R Z6120 u10 10),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z6915 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z691,Z4716,(R Z7748 u99 99),Z691⟩,⟨Z1712,(R (R Z5510 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,⟨Z3642,(R Z7067 u10 10),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7275 u99 99),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z4942,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z6750,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,Z4278,Z7502,Z298⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2175 108),Z5826,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3259 u128 128),Z6847,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z500,Z4478,(R Z7641 u116 116),Z500⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u112 Z2435 112),Z6210,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3498,Z6972,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4775 u76 76),(R Z7776 u99 99),(R u7 Z719 7)⟩,⟨Z1744,Z5530,Z1744,Z1744⟩,⟨Z2719,Z6536,Z2719,Z2719⟩,⟨Z3675,(R Z7097 u10 10),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3976 u76 76),Z7337,(R u65 Z70 65)⟩,⟨Z1048,(R (R Z4990 u32 32) u96 96),Z1048,Z1048⟩,⟨(R Z1974 u104 104),Z5704,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4328 u91 91),(R Z7532 u99 99),Z334⟩,⟨(R u57 Z1248 57),(R Z5323 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5972,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3337,(R Z6866 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z602,Z4531,(R Z7676 u116 116),Z602⟩,⟨Z1498,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨(R u121 Z2542 121),Z6304,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7001,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4805 u76 76) u91 91),(R (R Z7810 u104 104) u116 116),(R u65 Z840 65)⟩,⟨Z1763,(R (R Z5592 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u126 Z2803 126),(R Z6612 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3718,(R (R Z7145 u10 10) u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4046 u76 76),(R Z7386 u116 116),(R Z166 u20 20)⟩,⟨Z1082,Z5204,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R Z6799 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4422 u32 32) u96 96),(R (R Z7559 u104 104) u116 116),(R u71 Z368 71)⟩,⟨Z1317,Z5352,Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6032 u10 10),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R Z6890 u10 10),Z3384,Z3384⟩⟩,⟨⟨Z650,Z4632,Z7720,Z650⟩,⟨Z1594,(R Z5473 u91 91),Z1594,Z1594⟩,⟨(R Z2607 u116 116),Z6390,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3589,(R Z7037 u10 10),Z3589,Z3589⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z4834 u32 32) u76 76) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1824,(R (R Z5612 u32 32) u96 96),Z1824,Z1824⟩,⟨(R u120 Z2852 120),(R (R Z6684 u104 104) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3778,Z7182,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R Z7258 u99 99),(R u65 Z22 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4866 u76 76),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1897,(R (R Z5645 u32 32) u96 96),Z1897,Z1897⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6732 u10 10),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z269,Z4240,(R Z7466 u116 116),Z269⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z5788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6826,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4451 u32 32) u96 96),(R Z7607 u104 104),Z485⟩,⟨Z1361,Z5389,Z1361,Z1361⟩,⟨Z2412,(R Z6136 u10 10),Z2412,Z2412⟩,⟨Z3456,Z6926,Z3456,Z3456⟩⟩,⟨⟨Z696,(R Z4740 u76 76),(R Z7754 u104 104),Z696⟩,⟨Z1723,(R (R Z5515 u32 32) u96 96),Z1723,Z1723⟩,⟨(R (R Z2663 u99 99) u116 116),Z6470,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3649,(R Z7073 u10 10),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7281 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),(R Z4964 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6755,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4292,Z7512,(R u7 Z315 7)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),Z5290,(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),(R Z6851 u104 104),(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64)⟩⟩,⟨⟨Z519,Z4491,(R Z7650 u116 116),Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5426 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6232,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3505,(R Z6980 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4780 u76 76),Z7784,(R u7 Z725 7)⟩,⟨Z1751,Z5561,Z1751,Z1751⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6550 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3690,(R Z7118 u10 10),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3999 u32 32) u76 76) u96 96),Z7356,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5010,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6776,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4370 u32 32) u96 96),(R Z7539 u99 99),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5332,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5992,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩,⟨⟨Z615,Z4539,(R Z7692 u104 104),Z615⟩,⟨(R u126 Z1536 126),(R Z5449 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2550 121),Z6328,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3551,Z7010,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4812 u76 76) u91 91),(R Z7822 u99 99),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5597 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6636 u99 99) u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3735,(R (R Z7150 u10 10) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4072 u32 32) u96 96),Z7413,(R Z189 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5220 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2053 u56 56),Z5752,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6805,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z410 u10 10),(R (R Z4426 u32 32) u96 96),Z7582,(R Z410 u10 10)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3390,(R (R Z6894 u10 10) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4648,Z7733,(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5483 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R Z2612 u116 116),Z6404,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3595,(R Z7044 u10 10),Z3595,Z3595⟩⟩,⟨⟨Z899,(R Z4839 u76 76),Z899,Z899⟩,⟨Z1831,(R (R Z5617 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u120 Z2856 120),(R Z6712 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3784,Z7196,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,Z7209,(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z4845 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1859 108),(R (R Z5624 u32 32) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2862,Z6718,Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4191,Z7444,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R (R Z5236 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6811 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4431 u32 32) u96 96),(R Z7592 u104 104),(R u65 Z424 65)⟩,⟨Z1338,Z5371,Z1338,Z1338⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6080,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3428,(R Z6900 u10 10),Z3428,Z3428⟩⟩,⟨⟨Z680,Z4691,(R Z7739 u116 116),Z680⟩,⟨(R u1 Z1672 1),(R Z5499 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6422 u99 99),Z2623,Z2623⟩,⟨Z3611,(R (R Z7051 u10 10) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,Z7264,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z4892 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1905,Z5653,Z1905,Z1905⟩,⟨(R u57 Z2946 57),(R (R Z6741 u10 10) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,(R (R Z4263 u32 32) u96 96),Z7476,Z289⟩,⟨(R u71 Z1163 71),Z5268,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5805,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6838,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4463 u32 32) u96 96),Z7620,(R Z490 u76 76)⟩,⟨Z1397,Z5404,Z1397,Z1397⟩,⟨(R Z2426 u48 48),Z6172,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3472,Z6951,Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z4746 u76 76),Z7767,Z703⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨Z2674,(R Z6488 u116 116),Z2674,Z2674⟩,⟨Z3661,(R Z7081 u10 10),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7308,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4981 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4306,Z7523,(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5306,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2214 u44 44),Z5859,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨Z552,Z4500,Z7661,Z552⟩,⟨Z1484,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z6992,Z3522,Z3522⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4797 u76 76),(R Z7797 u99 99),(R (R Z783 u32 32) u48 48)⟩,⟨Z1756,Z5582,Z1756,Z1756⟩,⟨Z2761,(R Z6576 u99 99),Z2761,Z2761⟩,⟨Z3707,(R (R Z7132 u10 10) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),Z7367,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6786 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4384,(R Z7546 u99 99),(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),(R (R Z5343 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6008,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3372,(R Z6881 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z631,Z4575,Z7706,Z631⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨Z2576,Z6356,Z2576,Z2576⟩,⟨Z3569,(R (R Z7017 u99 99) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z859,(R (R (R Z4826 u32 32) u76 76) u96 96),(R (R Z7835 u104 104) u116 116),Z859⟩,⟨Z1788,(R (R Z5603 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2825,(R Z6654 u104 104),Z2825,Z2825⟩,⟨Z3753,(R Z7160 u10 10),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,Z7232,(R u1 Z15 1)⟩,⟨Z910,(R Z4851 u76 76),Z910,Z910⟩,⟨Z1876,(R (R Z5630 u32 32) u96 96),Z1876,Z1876⟩,⟨Z2868,Z6723,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4203 u32 32) u96 96),Z7453,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R (R Z5241 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u57 Z2099 57),Z5775,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3199 126),(R Z6816 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4438 u32 32) u96 96),Z7597,(R u65 Z431 65)⟩,⟨Z1343,Z5376,Z1343,Z1343⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6100,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3441,Z6909,Z3441,Z3441⟩⟩,⟨⟨Z684,Z4704,(R Z7743 u104 104),Z684⟩,⟨(R u65 Z1703 65),(R Z5505 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z6432 u104 104),Z2637,Z2637⟩,⟨Z3633,(R (R Z7061 u10 10) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R Z7270 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z4903 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1920,Z5659,Z1920,Z1920⟩,⟨(R u121 Z2950 121),(R (R Z6746 u10 10) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,Z4271,Z7491,Z295⟩,⟨(R u71 Z1171 71),Z5277,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z5812,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3256,Z6842,Z3256,Z3256⟩⟩,⟨⟨Z496,(R (R Z4468 u32 32) u96 96),Z7633,Z496⟩,⟨(R (R Z1415 u20 20) u32 32),Z5413,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u112 Z2430 112),Z6196,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,(R Z6957 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4771 u32 32) u76 76) u96 96),Z7773,(R u7 Z713 7)⟩,⟨Z1740,Z5526,Z1740,Z1740⟩,⟨(R (R Z2689 u20 20) u56 56),Z6512,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3671,(R (R Z7088 u10 10) u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3890,Z7332,(R u65 Z67 65)⟩,⟨(R Z1044 u23 23),(R (R Z4986 u32 32) u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1971 u104 104),Z5698,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6766,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7529 u116 116),(R u71 Z329 71)⟩,⟨Z1235,(R Z5317 u91 91),Z1235,Z1235⟩,⟨(R u108 Z2222 108),Z5956,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4520,(R (R Z7671 u99 99) u116 116),(R (R Z570 u10 10) u44 44)⟩,⟨Z1495,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u121 Z2535 121),(R Z6276 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,(R Z6996 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u76 76) u91 91),(R Z7803 u104 104),(R u1 Z814 1)⟩,⟨Z1760,(R (R Z5588 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2769,(R Z6596 u116 116),Z2769,Z2769⟩,⟨Z3713,(R (R Z7138 u10 10) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R Z4036 u76 76),(R Z7377 u99 99),Z163⟩,⟨Z1076,Z5056,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),Z6793,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4408,Z7554,(R u71 Z363 71)⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5348 u32 32) u96 96),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6024 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z6887 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u79 79),Z4616,(R (R Z7713 u99 99) u104 104),(R Z646 u79 79)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5469 u91 91),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6376 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3575,(R Z7025 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z883,(R (R (R Z4830 u32 32) u76 76) u96 96),Z883,Z883⟩,⟨Z1819,(R (R Z5608 u32 32) u96 96),Z1819,Z1819⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6668 u116 116),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3763,(R (R Z7170 u10 10) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7255 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4858 u76 76),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1893,(R (R Z5641 u32 32) u96 96),Z1893,Z1893⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6728,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z265,Z4220,(R Z7461 u99 99),Z265⟩,⟨Z1123,(R (R Z5246 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z5782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6821,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z476,(R (R Z4447 u32 32) u96 96),(R Z7603 u116 116),Z476⟩,⟨Z1349,Z5382,Z1349,Z1349⟩,⟨(R u126 Z2393 126),(R Z6124 u10 10),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6919,Z3447,Z3447⟩⟩,⟨⟨Z692,Z4730,(R (R Z7749 u99 99) u104 104),Z692⟩,⟨Z1715,(R (R Z5511 u32 32) u96 96),Z1715,Z1715⟩,⟨(R (R Z2660 u99 99) u116 116),Z6460,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3644,(R Z7069 u10 10),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R (R Z7276 u99 99) u116 116),Z35⟩,⟨(R u84 Z1008 84),Z4950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z5664,Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6751,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4282,(R Z7505 u99 99),(R u7 Z302 7)⟩,⟨Z1182,Z5284,Z1182,Z1182⟩,⟨(R u108 Z2177 108),Z5828,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3260 u128 128),Z6848,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z503,Z4482,(R Z7645 u99 99),Z503⟩,⟨Z1447,(R Z5420 u91 91),Z1447,Z1447⟩,⟨Z2439,Z6212,Z2439,Z2439⟩,⟨Z3500,(R Z6975 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4776 u76 76),(R (R Z7777 u99 99) u104 104),(R u7 Z720 7)⟩,⟨Z1746,Z5534,Z1746,Z1746⟩,⟨Z2735,(R Z6542 u99 99),Z2735,Z2735⟩,⟨Z3677,(R Z7098 u10 10),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R Z7338 u104 104),(R u65 Z71 65)⟩,⟨(R Z1049 u23 23),Z4996,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z6772 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4352 u91 91),Z7533,(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R Z5325 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2270 108),Z5980,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3339,(R (R Z6867 u99 99) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z605,Z4532,Z7677,Z605⟩,⟨Z1499,(R Z5443 u91 91),Z1499,Z1499⟩,⟨(R u121 Z2544 121),Z6310,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4807 u76 76) u91 91),(R Z7815 u116 116),(R u65 Z843 65)⟩,⟨Z1764,(R (R Z5593 u32 32) u96 96),Z1764,Z1764⟩,⟨(R u126 Z2806 126),Z6620,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3719,(R Z7146 u10 10),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4060,Z7387,(R u84 Z179 84)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨(R (R Z2024 u99 99) u104 104),Z5746,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z3069 u91 91),Z6800,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4423 u32 32) u96 96),Z7568,(R Z386 u104 104)⟩,⟨Z1319,Z5353,Z1319,Z1319⟩,⟨Z2330,Z6036,Z2330,Z2330⟩,⟨Z3385,(R Z6891 u10 10),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u79 79),Z4642,(R Z7721 u116 116),(R Z651 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5476 u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R Z2608 u116 116),Z6392,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3591,(R Z7038 u10 10),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,(R (R Z5613 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u120 Z2853 120),(R Z6688 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3780,Z7185,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7259,(R u65 Z23 65)⟩,⟨(R Z943 u23 23),(R Z4868 u76 76),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1898,(R (R Z5646 u32 32) u96 96),Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z6733 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,Z4248,(R Z7468 u99 99),Z270⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z5791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z6828,Z3211,Z3211⟩⟩,⟨⟨Z486,(R (R Z4452 u32 32) u96 96),(R Z7612 u99 99),Z486⟩,⟨Z1363,Z5392,Z1363,Z1363⟩,⟨Z2413,(R (R Z6144 u10 10) u99 99),Z2413,Z2413⟩,⟨Z3458,Z6931,Z3458,Z3458⟩⟩,⟨⟨Z699,(R Z4741 u76 76),(R Z7757 u116 116),Z699⟩,⟨Z1724,(R (R Z5516 u32 32) u96 96),Z1724,Z1724⟩,⟨(R (R Z2664 u99 99) u116 116),Z6472,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3651,(R (R Z7075 u10 10) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7282,(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4965 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨(R u121 Z2958 121),Z6756,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4296,(R Z7515 u99 99),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56),Z5291,(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56),(R (R (R (R Z1207 u20 20) u23 23) u32 32) u56 56)⟩,⟨Z2207,Z5853,Z2207,Z2207⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4492,Z7651,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5427 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6236,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3506,Z6982,Z3506,Z3506⟩⟩,⟨⟨Z758,(R Z4782 u76 76),(R Z7785 u116 116),Z758⟩,⟨Z1752,Z5564,Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6552 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3691,(R Z7122 u10 10),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4000 u32 32) u76 76) u96 96),(R Z7357 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5017,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z6777 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4371 u32 32) u96 96),(R Z7541 u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2276 108),Z5996,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3353,(R Z6872 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z618,Z4548,Z7696,Z618⟩,⟨(R u126 Z1544 126),(R Z5450 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),(R Z6332 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,(R Z7011 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4813 u32 32) u76 76) u96 96),(R (R Z7824 u99 99) u104 104),(R u65 Z851 65)⟩,⟨Z1776,(R (R Z5598 u32 32) u96 96),Z1776,Z1776⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6644 u99 99),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3737,(R (R Z7152 u10 10) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4080,Z7417,Z194⟩,⟨Z1103,(R Z5221 u91 91),Z1103,Z1103⟩,⟨(R (R Z2054 u48 48) u56 56),Z5755,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u108 Z3107 108),Z6806,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4427 u32 32) u96 96),Z7588,(R u65 Z415 65)⟩,⟨Z1328,Z5363,Z1328,Z1328⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3403,(R Z6895 u10 10),Z3403,Z3403⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4678,(R Z7734 u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5486 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2613,Z6410,Z2613,Z2613⟩,⟨Z3596,(R Z7045 u10 10),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z901 84),(R Z4840 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R (R Z5619 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u120 Z2857 120),(R Z6713 u10 10),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3786,(R Z7200 u116 116),Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39167 ok39167)
