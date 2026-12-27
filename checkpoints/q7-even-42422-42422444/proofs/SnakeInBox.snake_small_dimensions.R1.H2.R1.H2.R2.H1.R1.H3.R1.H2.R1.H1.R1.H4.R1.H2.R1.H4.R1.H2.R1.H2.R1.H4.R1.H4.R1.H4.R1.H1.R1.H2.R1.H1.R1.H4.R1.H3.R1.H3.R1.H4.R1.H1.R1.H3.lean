import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822176175558769311768) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 954875278034370636) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 7453376403172240179226) (lf 125908377247941) (lf 125908377247941)) (lf 131407344681134)) (node (node (lf 647215) (lf 8633832917002489233436) (lf 647215) (lf 647215)) (node (lf 3288670217) (lf 936831194992132104) (lf 3288670217) (lf 3288670217)) (node (lf 14966989007) (lf 7231916400593078714404) (lf 14966989007) (lf 14966989007)) (lf 3178773)) (node (node (lf 810733705035423890) (lf 7822338313941447966760) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468967) (lf 7010429357724455305228) (lf 7449468967) (lf 7449468967)) (node (lf 9076770979996205891734) (lf 8560199070791429079082) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3342687)) (node (node (lf 120407194837147) (lf 8043699249423435006004) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421737) (lf 7231844335302459260950) (lf 3691421737) (lf 3691421737)) (node (lf 6913024067) (lf 972891881875374148) (lf 6913024067) (lf 6913024067)) (lf 1026913083346157608))) (node (node (node (lf 2483101701) (lf 7896017195049270280216) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 8412679184486756958292) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661100425350) (lf 936839992695898144) (lf 117661100425350) (lf 117661100425350)) (lf 1859795)) (node (node (lf 7600842271574581133446) (lf 8043600157037493141532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1044931881915957384) (lf 8560009900915381501960) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5839167571) (lf 8781695104366632828964) (lf 5839167571) (lf 5839167571)) (lf 3490079)) (node (node (lf 118209782145171) (lf 8634058103580927934504) (lf 118209782145171) (lf 118209782145171)) (node (lf 401449) (lf 8560027917512914272268) (lf 401449) (lf 401449)) (node (lf 1794139) (lf 936857585955946544) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 18143888187405) (lf 8412697181293080428596) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 6494019608349008805910) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108474179749) (lf 8781650089261079969866) (lf 128108474179749) (lf 128108474179749)) (lf 837769595577647158))) (node (node (node (lf 79790579942186610048679940) (lf 7822338305145354944536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 810742502202319010) (lf 8634058128869695373398) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291233317385855918090) (lf 8560145022098342395936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1908953)) (node (node (lf 14027071633) (lf 981870487116922908) (lf 14027071633) (lf 14027071633)) (node (lf 129205167055019) (lf 8560036922513145774088) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933445) (lf 7453376409769309945894) (lf 5704933445) (lf 5704933445)) (lf 3260715)) (node (node (lf 1677893641) (lf 8412634126500250615852) (lf 1677893641) (lf 1677893641)) (node (lf 12550856883) (lf 936859782563315724) (lf 12550856883) (lf 12550856883)) (node (lf 745549) (lf 7305793463174249873470) (lf 745549) (lf 745549)) (lf 3219847)) (node (node (lf 4228112411) (lf 8043735279319965663286) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 8781541974282720559126) (lf 105015575691422) (lf 105015575691422)) (lf 7047274597) (lf 116557293027412))) (node (node (node (lf 80999653353768227677749252) (lf 8412697165899917639704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783718705347707014) (lf 5682227753418909384712) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 1044949473497514016) (lf 114912724082885) (lf 114912724082885)) (lf 3482023)) (node (node (lf 1220629) (lf 7822230227550390878248) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 936856483759947784) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834326425623) (lf 7969786166841337839658) (lf 47834326425623) (lf 47834326425623)) (lf 3408193)) (node (node (lf 720660063086346376) (lf 1053936877919060012) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 8560027921910960783380) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 8560199081786545356862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 83571944194072)) (node (node (lf 1318945) (lf 7822338323837052616762) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 936836693758312474) (lf 13624729795) (lf 13624729795)) (lf 131407411765419) (lf 6198808653873847435288)))) (node (node (node (node (lf 1138823) (lf 8412471985918548705304) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 8634040108973627719756) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276964839618) (lf 8560199061995336056858) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 24696963176)) (node (node (lf 1302673) (lf 8412490002516081475612) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 5903651732698609958920) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 8191147092427720228900) (lf 16040714443) (lf 16040714443)) (lf 3293461)) (node (node (lf 954862087519273109) (lf 7896161319033439420456) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040468655) (lf 6493929530858903093260) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 1071971071932874794) (lf 5973401685) (lf 5973401685)) (lf 3391845)) (node (node (lf 120409073901723) (lf 7896161325630509187124) (lf 120409073901723) (lf 120409073901723)) (node (lf 434201) (lf 8191075027137100775446) (lf 434201) (lf 434201)) (node (lf 15772442819) (lf 972891882009591878) (lf 15772442819) (lf 15772442819)) (lf 94567060521004))) (node (node (node (lf 4630618117) (lf 810731502655930392) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 8412697198885266473044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012421) (lf 8781415878990712094752) (lf 7047012421) (lf 7047012421)) (lf 974951)) (node (node (lf 3288473613) (lf 8043699236229295472668) (lf 3288473613) (lf 3288473613)) (node (lf 58827831877675) (lf 7453223270889304653832) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 7969786164642314584102) (lf 6107586627) (lf 6107586627)) (lf 3277089)) (node (node (lf 7896026202252887867526) (lf 1026913080863129640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318457409704) (lf 8560054939110678544396) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232909840411) (lf 7969903263730184568880) (lf 52232909840411) (lf 52232909840411)) (lf 3457393)) (node (node (lf 88521223348365) (lf 98962892390452) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 7969786155846221561878) (lf 4228341815) (lf 4228341815)) (node (lf 125909249589412) (lf 1044957173300133982) (lf 125909249589412) (lf 125909249589412)) (lf 100064887046198))) (node (node (node (lf 92368641532038) (lf 918817893713018904) (lf 92368641532038) (lf 92368641532038)) (node (lf 1026919682631073957) (lf 1026938369630568534) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410282221763) (lf 936856485370560544) (lf 120410282221763) (lf 120410282221763)) (lf 210014640652382)) (node (node (lf 1812111379) (lf 1053928081825988636) (lf 1812111379) (lf 1812111379)) (node (lf 8633913991695816810634) (lf 7969786148149640167432) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311307530437) (lf 936859784308146214) (lf 119311307530437) (lf 119311307530437)) (lf 3440941)) (node (node (lf 5972959257) (lf 8412670155297269645356) (lf 5972959257) (lf 5972959257)) (node (lf 12550824083) (lf 5903633724897170210836) (lf 12550824083) (lf 12550824083)) (node (lf 794653) (lf 8191237178713918963774) (lf 794653) (lf 794653)) (lf 3408255)) (node (node (lf 6375858207) (lf 8634031089679745056822) (lf 6375858207) (lf 6375858207)) (node (lf 4228259873) (lf 8560199059796312801302) (lf 4228259873) (lf 4228259873)) (lf 7047258153) (lf 981902375571374166))) (node (node (node (lf 112710479126669) (lf 83569729601560) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 5682263782215928414216) (lf 1384489) (lf 1384489)) (node (lf 114362968260804) (lf 8560289137286418513952) (lf 114362968260804) (lf 114362968260804)) (lf 3260681)) (node (node (lf 83418980732527781374738436) (lf 8412526037910170271784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 792728653582860428) (lf 8191246156226359771144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215052822) (lf 7305766430581369323562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457347)) (node (node (lf 972865490711117960) (lf 7896026217641687826484) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 7231979442191768993812) (lf 3691307031) (lf 3691307031)) (node (lf 1004422578034032798) (lf 1044949475510779966) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 819740903416971292)) (node (node (lf 53328528744465) (lf 8043735281518988918842) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 7453232287984164061210) (lf 15235375299) (lf 15235375299)) (lf 130857655943338) (lf 7526974227183351070744)))) (node (node (node (node (lf 1335435) (lf 7822194189957278826520) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1026932871938179148) (lf 15235063971) (lf 15235063971)) (node (lf 6912860231) (lf 1071971070859132954) (lf 6912860231) (lf 6912860231)) (lf 24696913968)) (node (node (lf 1433739) (lf 8043591149838238384156) (lf 1433739) (lf 1433739)) (node (lf 128104447402121) (lf 6493974564656153624584) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 7453340379872779288612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 954855486825070632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 7453178237092054122508) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 936853187909369904) (lf 6510288981) (lf 6510288981)) (lf 3359079)) (node (node (lf 8043618171440365453450) (lf 954862083894837300) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 7453223278585886048278) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 8191327255104513048646) (lf 57731139018789) (lf 57731139018789)) (lf 954862086109429812))) (node (node (node (lf 188423) (lf 7822239225953552613400) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 116555078434900) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047012361) (lf 7969786161343779700768) (lf 7047012361) (lf 7047012361)) (lf 7986798647)) (node (node (lf 9731940489) (lf 7896161312436369653788) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 8560027915313891016712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 7305766428382346068006) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 18143619768341) (lf 8043591158634331406380) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318323159184) (lf 7969786150348663422988) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610245001371) (lf 972891880533196848) (lf 122610245001371) (lf 122610245001371)) (lf 3359091)) (node (node (lf 86321998758028) (lf 7527109351664846848054) (lf 86321998758028) (lf 86321998758028)) (node (lf 516127) (lf 8191210135125922136086) (lf 516127) (lf 516127)) (node (lf 65427989127207) (lf 8781695136252470034526) (lf 65427989127207) (lf 65427989127207)) (lf 102263910301754))) (node (node (node (lf 352267) (lf 8412670144302153367576) (lf 352267) (lf 352267)) (node (lf 88859811084653856798556166) (lf 1026940568653824090) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 8560181050895361425440) (lf 129207314800843) (lf 129207314800843)) (lf 3162371)) (node (node (lf 12013707411) (lf 6641602578033813061672) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131685) (lf 7231979435594699227144) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708308) (lf 8781559997477323096102) (lf 118761551708308) (lf 118761551708308)) (lf 3277113)) (node (node (lf 119307280507029) (lf 963864884700430380) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187605) (lf 7969669061156398088212) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 936857586895470654) (lf 1826911) (lf 1826911)) (lf 3539327)) (node (node (lf 12819112095) (lf 963870382661222454) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1044949472826425366) (lf 4765294659) (lf 4765294659)) (lf 15638233256) (lf 1026940571136852058))) (node (node (node (lf 918820095555379338) (lf 1053925882802782232) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670247) (lf 936830095480487944) (lf 3288670247) (lf 3288670247)) (node (lf 114362968211596) (lf 936839992964333604) (lf 114362968211596) (lf 114362968211596)) (lf 3244301)) (node (node (lf 117108257235091) (lf 8043600163634562908200) (lf 117108257235091) (lf 117108257235091)) (node (lf 96768634421388) (lf 8781559980984648679432) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441649815) (lf 8560145027595900534826) (lf 119311441649815) (lf 119311441649815)) (lf 3391829)) (node (node (lf 32437673615379) (lf 819754095073476660) (lf 32437673615379) (lf 32437673615379)) (node (lf 100617327796375) (lf 7453376399873705295892) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338137) (lf 8781623061066245931070) (lf 6510338137) (lf 6510338137)) (lf 85770967498780)) (node (node (lf 88521223381137) (lf 963872581281824826) (lf 88521223381137) (lf 88521223381137)) (node (lf 6778560579) (lf 936842191316533274) (lf 6778560579) (lf 6778560579)) (lf 7449960551) (lf 702645111196188696)))) (node (node (node (node (lf 1597603) (lf 6715425574329711493144) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 8634103159368411021388) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 7453223284083444187168) (lf 56630687948871) (lf 56630687948871)) (lf 1666396739890462770)) (node (node (lf 1695879) (lf 8633886960198017777692) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 7453205256490795139080) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912791199888) (lf 7453376408669798318116) (lf 114912791199888) (lf 114912791199888)) (lf 3195163)) (node (node (lf 100615582834835) (lf 8412679160297501147176) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 8191075021639542636556) (lf 3288703017) (lf 3288703017)) (node (lf 119311441764505) (lf 7453367408067613327408) (lf 119311441764505) (lf 119311441764505)) (lf 3391851)) (node (node (lf 18143888236557) (lf 8412679166894570913844) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 7305658333195195957270) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727093284) (lf 8781650087062056714310) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 98965375418420))) (node (node (node (lf 1368199) (lf 8412535036313332006936) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 1053958868151615572) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159817) (lf 7453340377673756033056) (lf 7047159817) (lf 7047159817)) (lf 16577650871)) (node (node (lf 10805715081) (lf 954848889755303964) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 7453232278088559411208) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 8560145025396877279270) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 2214797335) (lf 7822239236948668891180) (lf 2214797335) (lf 2214797335)) (node (lf 12282405043) (lf 7969849200743446724620) (lf 12282405043) (lf 12282405043)) (node (lf 122060489179290) (lf 8781623053369664536624) (lf 122060489179290) (lf 122060489179290)) (lf 3539315)) (node (node (lf 2214846487) (lf 8412553067204515938358) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 936856484699471894) (lf 860289795624386718) (lf 860289795624386718)) (lf 108203214782563847118798886) (lf 112159246516300))) (node (node (node (lf 1400971) (lf 963853889584152600) (lf 1400971) (lf 1400971)) (node (lf 100616656707747) (lf 1053967664244621408) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634058124478226456714) (lf 8560199065293870940192) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227907)) (node (node (lf 14161207443) (lf 774711501327269928) (lf 14161207443) (lf 14161207443)) (node (lf 1351106279510458404) (lf 7969849198544423469064) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1761367) (lf 8560289140584953397286) (lf 1761367) (lf 1761367)) (lf 3506491)) (node (node (lf 88520954912905) (lf 8634058105779951190060) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148162724) (lf 6051252713483388846100) (lf 12148162724) (lf 12148162724)) (node (lf 53332690001999) (lf 8781541996272953114686) (lf 53332690001999) (lf 53332690001999)) (lf 819738704125280280)) (node (node (lf 14966579355) (lf 8634058111277509328950) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8781695096670051434518) (lf 13356277955) (lf 13356277955)) (lf 1630363545428901930) (lf 125353654517856))) (node (node (node (lf 253969) (lf 7822176177757792567324) (lf 253969) (lf 253969)) (node (lf 3288670245) (lf 7010438362724686807048) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 936842191987621924) (lf 7449731143) (lf 7449731143)) (lf 3211535)) (node (node (lf 99516339658901) (lf 8043618178033072422952) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 1071971069651173384) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 7453376411968333201450) (lf 135804653068439) (lf 135804653068439)) (lf 3490135)) (node (node (lf 85232590957989897477251082) (lf 8412553066105004310580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974220161174) (lf 8781650059574266019860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1859683) (lf 7969885260326791331908) (lf 1859683) (lf 1859683)) (lf 819747500218302504)) (node (node (lf 88521290514576) (lf 7896161338824648720460) (lf 88521290514576) (lf 88521290514576)) (node (lf 6778691653) (lf 8191210137324945391642) (lf 6778691653) (lf 6778691653)) (lf 7449960551) (lf 6346436649659320827928))))) (node (node (node (node (node (lf 286725) (lf 7895963151853741735960) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8634031101774372962380) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 936859783502839834) (lf 116561924366530) (lf 116561924366530)) (lf 131407344681134)) (node (node (lf 81605370723245044590002182) (lf 6641602571436743295004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046832169) (lf 7969669054559328321544) (lf 7046832169) (lf 7046832169)) (node (lf 16040730831) (lf 7453277329477995986980) (lf 16040730831) (lf 16040730831)) (lf 3195157)) (node (node (lf 954848893111279762) (lf 8043699242826365239336) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702699) (lf 7453151215494289850380) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061472918) (lf 8781559999676346351658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490145)) (node (node (lf 102814874558611) (lf 918833286473154612) (lf 102814874558611) (lf 102814874558611)) (node (lf 450601) (lf 7453205264187376533526) (lf 450601) (lf 450601)) (node (lf 15772459235) (lf 1044949475913433156) (lf 15772459235) (lf 15772459235)) (lf 92368037265448))) (node (node (node (lf 4630585349) (lf 8043591147639215128600) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 963886875335639124) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661570228358) (lf 7969741125347505913888) (lf 117661570228358) (lf 117661570228358)) (lf 1859763)) (node (node (lf 1187857) (lf 819740900531290140) (lf 1187857) (lf 1187857)) (node (lf 1044931881915941000) (lf 6125057697579801018376) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 7453250308979743342630) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 118209782210711) (lf 1026913080728879144) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 7453232280287582666764) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087627) (lf 7969885249331675054128) (lf 6376087627) (lf 6376087627)) (lf 3375473)) (node (node (lf 88521223397525) (lf 981883681659109428) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 7453250300183650320406) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558718603460) (lf 999917878491463768) (lf 127558718603460) (lf 127558718603460)) (lf 954863185621057590))) (node (node (node (lf 92919001391241) (lf 7896125281440327368728) (lf 92919001391241) (lf 92919001391241)) (node (lf 1026915284316102818) (lf 1026938369496318038) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 113813212455107) (lf 8781505950983259668512) (lf 113813212455107) (lf 113813212455107)) (lf 16510681304)) (node (node (lf 14027202705) (lf 8412697168098940895260) (lf 14027202705) (lf 14027202705)) (node (lf 129205167022243) (lf 7453250292487068925960) (lf 129205167022243) (lf 129205167022243)) (node (lf 5973385237) (lf 936857585284857894) (lf 5973385237) (lf 5973385237)) (lf 3309867)) (node (node (lf 48929945329673) (lf 7896161321232462676012) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388643) (lf 7969903243938975268876) (lf 12282388643) (lf 12282388643)) (node (lf 745501) (lf 7453367415764194721854) (lf 745501) (lf 745501)) (lf 3416479)) (node (node (lf 6375596059) (lf 954863183003811894) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 936859783234404374) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731273498665) (lf 116557561462868))) (node (node (node (lf 81000833945388945089052676) (lf 981868288496320536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 819747502366670982) (lf 5903588682303826657288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 8191327234213792120864) (lf 114912724082829) (lf 114912724082829)) (lf 3178761)) (node (node (lf 15944596496403) (lf 7896017203845363302440) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318390292621) (lf 7453376393276635529224) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 8560081977201117233194) (lf 52232641372183) (lf 52232641372183)) (lf 3440961)) (node (node (lf 972865490711134356) (lf 6863008549512073887796) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691405351) (lf 7453232284685629177876) (lf 3691405351) (lf 3691405351)) (node (lf 122610245099727) (lf 8781560010671462629438) (lf 122610245099727) (lf 122610245099727)) (lf 83572212629528)) (node (node (lf 2214830105) (lf 918836585008037946) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 6272631660065350516762) (lf 14161600707) (lf 14161600707)) (lf 129207851638955) (lf 6346382606463792283672)))) (node (node (node (node (lf 1335431) (lf 756688307127386136) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 981896875395989580) (lf 11208532131) (lf 11208532131)) (node (lf 125358554316997) (lf 8781559990880253329434) (lf 125358554316997) (lf 125358554316997)) (lf 202317522337840)) (node (node (lf 1433745) (lf 8633850931400998748188) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 7453178234893030866952) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 8560081973902582349860) (lf 14966972615) (lf 14966972615)) (lf 3162391)) (node (node (lf 1237015) (lf 8043735271623384268840) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 7453160222693544607756) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 7231979457584931782704) (lf 6510288983) (lf 6510288983)) (lf 3424613)) (node (node (lf 120409073868947) (lf 8043735278220454035508) (lf 120409073868947) (lf 120409073868947)) (node (lf 335897) (lf 8560009908611962896406) (lf 335897) (lf 335897)) (node (lf 15772442787) (lf 999913479773864006) (lf 15772442787) (lf 15772442787)) (lf 819754097288069172))) (node (node (node (lf 2483200005) (lf 8633886957998994522136) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 981901273845153876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 7231916398394055458848) (lf 4765294601) (lf 4765294601)) (lf 974935)) (node (node (lf 2214731785) (lf 918820092333621276) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 936838891573641224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 8560081975002093977638) (lf 14430150867) (lf 14430150867)) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 8634103139577201721384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 797232803100295312) (lf 7010555458514021908492) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12765570287405265141786) (lf 8191264192615101841456) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 1053941275965521972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 7305766419586253045782) (lf 516155) (lf 516155)) (node (lf 127558718357668) (lf 1071978771064406110) (lf 127558718357668) (lf 127558718357668)) (lf 1026920779659116598))) (node (node (node (lf 92369178402950) (lf 7896161310237346398232) (lf 92369178402950) (lf 92369178402950)) (node (lf 1368103) (lf 1026940568519573594) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 8560172043696106668064) (lf 129206375243971) (lf 129206375243971)) (lf 210014640652350)) (node (node (lf 1812127763) (lf 1026906483793362972) (lf 1812127763) (lf 1812127763)) (node (lf 8633913990596238000266) (lf 8191147077034557440008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117112149942421) (lf 7969903258232626429990) (lf 117112149942421) (lf 117112149942421)) (lf 3522861)) (node (node (lf 5972893705) (lf 954857685848326188) (lf 5972893705) (lf 5972893705)) (node (lf 6863008549520194945170) (lf 7010438369321756573716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696397) (lf 8560172060188781084734) (lf 696397) (lf 696397)) (lf 3441023)) (node (node (lf 86441664369572614550798358) (lf 8043744286519220420662) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 401441) (lf 8781559988681230073878) (lf 401441) (lf 401441)) (lf 7047258153) (lf 117656804655190))) (node (node (node (lf 112711552868493) (lf 1053925882802733080) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663461) (lf 5903624711100845686792) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 8781695102167609573408) (lf 936861435992506508) (lf 936861435992506508)) (lf 3293449)) (node (node (lf 83418980840616371656237074) (lf 6863008542915004121128) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 96768634470564) (lf 936859782294880264) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311441748167) (lf 7453340383171314171946) (lf 119311441748167) (lf 119311441748167)) (lf 3195211)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 7986405415) (lf 7453340371076686266388) (lf 7986405415) (lf 7986405415)) (node (lf 122610177982622) (lf 1071971073275052094) (lf 122610177982622) (lf 122610177982622)) (lf 837755301926486044)) (node (node (lf 6509830169) (lf 954865382027067450) (lf 6509830169) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 936839992293244954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 129207784521898) (lf 7822122132363240767512)))) (node (node (node (node (lf 1597579) (lf 8043555118842196099096) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 112157031923788) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 8560262112390119358490) (lf 6912925767) (lf 6912925767)) (lf 974947)) (node (node (lf 1695883) (lf 810733701276532764) (lf 1695883) (lf 1695883)) (node (lf 97318121808009) (lf 7010483398720960593928) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027440332) (lf 7969849213937586257956) (lf 14027440332) (lf 14027440332)) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 8634031081983163662376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452263) (lf 6051252709085342334988) (lf 16040452263) (lf 16040452263)) (node (lf 5973385241) (lf 7969849220534656024624) (lf 5973385241) (lf 5973385241)) (lf 3424615)) (node (node (lf 8043618172539877081226) (lf 8634031088580233429044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 8191093041535610290198) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603338648727339076) (lf 8560262136579375169606) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 963869285364187188))) (node (node (node (lf 319495) (lf 7896026202248525037592) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 1053958868151566420) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159877) (lf 8781442900588476366880) (lf 7047159877) (lf 7047159877)) (lf 7986667575)) (node (node (lf 10805715085) (lf 8043735265026314502172) (lf 10805715085) (lf 10805715085)) (node (lf 96218878664867) (lf 6494001586253917896712) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698602707) (lf 7453340380972290916390) (lf 14698602707) (lf 14698602707)) (lf 3211559)) (node (node (lf 13745439023113) (lf 810742497369554988) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 8560081960708442816524) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 999913478297468976) (lf 120410684874907) (lf 120410684874907)) (lf 3391859)) (node (node (lf 87971467526284) (lf 7822257256844736544822) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341815) (lf 8560145016600784257046) (lf 4228341815) (lf 4228341815)) (lf 57731273252903) (lf 954875280517398604))) (node (node (node (lf 614411) (lf 954846690732048408) (lf 614411) (lf 614411)) (node (lf 88859811120682653817520134) (lf 8634103167064992415834) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 936859783905493024) (lf 129207314768067) (lf 129207314768067)) (lf 3187075)) (node (node (lf 14161191059) (lf 6715389554328785485864) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 7305766411889671651336) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 972891879862108198) (lf 972894631594852500) (lf 972894631594852500)) (lf 3359035)) (node (node (lf 88520954929289) (lf 8634040091381441675308) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557072917) (lf 6051225691885624573972) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 7969885257028256448574) (lf 53332690034775) (lf 53332690034775)) (lf 702645114081869848)) (node (node (lf 14966595743) (lf 981884780768084022) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 8191327228716233981974) (lf 5570617411) (lf 5570617411)) (lf 61030076604459) (lf 1053962168632688730))) (node (node (node (lf 918828891648401546) (lf 6346436651858344083484) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26940786663433) (lf 7969660047360073564168) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8191102056431446442020) (lf 1695823) (lf 1695823)) (lf 3260685)) (node (node (lf 99516339626131) (lf 819747497601056808) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 972891877848842248) (lf 3288719403) (lf 3288719403)) (node (lf 135804250415255) (lf 8781505956480817807402) (lf 135804250415255) (lf 135804250415255)) (lf 3473749)) (node (node (lf 50031738740763) (lf 7822257255745224917044) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 936859783100186644) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 8781650082664010203198) (lf 6510338081) (lf 6510338081)) (lf 1053928084040663068)) (node (node (lf 725166411895472272) (lf 981886979791339578) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 46734412128323) (lf 7453277323980437848090) (lf 46734412128323) (lf 46734412128323)) (lf 909419) (lf 8412417942723020161048)))) (node (node (node (node (lf 873787397950750854) (lf 6862999526919656341528) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15235113123) (lf 1053954470105104460) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 8560027928508030550048) (lf 118211393151171) (lf 118211393151171)) (lf 2023651)) (node (node (lf 1433759) (lf 6863008536317934354460) (lf 1433759) (lf 1433759)) (node (lf 792726454291169416) (lf 936836692550352904) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027440272) (lf 936859784173928484) (lf 14027440272) (lf 14027440272)) (lf 3244315)) (node (node (lf 100615985504407) (lf 963862686079828008) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703017) (lf 7010501415318493364236) (lf 3288703017) (lf 3288703017)) (node (lf 14564384921) (lf 936856486444302384) (lf 14564384921) (lf 14564384921)) (lf 3441003)) (node (node (lf 2214830107) (lf 963869283149594676) (lf 2214830107) (lf 2214830107)) (node (lf 105015911211163) (lf 7453232285785140805654) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425541) (lf 8781695123058330501190) (lf 128108474425541) (lf 128108474425541)) (lf 1026919680415924276))) (node (node (node (lf 1630343) (lf 819738701910687768) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 981902372954128470) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 936853186835628064) (lf 1663051) (lf 1663051)) (lf 2023657)) (node (node (lf 11879456905) (lf 8634031075386093895708) (lf 11879456905) (lf 11879456905)) (node (lf 129204227498147) (lf 936839991085285384) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 8781505954281794551846) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 1677910025) (lf 819749696624312364) (lf 1677910025) (lf 1677910025)) (node (lf 12550840499) (lf 8191210129628363997196) (lf 12550840499) (lf 12550840499)) (node (lf 120410617757850) (lf 8560289146082511536176) (lf 120410617757850) (lf 120410617757850)) (lf 3252619)) (node (node (lf 4228128799) (lf 837769593094619190) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192430) (lf 7453376400973216923670) (lf 105015844192430) (lf 105015844192430)) (lf 108203214782563847118569510) (lf 112159514951756))) (node (node (node (lf 1663115) (lf 8412679151501408124952) (lf 1663115) (lf 1663115)) (node (lf 100617059377319) (lf 128649974825056) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 8781559994178788212768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3252619)) (node (node (lf 12013756563) (lf 6715425583125804515368) (lf 12013756563) (lf 12013756563)) (node (lf 1351106279510458380) (lf 8191210127429340741640) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775721031) (lf 8781650069469870669862) (lf 52232775721031) (lf 52232775721031)) (lf 3522875)) (node (node (lf 119307817394325) (lf 1026915279752134700) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148162708) (lf 7010483405318030360596) (lf 12148162708) (lf 12148162708)) (node (lf 6510338135) (lf 936859785918758974) (lf 6510338135) (lf 6510338135)) (lf 837753102903230488)) (node (node (lf 12819095703) (lf 1026920777310273590) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 6051252716781923729434) (lf 13624713411) (lf 13624713411)) (lf 1630361895557480490) (lf 9060532320))) (node (node (node (lf 385041) (lf 8043537106642709839900) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 7231799291609604079624) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 7969759141945038684196) (lf 7449862223) (lf 7449862223)) (lf 3244303)) (node (node (lf 117108525703317) (lf 837761896110571560) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 8191327221019652587528) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571270) (lf 936859784576581674) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 8633913994989921583156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986125593821334) (lf 7453178242589612261398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6913040483) (lf 8560181070686570725444) (lf 6913040483) (lf 6913040483)) (lf 837761898996252712)) (node (node (lf 88521290481808) (lf 8043735291414593568844) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747289283) (lf 8781505947684724785178) (lf 117111747289283) (lf 117111747289283)) (lf 7449927759) (lf 6641584554839210524696))))) (node (node (node (node (node (lf 286739) (lf 8043537104443686584344) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8043744298613848326220) (lf 2886000675) (lf 2886000675)) (node (lf 125358017388738) (lf 7969903251635556663322) (lf 125358017388738) (lf 125358017388738)) (lf 16040706222)) (node (node (lf 1187979) (lf 8043555121041219354652) (lf 1187979) (lf 1187979)) (node (lf 7046766601) (lf 8191029983444245594120) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 936845490522554404) (lf 13893198023) (lf 13893198023)) (lf 3227925)) (node (node (lf 954862087250813074) (lf 918826689403387944) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879702695) (lf 6051207673089068548108) (lf 11879702695) (lf 11879702695)) (node (lf 9076798001593970114710) (lf 999913477894815786) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 120407060603027) (lf 8412634130898297126964) (lf 120407060603027) (lf 120407060603027)) (node (lf 450585) (lf 936836693489877014) (lf 450585) (lf 450585)) (node (lf 15369789635) (lf 8191327254005001420868) (lf 15369789635) (lf 15369789635)) (lf 92368305700904))) (node (node (node (lf 1409392645) (lf 810731502253277208) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 8634040113371674230868) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 8560036935707285307424) (lf 963883583311200390) (lf 963883583311200390)) (lf 1728691)) (node (node (lf 1140957193) (lf 8412535038512355262492) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 6493992579054663139336) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 7010555472807673069606) (lf 5704933443) (lf 5704933443)) (lf 3211553)) (node (node (lf 6715326495144419672198) (lf 92365822623784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318390276241) (lf 7453250294686092181516) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376087579) (lf 8560181059691454447664) (lf 6376087579) (lf 6376087579)) (lf 3408241)) (node (node (lf 88521223397517) (lf 8634058110177997701172) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 7010555464011580047382) (lf 102816283967642) (lf 102816283967642)) (node (lf 127558718603428) (lf 1044953874765250648) (lf 127558718603428) (lf 127558718603428)) (lf 963870384875814966))) (node (node (node (lf 756688309946753158) (lf 918817893310365720) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1026919682362613922) (lf 117654590062678) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 120410416455883) (lf 7305793446681575456800) (lf 120410416455883) (lf 120410416455883)) (lf 7986864223)) (node (node (lf 1204243) (lf 1026906483659112476) (lf 1204243) (lf 1204243)) (node (lf 6862972516324592599178) (lf 7453277314084833198088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 7969885243834116915238) (lf 48933972254741) (lf 48933972254741)) (lf 3375405)) (node (node (lf 5972893717) (lf 8043735273822407524396) (lf 5972893717) (lf 5972893717)) (node (lf 12282388627) (lf 8191264172823892541452) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 936856487383826494) (lf 794709) (lf 794709)) (lf 3359103)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (node (lf 516145) (lf 7969903249436533407766) (lf 516145) (lf 516145)) (lf 860263) (lf 1026937272601968724))) (node (node (node (lf 81000834017446539126980612) (lf 8634058094784834912280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 819750800968704134) (lf 7453115184498247565320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 112713566560397) (lf 8560262115688654241824) (lf 112713566560397) (lf 112713566560397)) (lf 3211529)) (node (node (lf 46732801155093) (lf 8043591156435308150824) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119232770189) (lf 936857583271591944) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 8781442906086034505770) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522881)) (node (node (lf 972861642219094152) (lf 7527091336166825705524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309031) (lf 7453250299084138692628) (lf 4228309031) (lf 4228309031)) (node (lf 122610245099679) (lf 972891881472720958) (lf 122610245099679) (lf 122610245099679)) (lf 83571944243224)) (node (node (lf 2214830097) (lf 8412634134196832010298) (lf 2214830097) (lf 2214830097)) (node (lf 15235342531) (lf 6493992588950267789338) (lf 15235342531) (lf 15235342531)) (lf 130857656139978) (lf 6641530511643681980440)))) (node (node (node (node (lf 1597575) (lf 8633832914803465977880) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 981896875798642764) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 972891879056801818) (lf 1630279) (lf 1630279)) (lf 24696963120)) (node (node (lf 1695889) (lf 6715425576528734748700) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 936833394015420424) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 8781442902787499622436) (lf 16040714439) (lf 16040714439)) (lf 3211543)) (node (node (lf 47832447000599) (lf 954855486422417448) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 6051225687487578062860) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 7305766433879904206896) (lf 53332287348761) (lf 53332287348761)) (lf 3506533)) (node (node (lf 6862900449933387776138) (lf 954862083492184116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1405152774043533336) (lf 6272631657866327261206) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1053967672365564066) (lf 1044949476047650886) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 819754097556504628))) (node (node (node (lf 4630683653) (lf 6863008534118911098904) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552483) (lf 8634058127770183745620) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159879) (lf 7305703374689027883040) (lf 7047159879) (lf 7047159879)) (lf 974903)) (node (node (lf 3288473609) (lf 8412634117704157593628) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267570048622602) (lf 7969732104954111623176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 8781442903887011250214) (lf 14698586323) (lf 14698586323)) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 1053934678895804456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318457409680) (lf 7453277316283856453644) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 8560199074089963962416) (lf 122610245066955) (lf 122610245066955)) (lf 3506545)) (node (node (lf 87971467575444) (lf 1026919677932896308) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228309023) (lf 7453340372176197894166) (lf 4228309023) (lf 4228309023)) (node (lf 61029942616135) (lf 1071984268622545000) (lf 61029942616135) (lf 61029942616135)) (lf 100064618659894))) (node (node (node (lf 106507) (lf 8043735262827291246616) (lf 106507) (lf 106507)) (node (lf 56628540153895) (lf 119853613318234) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 7453376406470775062560) (lf 129207314784459) (lf 129207314784459)) (lf 210014640521278)) (node (node (lf 10134659219) (lf 8634103132980131954716) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695749628042) (lf 8560081958509419560968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307415701) (lf 8191264187117543702566) (lf 119311307415701) (lf 119311307415701)) (lf 3424565)) (node (node (lf 88520954929301) (lf 8634031084182186917932) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 7453160227091591118868) (lf 1482805) (lf 1482805)) (node (lf 696349) (lf 8781532989073698357310) (lf 696349) (lf 696349)) (lf 3473791)) (node (node (lf 10805829787) (lf 963870382258569270) (lf 10805829787) (lf 10805829787)) (node (lf 175926021586976) (lf 972891878788366358) (lf 175926021586976) (lf 175926021586976)) (lf 860201) (lf 119855827910746))) (node (node (node (lf 112711552966797) (lf 1026904284770107416) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782949) (lf 7010429355525432049672) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260748) (lf 6494001601647080685604) (lf 114362968260748) (lf 114362968260748)) (lf 3178765)) (node (node (lf 86321931657363) (lf 7822239234749645635624) (lf 86321931657363) (lf 86321931657363)) (node (lf 96768634470540) (lf 7969903241739952013320) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311441748119) (lf 7969849217236121141290) (lf 119311441748119) (lf 119311441748119)) (lf 3244363)) (node (node (lf 32437673631771) (lf 819754094670823476) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 7969849205141493235732) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177917086) (lf 8191327250706466537534) (lf 122610177917086) (lf 122610177917086)) (lf 981870490002604060)) (node (node (lf 87046200935750735069642768) (lf 8412670162993851039802) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 7010528444612839030810) (lf 1613893) (lf 1613893)) (lf 1071985919098699946) (lf 7895909108658213191704)))) (node (node (node (node (lf 1335443) (lf 774702705234247704) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1053954470105055308) (lf 12013854883) (lf 12013854883)) (node (lf 47834057990211) (lf 8781650062872800903194) (lf 47834057990211) (lf 47834057990211)) (lf 974899)) (node (node (lf 1302663) (lf 8412526031313100505116) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 7231844327605877866504) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912791199888) (lf 8191210142822503530532) (lf 114912791199888) (lf 114912791199888)) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 8043744278822639026216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040583343) (lf 7010483400919983849484) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 8781505959779352690736) (lf 6510288921) (lf 6510288921)) (lf 3457383)) (node (node (lf 1286173) (lf 8043744285419708792884) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 8560027923010472411158) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 8781623065464292442182) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 981883684142137396))) (node (node (node (lf 1122439) (lf 8043600154838469885976) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 1026937270118940756) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973254153) (lf 7231979448788838760480) (lf 5973254153) (lf 5973254153)) (lf 2023639)) (node (node (lf 11879456909) (lf 954848889352650780) (lf 11879456909) (lf 11879456909)) (node (lf 102816082665643) (lf 7010510420318724866056) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134467) (lf 7969849215037097885734) (lf 14430134467) (lf 14430134467)) (lf 3227943)) (node (node (lf 1677910037) (lf 8633886968994110799916) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 7453340366678639755276) (lf 3959857203) (lf 3959857203)) (node (lf 122060489244874) (lf 1071971072335527984) (lf 122060489244874) (lf 122060489244874)) (lf 3424627)) (node (node (lf 1302559) (lf 7896044233139708969014) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 8781505945485701529622) (lf 105015911309487) (lf 105015911309487)) (lf 61029808136231) (lf 981896878013235276))) (node (node (node (lf 1155211) (lf 8634031073187070640152) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 1053962166686498906) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 7969903254934091546656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195139)) (node (node (lf 10403111059) (lf 7822194198753371848744) (lf 10403111059) (lf 10403111059)) (node (lf 24741897609229) (lf 7453340364479616499720) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112082825364) (lf 1044949473900167206) (lf 117112082825364) (lf 117112082825364)) (lf 3391803)) (node (node (lf 119307817394327) (lf 981879283209945132) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387137825643986964) (lf 7010456383720266088468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034767) (lf 8191246185913173721150) (lf 53332690034767) (lf 53332690034767)) (lf 756688309610414104)) (node (node (lf 10671579287) (lf 8412697182392592056374) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 8560262110191096102934) (lf 6644359235) (lf 6644359235)) (lf 1630363545429098570) (lf 1053962168901124186))) (node (node (node (lf 918828892453707914) (lf 6641584557038233780252) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2751782921) (lf 5903633718300100444168) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 8560036937906308562980) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 117108525670547) (lf 8633895973994342301736) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 999913475613114376) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068487) (lf 7453367404769078444074) (lf 135804653068487) (lf 135804653068487)) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 8043618184630142189620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 7969903248337021779988) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690018337) (lf 8781695118660283990078) (lf 53332690018337) (lf 53332690018337)) (lf 774711504212951080)) (node (node (lf 725166411895472272) (lf 1026922976333529146) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5704884293) (lf 7453340374375221149722) (lf 5704884293) (lf 5704884293)) (lf 909415) (lf 702645111598841880)))) (node (node (node (node (lf 872488965) (lf 7527082313574408159256) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8043744303011894837332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 8781388857392947822624) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023635)) (node (node (lf 1695903) (lf 7527091322972686172188) (lf 1695903) (lf 1695903)) (node (lf 1044931881915957412) (lf 7969714090555602108424) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027423888) (lf 8191264186018032074788) (lf 14027423888) (lf 14027423888)) (lf 3277083)) (node (node (lf 118208171548823) (lf 981877084186689576) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288702993) (lf 7453223273088327909388) (lf 3288702993) (lf 3288702993)) (node (lf 14564368537) (lf 7969876242132420296752) (lf 14564368537) (lf 14564368537)) (lf 3457387)) (node (node (lf 15944730714125) (lf 8634040095779488186420) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 7969741119849947774998) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425509) (lf 972891882278027338) (lf 128108474425509) (lf 128108474425509)) (lf 98965107032116))) (node (node (node (lf 1122313) (lf 8633895965198249279512) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 8412697199984778100822) (lf 125906229469349) (lf 125906229469349)) (node (lf 58829979623499) (lf 7969849211738563002400) (lf 58829979623499) (lf 58829979623499)) (lf 2023641)) (node (node (lf 14026940553) (lf 963856088607408156) (lf 14026940553) (lf 14026940553)) (node (lf 129205167038635) (lf 7969741112153366380552) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 7453367402570055188518) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195179)) (node (node (lf 5972893719) (lf 8043699245025388494892) (lf 5972893719) (lf 5972893719)) (node (lf 12148170915) (lf 7453367388276404027404) (lf 12148170915) (lf 12148170915)) (node (lf 794715) (lf 8781650074967428808752) (lf 794715) (lf 794715)) (lf 3449251)) (node (node (lf 6375612447) (lf 7822338321638029361206) (lf 6375612447) (lf 6375612447)) (node (lf 105015844192414) (lf 936857584211116054) (lf 105015844192414) (lf 105015844192414)) (lf 1908841) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 963853889986805784) (lf 1155085) (lf 1155085)) (node (lf 100617059360931) (lf 1053967664244637796) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 972891879459455008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293443)) (node (node (lf 14161240211) (lf 6862999535715749363752) (lf 14161240211) (lf 14161240211)) (node (lf 1351104630041640972) (lf 8560145008904202862600) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775720983) (lf 7010555475006696325162) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 119307280490633) (lf 94564845879340) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517749035156) (lf 7453205263087864905748) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376087639) (lf 7969903271426765963326) (lf 6376087639) (lf 6376087639)) (lf 954846692946640920)) (node (node (lf 14966579351) (lf 100062404018230) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7010483408616565243930) (lf 14161584323) (lf 14161584323)) (lf 131407411962059) (lf 128651921014880))) (node (node (node (lf 647185) (lf 756690505747988508) (lf 647185) (lf 647185)) (node (lf 2751766537) (lf 7305586267904576503816) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 8560054952304818077732) (lf 14027448523) (lf 14027448523)) (lf 3260687)) (node (node (lf 117110136316053) (lf 8412553059507934543912) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 8781695088973470040072) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 7969903260431649685546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277151)) (node (node (lf 87421711769747) (lf 7822338320538517733428) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220062870) (lf 8559982887014198624278) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7181475939) (lf 7969903274725300846660) (lf 7181475939) (lf 7181475939)) (lf 981877087072370728)) (node (node (lf 88521156264080) (lf 954875277631717452) (lf 88521156264080) (lf 88521156264080)) (node (lf 125907840311491) (lf 7453367395972985421850) (lf 125907840311491) (lf 125907840311491)) (lf 16040935630) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756688306724732952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 963882476886474828) (lf 3422871587) (lf 3422871587)) (node (lf 125358554259650) (lf 8191264180520473935898) (lf 125358554259650) (lf 125358554259650)) (lf 7449944113)) (node (node (lf 1187975) (lf 774704904257503260) (lf 1187975) (lf 1187975)) (node (lf 97318121824421) (lf 8559964864919107715080) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 7969786163542802956324) (lf 14966972619) (lf 14966972619)) (lf 3277077)) (node (node (lf 954862087519248530) (lf 8412634124301227360296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819243183) (lf 6272568601973985820684) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 1044949474168602666) (lf 1777753) (lf 1777753)) (lf 3375461)) (node (node (lf 120409073885339) (lf 918833286875807796) (lf 120409073885339) (lf 120409073885339)) (node (lf 434217) (lf 7969714098252183502870) (lf 434217) (lf 434217)) (node (lf 15369789603) (lf 8781695121958818873412) (lf 15369789603) (lf 15369789603)) (lf 1053934681110429736))) (node (node (node (lf 2483134469) (lf 8412526029114077249560) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 981901273442500692) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270597) (lf 7453250305681208459296) (lf 5973270597) (lf 5973270597)) (lf 135255098540210)) (node (node (lf 2214731789) (lf 7822338307344378200092) (lf 2214731789) (lf 2214731789)) (node (lf 32438747504683) (lf 7231862342004387381256) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 7453277330577507614758) (lf 6107619411) (lf 6107619411)) (lf 3244321)) (node (node (lf 7895918115861830975622) (lf 1053934678895755304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 797232803100295312) (lf 7969759128750899150860) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107521051) (lf 936859784979234864) (lf 6107521051) (lf 6107521051)) (lf 3441009)) (node (node (lf 86322065875085) (lf 1026919677798645812) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7453277321781414592534) (lf 1564735) (lf 1564735)) (node (lf 1044961022799544484) (lf 1071975472529522776) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 100064618610742))) (node (node (node (lf 83572548509830) (lf 8412634115505134338072) (lf 83572548509830) (lf 83572548509830)) (node (lf 1026919682631049378) (lf 1053959967663194198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129206509478091) (lf 7453367399271520305184) (lf 129206509478091) (lf 129206509478091)) (lf 7449862207)) (node (node (lf 1543675923) (lf 85768752857116) (lf 1543675923) (lf 1543675923)) (node (lf 8633859947400709554314) (lf 936845488643506184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544182333624451366932) (lf 8191246172719034187814) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391789)) (node (node (lf 2214797321) (lf 954857685445673004) (lf 2214797321) (lf 2214797321)) (node (lf 12550824099) (lf 8560199054298754662412) (lf 12550824099) (lf 12550824099)) (node (lf 794701) (lf 7969876249829001691198) (lf 794701) (lf 794701)) (lf 3383707)) (node (node (lf 6375596055) (lf 954863183406465078) (lf 6375596055) (lf 6375596055)) (node (lf 516129) (lf 8191264178321450680342) (lf 516129) (lf 516129)) (lf 860261) (lf 116557293076564))) (node (node (node (lf 95118293082253) (lf 1026904284635856920) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800901554310) (lf 5534689829625983565832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 8781623044573571514400) (lf 114912724033677) (lf 114912724033677)) (lf 3227913)) (node (node (lf 83417800140907063963435012) (lf 810740298346299432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390243469) (lf 7969885227341442498568) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511405016791359471638) (lf 7231979454286396899370) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 972865490711134344) (lf 7822239241346715402292) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309015) (lf 7453277320681902964756) (lf 4228309015) (lf 4228309015)) (node (lf 122610177982670) (lf 999913479236993086) (lf 122610177982670) (lf 122610177982670)) (lf 756690508633669660)) (node (node (lf 6509830173) (lf 7896161328929044070458) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 7453223280784909303834) (lf 14161633475) (lf 14161633475)) (lf 130857656139946) (lf 6715317487938654404632)))) (node (node (node (node (lf 1204363) (lf 6641602569237720039448) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 8634058123372137234508) (lf 12013838499) (lf 12013838499)) (node (lf 6912794691) (lf 1044949473094860826) (lf 6912794691) (lf 6912794691)) (lf 202317522337840)) (node (node (lf 1302667) (lf 7822230220953321111580) (lf 1302667) (lf 1302667)) (node (lf 128104984289447) (lf 6125039683181291503624) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 7231979450987862016036) (lf 16040845519) (lf 16040845519)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 8412670153098246389800) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 7010456379322219577356) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 7453340386469849055280) (lf 5973401625) (lf 5973401625)) (lf 3539301)) (node (node (lf 8043492070650799079562) (lf 8412670159695316156468) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 6493992586751244533782) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1071971073811923014) (lf 1876069) (lf 1876069)) (lf 918833289358835764))) (node (node (node (lf 73735) (lf 7527091320773662916632) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 1026937269984690260) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270537) (lf 7453277327278972731424) (lf 5973270537) (lf 5973270537)) (lf 7986798679)) (node (node (lf 3288604689) (lf 8633995046589074866204) (lf 3288604689) (lf 3288604689)) (node (lf 90068884532266470469812234) (lf 8191093033839028895752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295916739) (lf 7231979452087373643814) (lf 14295916739) (lf 14295916739)) (lf 3309861)) (node (node (lf 1253401) (lf 7822230229749414133804) (lf 1253401) (lf 1253401)) (node (lf 97318457376912) (lf 936845488911941644) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610245066907) (lf 8781560002974881234992) (lf 122610245066907) (lf 122610245066907)) (lf 3539313)) (node (node (lf 87971467575436) (lf 1053941275965571124) (lf 87971467575436) (lf 87971467575436)) (node (lf 516151) (lf 7969849206241004863510) (lf 516151) (lf 516151)) (node (lf 61029942616103) (lf 8781650096957661364312) (lf 61029942616103) (lf 61029942616103)) (lf 981886982677020730))) (node (node (node (lf 221195) (lf 954846690329395224) (lf 221195) (lf 221195)) (node (lf 88858040197222780681601030) (lf 1053962166686449754) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 936857584882204704) (lf 120410416439491) (lf 120410416439491)) (lf 210014103650366)) (node (node (lf 10403094675) (lf 1053928081826037788) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 8781442887394336833544) (lf 1417261) (lf 1417261)) (node (lf 118761551708356) (lf 8560199068592405823526) (lf 118761551708356) (lf 118761551708356)) (lf 3522869)) (node (node (lf 84122774184073) (lf 8043744281021662281772) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187621) (lf 936831195797438484) (lf 3557187621) (lf 3557187621)) (node (lf 630813) (lf 7453376422963449479230) (lf 630813) (lf 630813)) (lf 3506559)) (node (node (lf 10805829783) (lf 8412679167994082541622) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 999913476552638486) (lf 1597507) (lf 1597507)) (lf 15638241449) (lf 119856096346202))) (node (node (node (lf 774704907479523466) (lf 8634103130781108699160) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 22542605918217) (lf 7453151213295266594824) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 7453232293481722200100) (lf 112713499443340) (lf 112713499443340)) (lf 3195149)) (node (node (lf 99516071190675) (lf 7896026211044618059816) (lf 99516071190675) (lf 99516071190675)) (node (lf 95119165653132) (lf 8191264170624869285896) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110881943) (lf 8191210146121038413866) (lf 122610110881943) (lf 122610110881943)) (lf 3293515)) (node (node (lf 50031738724379) (lf 8412535051706494795828) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 7453367392674450538516) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609909481630) (lf 8560262132181328658494) (lf 122609909481630) (lf 122609909481630)) (lf 85771235885084)) (node (node (lf 88521357631641) (lf 954865382429720634) (lf 88521357631641) (lf 88521357631641)) (node (lf 5704818755) (lf 7453250302382673575962) (lf 5704818755) (lf 5704818755)) (lf 1957999) (lf 8043483061248158040088)))) (node (node (node (node (lf 1597587) (lf 8412490000317058220056) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 1026932872072429644) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 6493992592248802672672) (lf 56630151012419) (lf 56630151012419)) (lf 811059)) (node (node (lf 1433735) (lf 810733701679185948) (lf 1433735) (lf 1433735)) (node (lf 128104447385737) (lf 7305631303900850290696) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912791199888) (lf 7453367401470543560740) (lf 114912791199888) (lf 114912791199888)) (lf 3162395)) (node (node (lf 84023517546408279781031942) (lf 963862685677174824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 7453205258689818394636) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 7305793455477668479024) (lf 14564384981) (lf 14564384981)) (lf 3359083)) (node (node (lf 18143888236565) (lf 963869282746941492) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 7010510428015306260502) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 8560289158177139441734) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 98965106982964))) (node (node (node (lf 1237127) (lf 819738701508034584) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 8634103163766457532500) (lf 125906229436579) (lf 125906229436579)) (node (lf 7046995977) (lf 7305766425083811184672) (lf 7046995977) (lf 7046995977)) (lf 2023607)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 129204361732267) (lf 7305658325498614562824) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 8191210143922015158310) (lf 14430134419) (lf 14430134419)) (lf 3260711)) (node (node (lf 18143619768329) (lf 6863008545114027376684) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 936853185493450764) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 8191327243009885143088) (lf 122060489244826) (lf 122060489244826)) (lf 3473779)) (node (node (lf 2214846491) (lf 837769592691966006) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 7453367393773962166294) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798918) (lf 981896878281670732))) (node (node (node (lf 1269899) (lf 8043744270026546003992) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 125351171489888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 8191264183819008819232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3219847)) (node (node (lf 12013723795) (lf 8043555127638289121320) (lf 12013723795) (lf 12013723795)) (node (lf 26941055082509) (lf 936853185225015304) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551593620) (lf 8781623047872106397734) (lf 118761551593620) (lf 118761551593620)) (lf 3473723)) (node (node (lf 119307280507017) (lf 8412697176895033917484) (lf 119307280507017) (lf 119307280507017)) (node (lf 99517816152213) (lf 7453178241490100633620) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338139) (lf 8560181067388035842110) (lf 6510338139) (lf 6510338139)) (lf 810731505138958360)) (node (node (lf 12819095707) (lf 981884781170737206) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 8781623039076013375510) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1630363545429098538) (lf 125353386082400))) (node (node (node (lf 139275) (lf 6715371533333206204444) (lf 139275) (lf 139275)) (node (lf 7046766631) (lf 6124994647185017716744) (lf 7046766631) (lf 7046766631)) (node (lf 6375989319) (lf 7453250307880231714852) (lf 6375989319) (lf 6375989319)) (lf 3162383)) (node (node (lf 117110136283283) (lf 7822257249148155150376) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 1044949471886901256) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 8560172049193664806954) (lf 122609976533143) (lf 122609976533143)) (lf 3424599)) (node (node (lf 85232590831888008332066826) (lf 837768493180338228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220161190) (lf 8781559987581718446100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315872) (lf 936857587298123844) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 810740301231980584)) (node (node (lf 88521290514584) (lf 102261427273786) (lf 88521290514584) (lf 88521290514584)) (node (lf 6778626117) (lf 7969849208440028119066) (lf 6778626117) (lf 6778626117)) (lf 7449927759) (lf 8633778871607937433624)))) (node (node (node (node (lf 1409359877) (lf 7822230218754297856024) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 963886874932985940) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 7453232291282698944544) (lf 113263053914246) (lf 113263053914246)) (lf 2023603)) (node (node (lf 1695919) (lf 7822239228152575868956) (lf 1695919) (lf 1695919)) (node (lf 1044928033423917192) (lf 8191075019440519381000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 972891879727890468) (lf 1728595) (lf 1728595)) (lf 3293467)) (node (node (lf 118209782161559) (lf 8412697174696010661928) (lf 118209782161559) (lf 118209782161559)) (node (lf 401453) (lf 7969732107153134878732) (lf 401453) (lf 401453)) (node (lf 119311374647448) (lf 7453376415266868084784) (lf 119311374647448) (lf 119311374647448)) (lf 3539307)) (node (node (lf 1946378253) (lf 981883681256456244) (lf 1946378253) (lf 1946378253)) (node (lf 104466155454634) (lf 8560036930209727168534) (lf 104466155454634) (lf 104466155454634)) (node (lf 125909316706469) (lf 1071971074080358474) (lf 125909316706469) (lf 125909316706469)) (lf 1053941278180196404))) (node (node (node (lf 1677860873) (lf 7822257240352062128152) (lf 1677860873) (lf 1677860873)) (node (lf 125906229502117) (lf 981902373356781654) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 8191210140623480274976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577798361)) (node (node (lf 11879587985) (lf 8412679153700431380508) (lf 11879587985) (lf 11879587985)) (node (lf 102816082649251) (lf 8191102041038283653128) (lf 102816082649251) (lf 102816082649251)) (node (lf 1744981) (lf 936856485773213734) (lf 1744981) (lf 1744981)) (lf 3244331)) (node (node (lf 2214797333) (lf 918828888426643500) (lf 2214797333) (lf 2214797333)) (node (lf 12148170899) (lf 7453376395475658784780) (lf 12148170899) (lf 12148170899)) (node (lf 745557) (lf 8781695110963702595632) (lf 745557) (lf 745557)) (lf 3187075)) (node (node (lf 2080595991) (lf 918834385984782390) (lf 2080595991) (lf 2080595991)) (node (lf 105015844126878) (lf 8560181045397803286550) (lf 105015844126878) (lf 105015844126878)) (lf 7047274597) (lf 981901276059746388))) (node (node (node (lf 42334217805837) (lf 981868288093667352) (lf 42334217805837) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 5460866824533992112136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 999913477223727136) (lf 1679437) (lf 1679437)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 7527082322370501181480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351106279510409228) (lf 7453367386077380771848) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48934106488855) (lf 7453277332776530870314) (lf 48934106488855) (lf 48934106488855)) (lf 3375425)) (node (node (lf 119307817394313) (lf 1053936877919010860) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148048020) (lf 7453223277486374420500) (lf 12148048020) (lf 12148048020)) (node (lf 6376087631) (lf 8191264200311683235902) (lf 6376087631) (lf 6376087631)) (lf 981868290979348504)) (node (node (lf 14966841503) (lf 1053942375477149750) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 7453205266386399789082) (lf 15235326147) (lf 15235326147)) (lf 131407411962027) (lf 128652189450336))) (node (node (node (lf 647199) (lf 8412471988117571960860) (lf 647199) (lf 647199)) (node (lf 7046766629) (lf 7453160220494521352200) (lf 7046766629) (lf 7046766629)) (node (lf 14027448519) (lf 7010555471708161441828) (lf 14027448519) (lf 14027448519)) (lf 3293455)) (node (node (lf 117110136348821) (lf 8633913988392851816488) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 6051198665889813790732) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571222) (lf 8191264189316566958122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163)) (node (node (lf 102815008792731) (lf 7896125296833490157620) (lf 102815008792731) (lf 102815008792731)) (node (lf 450613) (lf 7010483406417541988374) (lf 450613) (lf 450613)) (node (lf 7181492323) (lf 8560199085085080240196) (lf 7181492323) (lf 7181492323)) (lf 92368037216296)) (node (node (lf 1335331) (lf 8412670172889455689804) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7969876230037792391194) (lf 125908377182403) (lf 125908377182403)) (lf 16040935598) (lf 7527028270378879615000))))))
set_option maxRecDepth 524288 in
private def p29305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14402a82ad059e01ba099c0cb038202b41c8805105ee04cc0bd8175032a157c666868b026e307c059869c8d170704056802f0722014417b8ec30d161a4439f87210cc63a24360831905593a2601780511ce61bfc3618eeb05611a760978dd28abf15742af8e88826700bc028869b0d3a1cec390868f0d823b0c156813702660b3c60f8e9f16c53b4e7848f0b05fe00cc7888a8b17e62fbc5bd80ad04e6014410281c51da6392472b8bdf0d6a04cc39d8b570d7e3a7c16782aa9e230bfc019804f1e4a0e4410282b10d7e1cec35a8f111c913c967928cde884b00ec2124f2585fe07045d18ac31db309cc76c4f2382f63c8675d82b09e3f15b42b78f1b896614ea75dcebb0d393c267848f191e163c6c78ec3c5194d3c6e0e082ff1e1e0f145628ba7165a04ec0528e569db302b476c4f0f84e23c3a78cccb31a1e2b545d682f5015a09cc09d8f17837e3c561b48e569e270f1466f4f11878a3c3e13a8ac49e1b0f141e38c2e9e170d941b38b9a9e132fa45fa8a8b17e62dec17f827306da02b409d81c51cad3c1e2ad894e9e0b1cfc34b4131818e04c40874f03802e101a024c03500913c060e780a09dff046406f4efd8416090a32bc6570561370602c8dc09df702e47304ef98b8a1d1233ec67d01053b3e0198ece9def030c23f80a09deb030c779c4810141226e1d7889a9de300dc7284eef829e0112343c7210d0d3bb60ca81f29dd7000c0204e6b9cd6020a774c2f91c911bae3a086ea9dcf016418180a088b3016c22c4e6d810639b4088445d80b61172772c039060a0282771c3651c913b86158800502e93b7e046832e80cb00740324edd9d161afa76dc02f026e044233bc6770105392e72582509db304ec72b47338e861ccc30c4ed7875623aa76ac02f04de00840204ed3826e02ac13982f51caf00bc73986ff0d72093c00280031cad39ce017866b0d2639ca735ce6b04a93b4616783269d9f032c0df805107220db40ba8ec31d9b39bc34d4ecb8dfe1b0a764c03703ba13bc0934ec78cf2020a762ce8b0ce13b0e065810e9d830c1c1df4ebf8e921b563a186d49d7b39bc3534ebb8e421b0275cc0350176012275bc2ab1d6b0184759c6c30dfe19d2758c0b51d5f0b9c1934ead80aa02d4173806e9d57022404a80449d5339bc35f4ea78cfe020a378c7430de13a96315855b0c993a8e0588e75806a39d2750c33707660e5a74fc0b31cd13a760a9804a9d37120c0504e99891e15b274bc0b11cf53a56044808f00dd3a4e15586578106195c35e4e918e7e1aea747c73b0d693a363538e8b8e76199a742c03304e63a12744c031010639b408b46d38e8e1b4a743c0c103f53a1600f80408cdf1d0433741738cee1aec041817305613a0e6df87069d03014401982051cf20aac3598e7f8e821af2735ce6b0d6939f60198e789cf70154037467b8cf6020a73cc20504a139de0d481f29ceb04bc0234e73808200040874e7180b611f40504e6f8e761a3a736c68f1cd71cec33d4e6980aa06a40374e678e7e1a2a329c0310ca53996390869c9cab0d841dd46b19caa1ac2731c1bf021d398601a80469cbf1cfc3584e5d806a011232dc7410d31195e3a086788ca7032c04186770cf219ec32986570cb61a8c34c868f03da05dc2a981109cb703340924e598d221c8435b4e57821e01043458e558e7e198a729c7410d0539460a980468cbf197c35c4e4f86220dea726c7490e331d0c38c4e4b8d72020c32f867e8327015c0c94e49840a093a0c9c0d50325391e04583c29c8b00e4188820b04bd012e01a804a9c8700e4188820b04c11ca63a6860b0cc319843944e41803209021dec05703250eee1de809b077538fe10a82170c4d38f608f837a9c7701a42384e3981f238de19c835a9c6b077c1df809f0add38ce6f8801a9c5b12ac28b8e2c9c6318b43264e2f81f238aa716c0ff09a138ae19d835a9c5312ac28c8e2781f61342712c33b01fa0d6a711c5f50826363a710c50b0826365239ac7350c311bee3a386fa9c3f0e841d18347058d1b3639e86cc9c3b005400b858c9c370c2c1634e19880211a270bc44d08d11d16324849d8c121d143a387228927124c046849c9c2b005c2014e13841e08341d24e1187420e9402c820d061a0b1a707c03501760a4c0224e0d806a0a5c0254e0b86ae03440804e0980b612141f0845c9c0f0534702c0cd0201380e5798af7085a2b92700c089011a15b26ffc48b03ba13dc2b44dfd8076107a6fdc035017205640234df98e421a426fbc03b090a107a6fac33b06b137ce0498099003537c610782110c4d107601d8485083937be31a85669bc700d40608de29bdb123c0504deb8c36188427f4de98902379e0e9856883eb02e40e7815303e9379605c80351bc7057c02341fd819a040a0fbc1fd011207da6f0c4810935377e04d81f89bbb00d405d82930091376e01a82970091376605f832c9baf03bc119801a8a070c2430244fd8a06187427e4dd58902126c044856c9ba7074c0f94dc780b60f6c6e34dd188fe15ae01d83d9083d159e2b5809d0acd373e01a80bd009137360e984810ad9372e01a847f083d372601a80bd008d371e230847d08a9371623f841c9b8708dc00d4dc1861e0b22384c7430e1136fe3a387449b7b03740c74dbb895e12c400d4db9863e18426dbc33707520e526dac2130616099a6d9c31f05b1) (ReplayFast.packedGroup 6 0x5e6027817884a700cc12942578066095a128c03304a109560198254822300c408841138062044a08ac0310229043e018810e8883014c2204063809a018a158c05105610ab602882ac8e1700dc77747058e7a1cd2381c73d0e251bde39e86f68dcf1cf438546c78e861b1a32cc73b0cb11ab639d86ac8d0b1cec34246778e7e19da328c73f0ca11b9637386e48db71b9c36d46cf8dce1b3a365c6e70d95072e38281ca8e031c1438146f98e0a1be237ac7050de90f5e39583d68dff1cac38e46fd8e561c5232ec7470cb91ba63a387168dbb1d1c38846d18dba1c02357c6ff0d5d1b0e39086fc8d771c8436846a98e421aa232ac7410ca91aae3a086aa8c331ce430c46a18e6e186232ec7310c310f5e37483d683971a840e540078cba001a32cc659000d195632a80068ca3194400346b580663ba234fc0cb0062398a34cc1b71e411a5e0588e5c8d07016470d467980763712333c0c11bc1115602d845480eb015403a407380aa01ca12fc03904bd115e02d845688b7016c22d42678072099a131c03904c5098601c826084cb00e413242cd80b20b32162c05905890b1e02c82c68593016416442cb80b20b2a092c037024904ae01b812a825b00dc096407180aa01c2094c0370251049e01b812689f3015c6de418f80ae063a0c6c0570319064602b8190884300ec21044238076108a20ec3e10839107e05e8dda875b00e46da41738352056475a41438d16045e1c783ba81c702c4730407f862a3a6a037c11701c632cc687868f19d608145fa804f1a1e0bd472d8b6b00de2cd405482d3004a067475b406f97ea396c5b580c919d608140278d0f05ea0154059813315aa02b400f807f025e05547428d5d0cc6199439f87410d761a0c15582cf00de0654041c4c301d101fe72d8b6b17ea04cc56a801f1a1e02b406481cf19d6081402782f5006600dc092812b002a036406b8eb5032a14ec041807f0386357c27784f91aba189c0a18e850cc6199439f87410d7605cc34182ab10ca039c16782d10b060d341238c908107007c13980ad0192081402782f500660eb40a18d5d09e213bc6a780831abd0eb600f80ad0192013c74286630cca1cfc3a086970d0605dc17bc53f01d104ce0598ef081c7045c34f86991e46038c78481331cd2013c17b8391040a0ac41d682731ba50eb617b8a991e222992099c04f05ee328c55c8c1f16460e440568199003a0b4c09940e381c63c4a041c4770106392c33c87410caa103c00340e39cb6073c17b803700a23c945ab8be915162c4400f8033040a02b413982d305561afc361873b0dfe199c35a8675107a3924030812f01c60eb40928017083d3c960288e5b05ee07041c88f27040a0ac435f873b1e493ca6537819d14c93c9e0288b2316c60b4c064819d055a3aec0ba4e5b839e00dc0a68e5a8d331a7c34c8f2397e6329c776ccdf009e0e4417f82051dd93c8602780c9032e05d234cc6991e251af62c4801a8d331a7c35e86991e12081402882f707223bb615886bf0e763c8a35ec05105ee1a7c08b8f21040a1af4097814d1e4a1cec35f82b107222a2c5ab883d0d623bb2792c2f71e471ad4776c03306ca3c3c724483d815a3a1235ec205039e014417b8037024a04ac00a8017018a035c0668eed15162d5c0568273003e1af420f82ab06b60b3c168836502822f9c41e82471cf3160c2f546bd8392301c27b84ef180210bc602441f840a00cc02886bf0d7a1cec3a086590d6a19e40038e790106103c239841f18013bb60598eed0d493c86059805105ee1a7c08b8ab917d200bc05681c107223c84097814d16c60a0400f80c90082198c39f86970d7605d40ca868a9e4302cc0e781fa9d6b02cc0f9469f822e1a7c5f98eb5194d3c6601b81cf02a6049275accdf05fe08147868037039e054c0fa8125032a0314352469f822e1a7c75a80471cd13ad60238eb49e2302a416981991d853b8e06280cd0d4a3b867708199032e2c0a770cb17033a2d72761c05107220ac436186ff0cea1a9400080609d6b3c24102805100660bdc1c882b10d7e1cec35a83651d85374e35f873b0d6a00cc17b8ee28d730aac36186ff0cea3bb403046a580a207041c88f2102e91a7e02386998792307a348c0510d521a9439087410d821a6477041339d6a0ab2023c03702a602e402341178266045c6598d0f17ea33ac5d6867f0d1f0f2c61c467f840a032c0df804f05ea00cc33f8b3505a60aac35f873b0d6a0da4761467f840a0bd4019836904e2392435b87210d6a1a4439d810f0d7e04d41558b6b059e3a7a08bc3c517e6329c66f8ba7009e07041c880cb00660bfc102836d05621a7435f86c30e761bfc347869f1d12045c0ba812f03c615740ca8c2f1a5602e46e94415815200cc01a820104d6009c12786b90dfe19fc32e86930106001c08b83cf082a136467c8dc519f53b4e6fd8b629cd30f24613404585ee3b4c5bd836d1e2208140288033016200d4097804504d2392435a873b0d7e0aac1678139026a39a45ef4f1186da071417b8eeb1e130f245ef4eeb840a014401980b104e2392435c86b50dfe1cec34986bf021e0aac06382cf1cd339a45ab4ed3840a014417b839105621afc39d86b500660bdc7858ec384e23922744c1c100660db4761413382663c645fa469d809e3c8a099cf091da6329c6518ab917d22e6c78581328d17)) (q (ReplayFast.packedGroup 6 0x1c05180a9005a2c5c5328ef11ddd3b0e7598bc90b5e36d45e54bb79d662f0a014c0a31cc1001e0a1820505e601140168007162e2a6416982ab0d7e3b2c7478675049e0d840148ec31d662e0c56fc1db083303340924029962e3b845db8b5c800f081401982f300a23bb453282d3087e0aac35f8ecb1cde3a3c33a824f06c23bdc72d8a7f037e032c0888ea709b210642398ae3084a0f3c1ec800700522b7a77bca651e522edc5374eed9bf602e473081531dde0b4c7764eef9d662c2a776c20505e60aac76586751d662d345858025033a0182774c315091a02825dbc02500c100b60a18045005a2edc54c80b11cc23b0e0a780ea976f074405981a903e605640a68eb314fd00b60a18045005a2a6418e820505e60b3c21f82ab0d7e3a3c1278bb706c236d42fa8c5a8bef11cc2fb80a1062a316a5dbc1db01d73acc5c1402d8286011401680ea8e8f397c748855f849e1d1c15844c3862a0efa075ca6f01923acc53f831f040a0bcc15586bf0d0a3a3c6de824f02aa0dfc576855f032a130c0754747871e3952099c1d103f500b6059814302660b3c74b8073032a3b0c064874702a6057c7598bc517860814019805108ce2edc01684c501d21a0432883cf07a22eee6e58bba9dbb070c76dc4771d4d3b0e3a381531d6f2d34759c3691d371ad472c869e9d0b0c541dc4133808a050c10282f305561afc3428e8f049e3a141b4837f1d3603240758e9b098604cc6f28bc49d3702cc7788b4c9d0b07440ca82729d0302c40244e7386c20e3c1dc4e6b87b21012734c46700e5398e10180211c170aac76e80408287050c7054e4b804e080c724c0611d660aaa705c3cb183d0e06167831d835a3a5a0cfc2cf032a3a5a0a1c04502862c8c16980a9033e0c7413480b90e7a2d8c0ce80c9004a018433886851cde3a7472e8b9b025e1a7c1c080e6833f2c8c05482d3033e2d8c0ce802500c219c47458e0b1572386e0a080409c172c8c5b180250152067403086711cde1a140648efb025e054c073874397360dfc34f419f964602a41698dfb157200743a1812f00821994337819f00c11d0e0e881fb0182332239fc3610781050e0a1827918de0a041418ab9199e107c664431d85022ae20a1c14306c202cc02281d105e61d0c5b180c90e7e31bc6de812f1c1602b46648ab91bc6054c6658b9b0d3e1a347298e7f063a0aac0018273032a03a425f84c5197a373c233840b047601ca705c12f01920d84059805505e601446e98ab9003e010433186651cce394c34f8b9b006e0dcc1b7811f02320554665812f00aa157c0ca80e9074a12fc2628cbd1c06006c6f884bd1c6a14e2701c3df07ba189a6fbc1d103f1374e097836103a200d40a98b9b006206fc34f8df90cfa11cc050831519a211ec78f8ccc9b7b0744687c0b303f51d1e0598e608e870bcc74f817306fa0b3c55c812f029a02b45cd81bf1ce61a7c7658df9055619a4001804082871d0c55c82810e862ae405680b3008a07443a38b6303520df40388143025e01040118cc19b7a32f23a3c0ad0166032400f81410082198c3328e911ca633040a1819501d21d1c5cd81551996131465e8d0f059e37160398dbd88ce33226dac3150781343e17981170559050e3318e9101660bcc0a14cc183a23ad40ca87471736049406b83a507751d1e00f8141015a01043328e530192039c3318e67037e0dfc0874743808a07440b98b630192157c0ca8133173606fc09a8cc91bc6332c3a1811109b2137426f8ccd198237a433c84b90a751d0e346865b022e05d239fc2f305a200ac037455f83a209ce05981f880df080c1a982ab04521ab435f404580de157c02282731a1e2fcc66f8b2d05f60e440e0820505621b047658e650cea1cfc6178199014e05e435280010e831504031473f9a1e081439d8b6705f60e441b082b10d7e3a3c12782691e1e1cf605c81591cb91cee0ce868e84e709cc7898cea8e73030424a4731839e06540ce8b65029a03343984737832a07d2139c55f05ea01140378361040a09cc58882d30e6e0aaa139c20505ea09cc39bc6bf1d1e09c412747359d1e1ad2139c2b105560e441698b34808b157c02282731a1e3bb45f9467f826e1a7a139c2730cfd0f2641e8b6506fb06a475a42738abe0bd4022806f06c208141be83c915aa09cc35a86b31cfe0c7c15543c98e6a09cc1e48a988e6b081417a83610d6a1acc73f82b107223c22398ce0b0e57049c31c837686fb081417a83610e562b5413986b50d66197c73f866b05560b3c74f837d16d51cae1b08f0f040a0bd435a86b30cbe39fc33582b105560e441678a8b1d3e2d5c1bec14110790116022837d1e1a343a1bec0450abe01bc1b0837d184e0f24675437d86fa3c245fa437d84e20df2347c0c90d490df610282f50d6a1acc73f82b107221a3a022c55f00de0d840228d0f17e6337c17d8391040a0ac435f8e8f049e09a474e837586ea187c1be4045808a19fe1e28cea808b02c4778855f008a2eb433f8bf48abf3c7465941c98392157a329c1c30ca51c8617d8ec28e3b00cc7254717806639aa38ac3e11bed1a9617d86a48e2716f47014131837204c2388c03b1ded01960dc8eda809b0134032443f85f23a02020c02f008105d60278174849f00cc12742af80a20aba155c051055505de027817682f7013c0bd4061809a0182029c053087d) (ReplayFast.packedGroup 6 0x744027803305ee05345b280c9107a198c782867708e6028418a8d0308f611e467f8cf909ee391c6f342f783a20f241be8eb50cc619945b281951e0a394c064801f02e70bdc0bb4117800e2fbc05c8173022d10561a9806101ce1a143384117800e045c592814304e22fbc02782f5008a0e9c77d815302b22e8c5b280cb06d21a7c0ce8025098a1054346869318ee19bc729865f00c2039c12782cf069a07fc12046d986d21a7c72c8254898b00940ce80c904e2013c17a83690d3e1054346869318ee394c32d865f052e039c074817702ea093c12a8d0106a2128c1ca82090b623caa08bc0b9008a050c003827117de0bd4089811702e706fc041411783a205cc5b280c900aa02e40278033074e045c127825500060824103820118ee1314763867b1ca6196c737810f1746054c74e8eb5052e0654680817702ea03a42d8839509463caa262c03508e6028467d8315083e340c2d78d00822f02e435b8df9021e020a089c0b906d2020e7788ba2800f050c17a8205000e0b4c15586bf1d1e020c13883850d69020e0a1820505ea001c16982ab0d7e3a3c74580a900ba045c13886b507960d841b48bdf16f6396c5ab8083004a2a2c39b8e48800f050c0228117162209c4089812f098a001c0a380e31515131609781d101660df45ab814106c7398454541138796044a0e5c14f1cc1044e0a1811704e22c4410282f5008a2f7c0e881131d3e0df4167814d05562dec0e3c6bf06d21cd2089c11716222f7c0a18271008a044c5458eeb0166081417a83a716ae20f43318e5f1d221ad415582b106c20da41b182cf16f60e5c03986d90396300c5ab81d108ce2ff46de81551b6a301426b85e9098a15c451941139dd602cc0e8817316ae3d14138820505ea031c1b481c70d6a301c35986b71cfe37e41588113071e136471a4f15890215ba775c1d104e20bd4775817306fa2a2c0a680ad1e2a2dea775cf49015a3bac5454f4996ae02cc0e8827100aa014417a80331dd62a2c41e86631cbe19dc35a847306d22dec01b80a1062a302c23d8479180e30047a3c4f708453bae0598eeb1e8b3bc45bd4eeb85ea0da47754e8d9d1a07b27a1ce6f1e830da434f4e4b85aa392a79fc59d0c4d3cf619a83949c930b4c724414397d2050c6514f3b8032091279cc0b705f2081401980231a32119c03982cf055610fc73f8ec71ba2104468f4f37816610dc2188d191a3e119c23f84949e6b02cc24d4e479c8e07e2799c0190809001e0038bde9e6337c41214ebd8aea13740f68ebd02213cbe05083151a5d3cb62d785b31a5e3ba468f4f2b8db61862793c3150c093c8e117801a822f0f2c08b4f1d859e3c72788ce1304813c262ac855502223b340bb4edd86c20ee25a2c5eb0b06162c1234117828609c4003402d963a107c5a34007828608141798045000e02b408b802d162e0b4c00e82ab0d7e3a2c62a8040805b045c0038143008a00b404580c11e1202b410282f3168a3b743318e5f1d22093c155836105a6396c7774edd8082382e00e8b40968b074417980830cc61ae61028f22810702b441e8041003a2c0a016c117000e02b40a1820505e60114041802d025e053477782d3003a382a016c1d1015a081401982f300a21ae4016814b02762d0c5858e5b019a0d840938ec90d6a13c45a2865f1dba2cfa016c20503a21ae4056802d163a3bbc72d80cd06e60dbc1b081270d6a197c335804100462cf47018f11168613b426686270b3e101a788c42f16822cfc5b7c47f1bf9020e08b8007015a050c102803305e601445b7812f1d663c441698b031dde032400f883d02aa198c3328e8b1686397c74886511ca639f41588083079e11cc20b8dfd167d020e33d816d01053c46097820505e60aac35f8e8b1e212dbe08b8b6e8d7302b4179805105a6007435c4b6f808a07440d881f2822f001c056814305e601145b78c55022d391e2908e4698ab01440a08b5d025e00cc0a5813b18aa2e0c0ed80cd024a049c764836109e2315c35a8c4d0386197c76d4e47832a05da08bcb6f000e050c0228e47022e02dc6294f258cc63c8e72f8e910bef093c73982b0822f3acc5c180cd00aa02b41798f2502a231542fb82cf00e6045c1b086b50cbe19ac02080231e45045e02a8eb3170617dc1678073015a08141798c5308ce311c0118117008117de0ed8037015a081401982f300a210fc15586bf1d9617dc7478ea7049e070c217836118ae313427b812c9e4b076c102812506c21ad4359865f1cfe19ac1558041059e008c0398f2398a6119c6234ebb82ea3aec1584e4796de001c0a1820505e601145ae883d0cc6397c748824f05560ac41b082cf071e3acc5c181db1c8e3c760d68e7a96df001c0a180451e3a2dba790cdf1048d3c760978dbc9e2712342b54b6f816607445b781a903f12dbe059820505e63c4c359865f1cfe19ac155883d16de0b3c039846716e53c4e6de820505e6093c1b08eb31e22045e3318e91022e0ac2788c83d1e2205545a64f11907a2dbc5ba842f16e637445b84b6f815a20f4020802316dd3bb61bf80e6805b02b417982d11cc5001e0a1820505e6001c7768f11005a2c5a788c20505e63c340168a649e1b04bc77d4f09840a0bcc5a0802d85a600b2776c007025e3bb40718a989def1cd435f4eed81660114003812f026500b615586bf1d1e0e1412740078286))) (q (q (ReplayFast.packedGroup 6 0x2ec01a820307a62d8c0a7815d1736332c065819f1d7a11cc01443d3840602ec064802b06a602a40378689059e1abc039822b064e0a6466785911981020602a8307036e02ec01a804f032a065c74b8ead16c60b3c637814f02ba080c5cd8ccb01960f4c04082fd19a21054262cccd03be131220ac0cb036e13742ba81110d1a1a5473f86d1055e05bc2b043d380620aac35f8e7f1cde3b1c088847309ba00a601480a08213040c08480d106b1067e0db804f0062032c329867d1d7633346fc838f03be3b7434f4045800e328c5f48045033e2c8c1e9815302b22e6c5b1841500f61a2c08bc025022d10560ce80cb060e02ec20a8c6f05260cba20ac02505aa1052345cddd18dd0f4e6e48cc8833f0c1c05d8be9015e054c0ac8b9b16c606fc065819f00f60f4c637864585263ac21e9c1d1060e080c015806f059e3a5c0ca8ebb06fb0e3c1df419f806a074402a80a1033e0bf466884831991067e5f481531736032c0df8031006a074402a80a108e6013c33e8dd31d4e39941dc8ecb071e067c34540af81763982022cca317d2001c6598391008a2c8c0578c6f05263a741ba8f0b074623aa057c2030e763b4a022cbe9196607046518391000e02bc0a9815917363c2c5b180cb021e01143468c6f0cb63ab40cfc19502e902be6518be919660e440038e0f18de01145b181a903ea0e8c1ba8f0b1059011610182fb019200ac352819f00dd00a60ef8ccc800f01140038ca717e6337c01982f9009e02bc0978029158a3c3c0a3814b027605046178d29174e2d9c0e8837d1cb6033459683611d92049c05286b51a5613c432f81c31db6347a014c12f194e00a413b826d1a5a38346414029825e00a40978ca719be081402782f91d462cb47868c2f036e04fc0a4813903322d9c6948ba71c96033476481db1906049c6958e0d09e234b468f85b308ee1c72057c00717e6013c66f8ca705f200cc02280af158a3c3c7598ba703b60f4c61781b701561914596801d0332010433186650cee19bc35c847300c6022c22f84951a4d191632280b71a4d191602a80ab036e076c01b804f05f200cc3228d1f0e2e19dc33180411e72349a322c055015606dc02782f90066349c79c807f008234bc331883d0ced0f56066812c87a7337c7598ba7040a013c17c80330d46028c0528d27165a015403f8d2f0db2347c2da843f1cfa0b3c3598e9f1cfe2d9c15880c9003e0e4c32a866707aa0f4c79b8d2b0c22191439bc6610d411b6623f8f348d47081402780330d462cb400e80410cc6199472f866f1ca61ad41b08e5b16ce03240ce865101d2018c1e784bf08be0fcc2018d188d47076c01b820505f200cc02a80b30d461b6469584c5079234bc2da8d1e8db302cc02a804f03861b64239847b1e5d1b6676386771cfe198c1558041059e007c74f8b668d470be421f8e7d059e197c74f866b16ce007c02043739cbe39f203fc1db006e01fa057c007194e02bc13b826d1a5a320c20f8d26815f001c0578c2f194e337c1028bf3009e0be401980451d662e9c1b980a3014e2cb46938e61029e055c5b38d290192065c3518d1f0db2320c20f842d1a591b66015806f01520b3c34080730ca2119c1e88d188d472fcc6178b67032e032402a8cdf1d662e9c0ed8035009e11fc3518c83083e34b47968f1d087d1a8e1028033005602a43408651079e37f21b9cca717e63acc5d38c2f036e081402782f90db2053c0ab8b671a5203240cb8ebb071e1cdc5968e4b19060dcc0a78b6702ae34a439b8b2d004a00d417c8049052e34b43518dbd085a347a351c0331d8e19dc72986a301d214440f64dbd88e636f40098dfc8e6f076c01a82f90066015405887371a3e36f433b86a303da0f242ba8d2a9b7b076c23980a1062a34bc41ec47b079234aa39bc20505f200cc38b8ea70e3a197c2da86b51a5e0d84742471788e611e479746d99cc20dce05e8d2685ef0d8435a40af817202bc0a1c2690091045e16a806e815f001c66f8ca717e63acc0238ba6815300ac1a980e6800f01140a1803305ea001c5f7804f04e202a409780af158602b40a3814b027605046138cfd17462d940e88e5b019a0d841b9836f024e3b2427684f119fe189c67c81c308ee10c47538d010cbe093c100842b18ee33d42ce84cd0227380c20340af825e09c45f7804f05ea00cc7868c27015e06dc09f814902722d9467e8ba3019a076c09381251d9213c41b08cff19f211dc75387170cbe16cc1278d010402383463b40a9800e02a41e58c268153050c003827117de0bd402281d1022e028c05480ad19f62c9456180550226020c0b9c0350d3e1b64349865f049e080463b841f1a0216bc2d98d031dd233e208bc0450286001c5f7811705ee2c940b981c319fe199c67d417384e22b0c00e80410cca394c3318f0505ea3c5c5d18737029a2d94064819d02e51cde01982f5009e09c4561801d0082198c33b84731cbe3c1478b8ba303a21cdc1278005107a049c00b80cd084a2d9467c819d08ee05dc67d8cff0a4237a241ecac3107a33fc23b8cfb19f237442788cf5086a33f241ec47309ee33e423c8f271a051cde561801d008219947298361024a396c0628b65033a3bb217bc00702862fbc08b8ac3008a074417b81c319fe33ec2408f1e8e6b0f5c35044c5862a37b21e4c48b1e8d0bde059805505ea09c478b8ba3006e) (ReplayFast.packedGroup 6 0x1a9434a8691000219b40f6854700c5191617c8e4b0c8a3774648464585f2392c102873b1d9e0bf43ad814f1c1e0f1c60c45fb80ba0be4102819503323b8454c8c3907220ac435f8e6f0d5a3a245c18ee3029e1c2c707810104d230641a6802705aa08a2062c2f9040a01440198555018a2b541c881c10e761c8476782b114de0b3c53f86bf1cfe396c7478ec706c2095c35a85fb04d2191457840c585f2392c0628c9105263a7441e464586120caa062c2f9040a0e44352873b1d9e0ac406286bf1d1e0ab40a98f191c1e0d845af86b504d21cf22aac05d05f208140ca819d07022b54794839105621afc7378e8914fe073c0a681f287030e045b5873d04d23acc0fa8bac87030be4102839105621afc7378e8f1d1207d4156cb4d0e7a09a40bccf0b0d69013601482f9040a01440198007009a0ab40bd838115aa299454c83911d9e015434882b114fe07b43608e7f006e3994763817908e614842aa8aef03ba37fc0508ae3061211e4578438187022cd41e38b16870300a400388eb03961c7417c820516d6032447f8d63061219141c082aa8c8b1afc34280a90c8a324247fc71d16d60324024837385f209a4149837291d71c7441ec743175920ae1848eb08e3b0be410283910d4a3b3c15880c90d7e3a3c17e871d0eb70f1c5ae42fd878e2e0a156c04d005208141568ad514ca1a9476780c914fe29bc0e7814d1ced0ab6026802905f2081417e8b3507221a9476782b1018a032458586bf1e322c0c3858e8f06c20ab217ec035009a00a417c820500a200cc00380550eb60bf40d4849516d61a2c35f82ab059e20f45d681cf02a60284707847306be324433d8353038620ac6af848f0bd120f6759876784d20c9a3adc007009a00a417c83091bbe06a424a8d6316d603243a18bad02a63a74707826906e70a646488d61015216bc1b986808e87050c759468b81921a1473780a9055e324433ac2931d39125617c820507221a9476782b101921afc5a68e8f0cea3a72156c2690d69013601482f9040a0144019804d092a05ec1568ad514ca0e4402a82b10d7e39fc7378ec71d1211cc53f803701420774577847b0c0a2bc2156c2f9040a1a2c156471d8cea1c2a345c19505f2081474b82cf05561afc737868b1872065c5b5871783960aba345c1951d2e0b3c024867f840a0be415586bf1d1e19d6134866986ca1ad224ac04d032a00a417c820500a200cc17e8ad514ca0e440e0805505621afc73f8e6f1d8e3a242398a7f006e3c0217ec02905f208140288033000e00d417e8b350722070415886bf1cfe39bc7638e8908e62c2c0e7815301420e8c3ad42fd85f208147568e97059e0aac35f8e6f1d1e07d41578e891e162e4413686b4855f3d045d6404d832a00a400383091bbe013456a8a6507223ab40328aa906460e8c2f4826d11fd013617c8205009a0ab659a8ee107220ac435f8e6f1d12072c585404d832a01320bdc1c1036e30e2032c1951cf5013674b8323009100a60038be900522ae40328b23009a0c1c156817b018633220bdc0a5003a05ec332866f098a0182088cf0502210ab618380a5003a06540cc819d183e2d8c05f81d103e605345cd817b0cc6399c39f869e82f70104134832e809b00a455c80651646029400e8ca317d2001c659804d0d2a000c336826900c2018c167845f1992030c193809f092901365f48cb30382328c1c882fb00522ae40328b23014a0074017804f000e06540cc8c1f017e05ec0208269055e0c9c16782ad1cfe3b2c763867508e6013422f849519910abe05f8dde82f7066460f80bf196607041c882fb014a00bc02786631e0a3a4433b82b1055a0014167817b0a420cb41848cd108f633246e68ccc80cb00a455c800700ca09a4157830704fa3ac463742af8d16307c1e38cb280cb001c05a805500522ae45f48ca30d16307c05582af000632cc18380650042008c6378cbd05ce3712032c0ab036e00bc02780410cc619a47458e671e0a1aa40f682fd1736032c032867f02ea05dc2a98361071e33340ef83b885fb00dc0ed80a108e619ec17e8cd100fe332236cc1db0985000e34a86630082000400186a48d2b0e4417d8f051d221a8c00282b0855f02ac05a81951d5a31bc10180211cf6010416786631cc6399c74882fb05fa0abc6598cd1071e130c0ed8b9b1caa19fa345c0070052328c5f486950d1632cc368c1d10d370c1c20a468b816a2ae434581a916c6032400f86a50d4607fc101869b18de1a1417380e700e60d34664824108ce0a5465e8437199d1a8e1c881c102e91a5600381950d17332405a81f9013a3cd220ac3bf07820d041d2411186fa05d2014c02904d23ae400340458bd6188c108858306b60912014cbe91946011460f80291646001c05781110d150a9e00887670f0e03e473c82448223029c0cc8203004e0b547258061054e19c45b18e6f0d5a053c3a182288053001c5f48ca3008a307c1e38cb3060e06dc05d803500aa02bc0cf8c6f040600a403d8cc90102333420a814f02ba2e6c66580cb09ba04443468e7f05561316167832c882b067c6378b6307a700ac1c0806e81030c1c0ef8ef48053067c6378055036e02ec01a808100520bf466882a716c6053c0ae8b9b1996032c75e84c4854f080c064802b06a602a434086891e0a1abc34c82a70451067e18386448053020402a8307036e)) (q (ReplayFast.packedGroup 6 0x31dc05d841103b611e40018307019202a4088868088f306540fa8c27032e2d940a780cd0202049420bc33906b1104656182991a02067c63b820117460da47a086930cbe093c12983010b66340c67c848d1e4d0f0e0038001158600a41e183f384da05ea1e1c00119d6001c5618bef00520d941e18c7707260f5e707829302a605641ba804511e90f0e1b282ff017600d4100824f0d6e37e47448ba3078e39446134393878e309a0e1c2931d3a0dd42f488f482f7377463b416d819202a2001c1cb16c9000601480070002000c0b6817b162209d40e141ed81860cba0e1c01d060e0be410280410cc6397c74886b505620d841c7836907262dea0bdc27502da0c1c0bd81b5082905ee05a8055060e05ec3318ed500822f9c01182e700e62ff42338c0282f70be402880331cbe19dc35a847306d205c45bd416d84ea05b40db81b5060e0be410281c302f62c5c00e8f25008105ee0bd81c382da1b4402a81c3036e1a7c62b80370102314a0b6c27502da0c1c1e180890186382c10282f903da0ac41c780410cc6397c34243c3840a0be40f682ab060e13121c9c1db07850df61be8b47052a0caa1bec43108722cfc5a18b4107b213c433c417b860e0be40e886b90cc6010400e869b1ddd05b613a82f902da198c102874682e300dc0ed80a082db09d476a80b5060e05b4173832c82db02d402a8307107a00dc0ed86ac80070004001802902da2fd413a8b11003a01043318e5f0cd105b65fa864517ea0be4102827506ca1ad4359865f1cfe19ac1558041059e007c74f8b56800700040148007000602d405f80c31ab605ec17c820507220ac413a81ec8007000401482750005045658e873b16bd01360ee81248007000401482f9040a01440198007022a000c0e0817b009a2cd400e80410cc6199472f8e910cde394c35a8e7d05620aac1b08631072605b40b882d51cb6018c3288c9116d6117c1e7858101d212fc25283f30d42350c1eb84090b6616846b0404d838205ec0e182f9040a0144019804d1d3e2dac064801f0082198c3328e5f1d22194472986b51cfa0ac42c08631072605b407484a50e661d2471841c784ae358a001c0070052000408a82f9040a0144019800303da0ac41c88393166a007402086630cca397c33b866f1ca61ad473e847306c218c40e38b6b1cb630e40cc806308be12646ad41c79e0a071a0f6c2f900a200cc35f8e7f1d163a3c76380411cfa11cc011801d08222cf42b58b3e8007001c0148001022a0be402880330006013403981ed0cc619dc12b8d6308f611e46af83c91a9d095e184832c83db01040118d4308ce356a001c2f9040a0144019839100060ac40ca86bf1cfe3ab47458e8f1d8e3b540208e7d08e6008c2088c970ad632620e3c0c9033a19440bb806301d2160420b84a907e61cd208ac2f9040a071c5d6839100060ac40ca86bf1d163b540208b91003a04520e3c2f91e2d04567568b0a809b0b3c1738e631921000601480070002013454581ed022a2dec0ed830705f208140e3873f0d69045608a81ed84da37745f3411585f2081408a81b50abe071e183837d0d65045605d8035060e0be410280510066071c12b8bdf06d21ad435986b70cbe39fc6fc86a91d4e0aac08a81ed059e15641938c070526077c5f386ad05aa01545884257817600d418382f903a217dc23980a100aa2c44725836917ce095c149873d16ad071e0ca81c7162202ec18382f9040a0da435a86750d662f9c73f82930ca5071e17c82051d2e0b3c0e382aa8abf0da435a404d809a157a1bece7f06fa0ac2342cedd0d69157e2af86850d3629fa342c30705f208147a086851d65157e2af869b0e8523fe149870b0356011444047438da20be43a18e4b028623fa562c5830b4523fe6ee883d9d662e423a1c1990e862e0a390cf4116991a9e0ca819d03e6056475b455f8da2157c34dc1db0d35194e76882aa8abf157c777826d1bba2c722afc69f0abe1c84329819f0e39194e47f8055006a0c1c17c8051107a077c562865301963c240f68f430d4d2b16136819f193923fe0cf88eb84da306241ec2f900a200cc05084731e8619ea390c2f9040a06540328ead059e0aac35f8e6f1e821c761368b908abf015434f8035060e0be4102805100663acc356871d0cf63a9c7478ecb0abd1c760ef8bc7013a0c1c23d86bb8c0a2f2a356c0a108e617da34fc1b7037e2e0a34ac1d107723c6406b83a48bef0be41028051006619ec7538e8f1d9617da348c1d1060e0be410281bf01963aec1c783b906c23a6c34f868584d21a341938e7f059e0aaa000c0070002013605d80c315d50006014800700022fd40268a8a8ceb0be410282d505561afc74781430d6901360268645878e2f7a026c2f9009a065433e8b110c8a392c5bd867517cd19f60d48b5706ca19f45bd81531d3a383c1348be70d6a0d4c1c6c6b70d760e3233ec36503522d5c0ca81c5018e043c34686931ca6197c05486b517ce09dc6ed8c08809b0be410280c5162219145bd81531c1e2f9c16a804c8c8b0be4102836d038a095c5ab873d04d20a4c35a8be70d660b5473f82aa84af0be4102805100660094063810f0d1a1a4c6fc86550cbe19f41e7825708e6105c6fe8c00818b0be41028ead1d2e2f9c167804d84da0aac1b28ef6800300a417c8205000e0134062817b0bf6191456a8a990722) (ReplayFast.packedGroup 6 0xc0118143005a299405382a6805b05c4134873d005905c605186d1039605c20f2c4ab099d050e01183070146050c02281e4854f1b4454c41e580aa0c1c0518eb314fe076c575807f0e222bc457181c78b6a131421f41438146050c0e581c68287028c0a141c7814601ec18382051d660cb416782ab087e1afc0e38e8f05ed071e183832f05322f2476185af013a1aea031c1a91bed008e183820500f201ec011806314de3ca453280c9014e3aec54c838f02f307441df4063860e01ec05180631dc20a9c016817103b623fc0bc80a7163a05b435c868082f32c5c08b8c18805b05e40e380a704da09dc01641c784da09dc60c841f18b105e662980a7168105c677780a701d5018e0318065836207d2031c307040a01ec051806304d20c9c16782ab0d7e39bc3908065033a1a446e78bc280cb3d04585406383a201ec0518eef0d4e1a445a681171bba2e42011c30700f201ec0518055004629bc06486d100c62bac0228eb314fe00dc0ed807f01021c445788aef15c616d473e86b30cb614940bb404584d209b47578aa88047028c0a180a300f61b4402a8307040a008c0ed804502e201fc388831d059e0aac21f86bf0d823a3c73286b506c20ee41c7869900c905c603d8b73033e0f4c64d406596ee16d45b8404596ba067c1e98c188047081403b807b014600cc5db8ddd107a008c02482991d662d345e4816d019200ac3408e5f0ca239f41e785b31775008e7598044800b0a6402440038046001400180290002019456a83c715310196051806502863acc0e58bac80cb081403d80a307223b3c15886bf1d1e19a4134870b05f9008e00280030052000403d806515aa008c0a98391019a073c0a68e5b024e18e41bb833906820e1c40d406580f605640328dc91ab5019639e826901c208141c88ecf05621afc74782ad0d6a0d8472d400580060384014800100f6028c00381710bf600140f28b16800b001c014800100f6000c0ca8ead000a2aa41368152800b081403d80a300ca0b3c15586bf1cde1c5c10282ab0d7e3a3c07081710bf60654002867f0e150016002817882e306542aa838114ca008c0b88152800700a4102800100ee01ec05180070006081c0e3837307262dac0648d5b1bba32441368205006600ac03780a9059e1a04039865108ce0f3c6a18dcb07a2353a1c9c2050d4a03243ad4373854e03243528b35014e30e2153cb5d014e2c0a0e3c029040a001c00080a300f6000c0e3820684ab094c5b58b35022e3242129c20501cd071e102849516d6032434586bf05560b3c1298eb3175a3a741b981c684a709dc1368d611bb63242103cad50d1e29ba001c1950006081c7708ead0412065c475420984da2d7a103c00304d206542aa800502e23a74532417184d23ab474e826d155100161028023000a08147568e97059e0aac35f8e6f055e3a2438e4005966a00145854023840a2b5453f800587223a2475482b0800706540a980050aaa000c1498ead1d3a3bba002c20501ce008a001c153032a155400181f50009054e1028ad501cf0e441b28ef70561001641e80051dde00ac74b8083859e01ba031ca6f032e2a62022cb83032e2d32011cb6b032e30e2002cad514fe0db474d4003870229ba000c001000e00a4001800504ea008c592801d0082018c332866f00c20b3c01380c319f5009e183832c8047009c5b28275060e2fbc02a80b5008a06a461380831daa010463b802305ce33d4039846719f5020e0db804f0066198c7458e671e822e8c0b884730cf60c04681807f19f5018e0138b6504ea2fbc0ca8045164a00740cc8041184e198c05f81d103e6399c0a68062808b009c5b28275060e2fbc027803300aa02d47568e7b18ee0b3c10080211daa198c3328e8b1cce1aac7a0822917460d340ed8e0702e2309c23981b70cf60c046818db50db20dbc1d2402797de09d400f80410cc6399c7a0869b17450016001800117de00a40038ceb05fe070413a83651e2e009c5d18c77008a340414a800505fe09d41b2802718ee0704064801f0082198c3328f051cbe19bc12781ff01062c940ce8206810709d400f80410cca394c06482e71d5a09040ca834d01cd011667582ff04ea0d940138c771e2e2e8c0e08045000b2d940418b25003a010433186651e0a397c337824f000a054c103c74102ed054e0cc8c270e62396a041c2ff04ea0d940138c7705ce3a7c1c9404585fe09d41b280271e2e2e8c0e0804f00660c5c064801f0082198c3328f051cbe19dc3378e53049e09542398209040e16bc2d88d0306120114592819d02ee018407484a305b21b2c30c4045806e015405a80a1039e0e4a013c2011daa1ac41274003800200a40038ac307860fcc1838ac3017600d45f78083164a000c193802705de383c022873d0e1605741538c270d3e2e8c67e80cb1d7a33fc0408cfa808b383c5f78b25004e0b3c5b28045004a220403081ab0ce2054c73780639e822e8a013c19d03322d9439e8c26800702ec149829918ee34041298ba30006009c100804f006603241a9819d02da1a0434486870ca21abc33983cf0456018c2c7859108be101467a4253852631dc013820105323404027803301960da47a0868d0d26195432f83cf049e094c18085b31a0633e4088c48d1bf9020e0418eb91585020e56180bb17de04440db81bf0106309a088cac3033e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e40518063000204bc003807700de01ec54c80a9014e07a4183813914ca011453f8055006e03340ed8081024a049c577836109b21ad435b86c30a4a158203dc023014639d40004077800204bc00380af15d501be051812f1cc20322019c03300de37ec545406f80ee00ce000803301062a2a019c0230146018c000800700de01fc019869b00fe0be409780a91c1e031c12a807b018a0822063c03305f20814097869703ea09a40ca80c680ff04bc0998de3015101de01180a300c60004097813300ed01be037800080ef37ec054403380662dd409a8bc48067051409e8b4c8047000401180770066051c5ef403380ee008c031800100fe0004031802300ee051c0198c3881cf162c35e407f85f209d40a38c5480ef00040978007017e01dc60181fb017e027424d4077800e02fc000812f0266001c0008063004601dc0e7803300fd01de05f807680ff04ec5d64077825e07ea019c27500fd008e03182f9040a00cc0288001025e001c03b802315162a640db80c915d6030c054814902720c1c5768a7f019a076c7648125024e2bbc1b084f115c611dc7638ea71cfe197c15586b5059e1d9a064ca99027e29ba03fc2f904a501de0318001025e001c05f80771bf62a2c0fd82f9040a01440da81d1039e074c56a8a7f15de0e44065836d03921a7203bc0bf040a04bc03b8a8b00fe0654099820680ff02fc097807f0151031e08b80c90d4a03160a28d5c81530be41c5815281072d5c0a28de5180901fe0e881f280f70814136811480ef02fc73a406f95d62dcc0a28de51b39018e00080231572018c0a38c1e80cb0f941f1862680c700040978023157204ec5cd8007005b073c015c0bf03f500a602882fb0722195a011c0070002000e09780ae8003001c0148001014601ec03c800317de008c56180ab014a309c67d8b25005a09d474f81a905ce07e463b81d1039e0804675802b174500b65f7802d18ee3ab41738073018a119c14a8cf5086e3402016cb6504de00b418381d100ca06540fc402d84de08045b28ceb06a60d941c6824e80570db47448e59049d008e0018bef000201dc03c807b014600a40038023184e029c5928cfb0056018c0168c770526383c75682e7033e1c2c07c8b4519d60dd478588f4805b33ec0538b250146018c02a807b005a33ac183832d00de01b4730814f1746125c1b4809d02e501be183832f05323404057807102ba119c67e843319e900b6100806306ca093c35b8df91e82072c5d1402b984e2fbc0198b651bba03240cb8c77040200ac0b686811e0a397c328869902ee12a41368201049e09442c0833706ca0dac7958394804737ec01480010006008c5928cfb00c62fbc03c807b000e2d940ce802d060e07440bd8065819208040b686811e0a397c0ba8e73049d018e136827718ee107c680402d80062fbc011800100f600a4003802d00ca2e8a016cceb06da3a24349865f049e08041eb8c76804737ec00380290002028c001806317de01ec5b2802d060e067c63b820100560d4c011819502da1a047338e5f1e82093c5d183610d29008e10081f51d2e2e8c16780231e81018e136827718ee376c680402d99d60d945b2802d032a018c63b820102da093c72f868080c70a4c41581c2805b07d47568e97174631dc1678e89040200ac1a9802384521abc3494003800201ec0518029000e000c05580a500462f7c6018b1104ea0154016830703a21c44600842b17fa119c249402d97ea08141b286b50d6639fc15582cf0059008e0008003014a02ac03b807900f6028c014800700462c5c5a0806300de1b4459a406f840a0e4415886bf1cde3a3c7448b0b1cb60d8413a86b480c7018c59a8307018e2c0c0648063166a0744183801f040a00cc35c86811dde37dc0ca8ebb015203a41c78b1d07720d8435a86b31cfe195415583ef059e0df459e406384ea094a011c001000602ac0518029000e0154011827500de0c1c0318c5301d6076c03f871118b6071c626406f8046000400180ab0052081403d806f01ce30e2037c2051d3e0b3c15586bf1cde3a3c35a83611cb63c2c15740238002000c0148007004609d418380550156081403b807b014600cc3688b5d18a6032400f80eb03b601fc3888c5b189a16d473e843f0d660b3c32a83d11cd2311a01ece030805008e0008003015600a4102807700f201ec0198007004630e45ae8c530722032400f82b11d761afc0ca8e8f0cb23ab41e78c1904de39f42078b6f1899008e001802904ea0004001807700f6028c01480070046045c064801f04a600f403d80a3018a3ab473d8083192100f600f8205006600f414a8c9106a601bc1678e7b00e6065423380a91a861a0434486510d5e0fc4115403d807a0a7c173802d805a0cb208bc20501ce2daa062c32f0662027c0368498805b027c79a4023840a039c6ad4003800201e403d8029000e000c545802317ea0c1c0628b11014e300c5ef80c7005a37ec5ab40c784d207b2016c117005a2f9c1b482931d3a2dea062c02317ea0c1c051819f17ce09b4601832f065a0a641678c09087e16bc60584830c09008e06280231622029c5ef81590e7a383c5f382d50cfd031603c807b16ae008c58880a718062f7c1b2802d04da09dc5f3841f181100b608b86b517ce1adc1498df91d3a2dec063810e8047028c322867d0189000e0008029000e) (ReplayFast.packedGroup 6 0x2d423efc0370fbe10ac5dc48ff88261f6a475c2410b51220625e8626907b0fe42848d78905735dc21b8d8c9037168c31084d48fbf00dc01a8a80826f04dc74680408fab119403847af87560e423d1c2a91b6d1e862fa85b68ee700ec01b86210c3614123b7c5f5075e12623b6c42f0862369226cc63909b11aee0c386ba8ed7362421c8d8c8ecf10a4570475d8c42186c280475b8af6164a3a3c535031d070e25581c28e8711342f241bf80da11c2018c1bf00611d063a08a6b14be066453447418e82298c0ce8a888e8306840cb8a608e7f089c2cc46d78c6e1b5a388c6350e211cee04c8095007600dc2b7873b0ad91c4601d803709561402360c6c1012e025401d8039006e00d439f84fd0e822bec5428abf15d20da426f87110f491d06360873f00760264043849b1b4610bc6c5473f8132025401d80370ade15b431a873b8966140239bc13d14e91cd609c8a668e6329d409a8a6a8e43051c0a0813b16911b06360812f0d87026404a808703f6126c361471d8e3a336466385ad19b51c7638e8d970b5e366238ec5b30b6a36c2360c71d0a3a1c5c3608717012a026428d856f012e00e401b83c10cdb0ebc336471d8e2e1d643b08099012e025401c803707820ebc336856f0a2e15143ae4717812e025401c80370e230dd431b837b06820efa385c6e50ea11b661708326840f08fc10383588daf00e401b833906f51b0e01b80350d861b46540813915351b0e0a3813b17091b063d385450f451afe13a8ace8d7b1884312821c8d770d041d046b9899e041235bcdf31bf91ad604e808d02aa07ea358c3db08a914be29783bc8d5b12d4354c3e90c4d1a9e04380850d4b0f6c00d46a1829a049a031c44500c5177624485dd07d2115a34fc03904c20044050469d89561a6e31c86268d3312bc202469787f21a562be85928d27047c31c8691896614d438a850487df07441f7468f80e606ba346c44d08dd1a2e10485a28d1318e427d4687888e11b212ac57d04aa1752342c33f01ee0d72340c5f3082215f438386e90ba919fe2f8857f0ba919f603682ec8cf71b9c393467780aa0164177467580aa016411f82ee8ce70da465d467180b60154236466f80b6015c29c466d97620da465b46698aba156c3e746639b7e192a32fc3b30721196e0f081ae8cb3101426a46578bde192a32ac62306b1194e5ac819915fd194616a82d11655191658d82d318fd186630c8221044e1e0230cc77704461e6a2cbc57d0b290ee602d80570771156602a805900ae2c345f182d317c90ee6256853a82df18642cb8559001e023c092812d01220ee40498091011e021402d80590a3616c42b681f90c0a17a4328816f0eda1dbc3b985570be635ca0b7c16f0c89194602d805900ae2fb45fa8bf717f22f745fd85750ba61f7a322c7cf0faa17cc0f38c428c330eac2ac45fb8dfe1b5a2b0c6610c19157e2af85608bef2db40ce8b388abf157c5ad819d162915862b08bdc8bb7126c23645d997ee30f40cc8b388b63016c02b8f1a8b2f015402b85911cb606c22c8c05500ae06ba2acc05500ae15643b585911cb606ba2c8c5590ed6160602a8057036115865aa81a1161d157e0cb8199160115660ca87a1011e016c04883b90126021402b81f90f623c7c0f383af187e14e42aac5570f5d14ae185821304c113d6182820b050e098226cc11f095613fc28084cf07b213162458dfc8953086410d8626894b0d1c251c62704360e92018c0cb006109be137820104511266314864a892b1234211447b841a0b12231c463159a09d4655447981723972231c28304e20a04560443f896a13d41f2862687e700dc1f9441f89660452208c57d0b2d103e1f780a100ae0e921f9c03b09f90fc65df8bc10b5e2e62030cec500c10fbe02c830d01410f5e06d83bc806300c473642f3811a022c30142ab85e6080c16882aa87a7075406a812c87a3122c21143c38bae0e4e1d382a5073d0cc605a807286530cc4045832887230aa42f98cf2871b0d041cf438180da06ca1bec48f0a050dce1b38b9c86db15ec2ca436b8b720d8e36e8706863b1cdc30542fd81f20d6a17dc4b30a6d0bde067818c855f17cc32542ad8c42168a153c30d07810a4e25684ce84ab164c129c6e70e35094603682f08457118c249420987b6100a103c6230b51081625684d083eb0cec1d241e98aba14aa0e5c4ad09a9072611f835c838f01b40c381b08387100426a419f8c7214120a9c33902a505ee31c837882ef18842d183dd080505d625584d082e7061c0b8c44d0a7505b620085a882a718e408f837882870af41d241338be61762098c5830bc9045e2268534822b061c29b410f8b0e006a075c30d077d03a611c84168193161c2c2801a818f12b429a40c581fe0d72054c2bd0bcd029e2c185a481470af41cf408386760e7a040c20d058d01fe07f835e80fb15f42ed407b80aa02cc0504079814a02b4597407783a603047794025804a00c405380770262399c336407783420182037c06f1a4610d468b406f885610bc68e40638ac601162598534807f075406a818c80670d9c087402d81b60cec0c6400581760012011c125025a13bc0b44007819e07340d1818c80070924121833d06b5000600380010046000c561802d028e309a016c003158604bc09d802d1745008e0008023007e008c0518001025e0d8c019802300fa)) (q (ReplayFast.packedGroup 6 0x14dc5b18d2708020f6c2428457092612242a38b9b1412388c50d4d27821a2f1e2568acf0a6e12b45e34d238826194268cc6290bea17142ad874496c712b45c98401178d22be2a48547115d04360868dc716c638246918d19173614f45298a410b8e156c2858da90c82368a691c3ed12be296411385c7063e347e53f8d1d8bea296a086cb631c12043468c853d14a62e6c520855b0c56171c3a285f514a9346625784ab08ba027c046847d0a7a29042ad8d1912b10436527810d0a862322086cb6314b2347c5278e091736291c2ae84d512be089c07a80fb10d6347422e801907d2091c64889df0252043268ec09f011a11f468e4d1f949e12bc255845d148e027c046847d0aba34764af8d19865a0c7c6994b6396c61004680c3db08b52d8e5b18a0f1a022d8a68bc4ab17353406704853d14aa17f42fa8d0114aa188425585a3148219047104b63949e2d8c681c54114292d8e52d8a4f1c1217f42fa8b631a03133c6678cff8c82168a5b1ca5b09562d8c5234ccf880213545d386230b0e0fa4666845d019e027423e8ccf031d33e60928504941f151c29e8a0e99eb03ec26b4b93942a153c464410d821a2e4a5e5c557179533ae024816699bf089c11288d89737145c5cd4c5b8ab6316a57fcaff073d336e1e08e1e99b302d473d4cd1930615044cf4ccf80b6006c1ed8471034e1352666c3a507420c341634ccb9996224c2a1899e999714f42a488909993276c29e89d4998f089c46b4cc186821a7265ec433085a35da65bc55d148532ce311839e994712b46514ca78b0e08c42d24ca3899e32761ed840499370d041da839e915b326c2a385491159326e508854f118932662fc867f1c9a126264bc55d18b532461a086370c4d31fe4a3894b1622250a59fcb3f058d27064e0853d138522d64a2853d128d22ce459853d0a8622d2459ca270a9222ca637c37f1385316e33f8e4d1899315e2a68c56967f161c59f4c598a7e15145274c578a7e15144604c5587b6101a626c5f90c521922623c53f0a8a267a61cc53f0a9615145054c2f8c6a189a613c55b0c91307e31b8376983315144514b418bf22d02087c10f0b4921461c4885097f72fec222818715da14dc31086251c220e842d4830d08ca0b1c0d78bad00160fba604c6231c212eb603481af175a06c259aca4710d612cc580c639023e13fa57fc68315991aa61f386a895d3192c72685d484332bfc574868300b62c040c3841f035e027c04e844f1be614dc0d88e1f043218743508b34980f187429b4aff802a005c57f48a7980e30244538547116930262a4854f13f9301e2a585450a9a22aa602c3af138530061d3831707992ff61f4858c94df0a8c53782f097f712ec0c58536890b0f84242845697eb0f9c06e8df308b92fce230847d099e12bc256845c97df11f424d4bed83ce078c433425384a62c0a5f4c0f500352f9e0c181b097cb117423e847097c703c400d4bdf813a0f023fbc1e70fed2f7600b845c9797156c51e4bc99cc20a825e3c4cf09aa14740678100978b02740924bc386060b325e0c015002e0b3404f845c9707026c04e8b82977f075c1df4ba7801a2e9a5ddc4b500352ede31683af0c952eb60f88104974f026422e4ba3893603040d74b9d8e9e19225cdc63509f52e4613685b8970b086c10685a497070b3400c845c96cf2d9c4c54b7b8c42186c27d4b7783aa03540c74b758182126a301c4890c052dce2e7823b0b552dc638c8b6d8e4a18225b1c55d16c52dae31485f50c912d9e29e898c84d72c0c305826b0b712d9615082e1053d2d8e2098d9896bf17d451c4b5d8aae156c50e4b578a2214244cb4b5580360d243b5c4b70c4d0186030876a96a315745224b4d819a0dea5a4ca6702cd2d1e005809705992d0e1c389129683104c2db4b3f841a16a259ec37f13bd2cd61bd83c0965f1bfc3a6864a965b17d424c4b2b839a0282592c5070c852c8e1c3890e8d2f171c34b4b1b8b8e164a58bc50b14492c56109830b059926764d78e2313392c462fc8e20961f0ecc7508ebf0c9507060e681f8826f02ac09b402383ba008a014c1c100511e8613a8f1686d716fc1b546518c521e82322c6510c89136628c84d896170bd476c401f803e386a3b3c4310ecd09be010826e838b074c2b74033838a00ca0f4c4a703d114c60ec85308d43073c3504b038b7e0db2297c1d90a5d1c4628b871095d32ba40394b0188b2115c00c83e7022a0b2a57fc2c7013e115a577c1870a712bb60c38aeb8a6e18941d24ae981160234163801908ad2b8e247830f01412b5611382dc959f061c5344acd86820dda561c62b0c91170e2e1822306d92ae61828264955300541224a998416098a545c62506f52a2619d83a094cf04ac1ea81688bc3122418785e10c010806100826d049d17de2fb8bf6828b051453347138e2618e41e84713891601946fe406180c21c4a3b6c0bb065d1dae57b80618eda1daa00ec01d00c129fe2cc8a738cf6182a297c0dd0a5d29be058807094d708341214a69895a14da532c1d905ed19e61ec86788d07084c3414061814a01840204a63828e02ac0204531890e14c42b648898b12112c2f2488394c6299444182251111299611082231129298e439887f044e21d235cc3db0d5a0ce435c4a6183b60f022ffc20b04cd17f62fe809f0bfd0dae2bd836d0bea0daa52fca730276) (ReplayFast.packedGroup 6 0x34e2099c187021a251c519831f0be618343918dbf176e27041a0813307271c9439187191b7e19243278613078504ce1a0810d146617cc3e08187144e060c02b85230aba287c3b98c91096a2814099860b0b7a043c11885cd121904ce39287230e3236fc09983930df534ae2a3854512f934a62f9862d0c91349e2438456857f0afc1d24c39830e34a429c4b3f8d1605dc29d49fb987227ea15fcccd00320afc2018b3e9a1f06b40d880b300e5340e00c840293f7340c2a3853d13f5340e4fe8541144d33fe60a8e110b4933462c385851409333e60a85a30b4a0ff47098a04992f0ff42d44c5b868e0e7a3b9c18302fe061c02b85870b0a37cc3b98a04982b188c2c38ccc981322d4110890b0a7a24323cac3a107461e541a3857097d304145f44bfb846228125d3c08f03852e16240844508d128365fd8aee8f3f121c2b745db80aa016c04280930bb51e5602b800916f11e3e5c285708eaf24f41cf400b8016087415f80a08ae33024502443d80ae0044666438d818238ea1aac08701322e9c24d8468821b302c1aa840109260ffc1c6845b021a28342558e290a2e1c4431a8527140a15c43cf878f0eae1e5428a843d1b3928361aa840109260e341ff810d0ace28322b8c7990f2e28121c6c4ad159e061c29d848707190d561aa84ad07722b3c0c3853b0386121c2b8435586aa302e19d8bc581fe0d6a1aac10d06aa26064c08cd0941b33442fe8421133a17cc6d587b98ab6155c4ca435586aa283470c846f178a01a4267849b0c8202643dc85a28ee715b43b94c09812e0b1a5f4c7b507422f960e881ac978b188431284af02da38440d386029303151c29e898096f30e841d180591279295602b80590745283e042808f03f61642502c93d0036060c66645759ace15d461d493d868e0d2400d47d38b0e08723dcc5850f72015430147c99c1211645e285048f6b06b468781b08c072f94237457388de02dc24d410d821a12b40c3853b159e121c1c683b9038615c6370856e871b10041ed8456821b04341c683ff0ace12ac2a88def0d82145c26880f50a4e006c6f9808f0ad9149e1a385870c4d0e3608686e10acd04360868401071a149c249853d0a8e10043da87b716f217cc502855b0bfa36aa293c10d0802283c1c645258afe17e41e18498821b2fa41c6810d141e17cc292855b0a8e1edc3da893d0bfa0c7c3dc86028a4b1b842a38a04821b04341a6846f00aa149436087d28a4b043423780550a4a17cc2ad810d1c3211bc034852700aa15c42b986e1141a1f2474f87b919fe319a3e9c7b9141a05b42d181a71c26173c12045258fa61b843dc8a4114aa168c2ad862b0a492fa629e838c8a4b16f42fa8744871b0e3429287cf0f9a17cc6048b7917d130262f986e117d32fa45f9c37f13a52fa64aa831f147618ac5e383a7108b192c2b0c5610e991ee631085870b0a2fa426a45258a4a0e342f984010a821ee43dd884516f30ffc2558d170a2e05d407a8b790c6a006c1a3862696f3161c35b4525871a04342928b78958715745614b798be615043708845940e1574503862b0c921d34330893f063e182c2de837f071226fc4228ae98c6e147432145259c3211bc05b85270be62ba42924aff8b4630242d545278906126a292c5271b42149460545278a46149c60a4ae9834e283626b84d50c820ab21c6c10d149e0e342008d02871b257c1c68d028dc312ac28b84ce871b0c7c237805d14b617d430687250e461b1c6df82db165a2edc15283a7071a277a367cdbf1899043602d810d090e14c42b681c38136077c70f410d869a070c5678e09021a10ec68b83550a7a151c5028c5b14190d5620083550b4619045f984cf09ae11c40d386ce8d9b16f430546038b4634f42e783288387070c08643558c42333a0e1cacf1c1210ec0e189551a2e254464b895c83872b3c704843b1a2e070c1aa8c9906fe27721aac3af06aa274a0e1c1c3159e382468b843b178e0e9c1da860306a60e242f98c99149a2914434855d01f62de230bc34115fd07a62f9862b0c95070e56781e9038603ec30ac37f071220da0e1c43b06fe274c2a089bf03860d564e68c9713b907a61a0863703d22bfc1a0843b074e1b8436683550c2e18542f98ae899eb100438dc51d19e91b8638d86c90cfe03ec36fc38910d107a631b834115fe0c7c21d83a703d20f3437086df0e3236fc37dc5f30baa1b8e309864a83d3038418f81e1035a06cc0b5805d05be1b1437d86e90cfe293409f81e910d238a452246c9863e1b243718db305be0a9402e839f03660e9c0f083cc821b043445d873f821a349c39f8545129b253451b8227141225340c3841f15da14dc51282a50c4a0e841d38ea50e921b1c6d9473f9a4e04345198a5907f2257c39f85bf14b51cfe113873f0e1e31643658aed054a36ca45dc8bb1a5534be2e786429a5b17d44674d279a5a043469388bb8a8a152445d4d2d9a4e0434695ca330a9a2322693c10d1a4e34a65768bfb0431349e0868a0911152f1e1a0863715fd28262a2853d1459222e62c8a328d9f18843128e110b5104360868acf14121b3c69383ed0a92222c46685c717371cfc5b1c709166b1c946dc46cf941204344af8a59044e171c5e383ed0e7e1c1c38786dd0d9e0e24435851d040a03841aa86170666277c59a8d2314b5286e18f81e3182d28260868acf095a))) (q (q (ReplayFast.packedGroup 6 0x17cc3cc83410e51192629e8bcb12ae21845298a3d03d617cc31586490e921d4436386e50b4e18361c489a08a1b1bfc286860d0a7a2e9c4a789590c5615f42f986490e921c242a288b50e360fb458d460d8a7a0c7c71780e50a8a215c3648c150c5618b44ca8a1d0c1a1c2a364ce2f134a282411380fb0e362d0c1f686250b8e1b2242bc55b0f722d7452082270e3617cc1f685c714fd1c2e3858a41139617cc5e383a70c9d1c2e3158ea50c920e9c2f98bc713b1183638d8749044e0fb438484108a1b1bfc3068ba70a7a204c4a7895903d6143431585f30c921d3c38085768c1b1bfc29e831f0c1a302452088570be630540f5862d13962f1c1d3864f0e160f32604c60d063e14f43158c090d9e30562f985610c91302619d8c09178a2822604c33b17f70c7c2f987288d9b1b1c37285a68c1b0c7c29e855b148217cc30687250e5e1b1c3728b2503d6169c1c487b88b4f0c7c1e685a70d9a36ca5facea5129d25162a2894497d3151445a4ba78aae3c1a5c2c5f30c9d2d0e07d8b3f8a3a1342597c26705352c962ab855b10ad28362f9831f1a792676597873e929b0e241bf83870ff91cfe2be85d68dff061c37f82190c6a16c420f84b30aca158c29d84a3090a115c19d834106920f6c66d8d0f0dc2022c08280730a3606bc0a685008433061c514861d0c4a12ec1d286831a1e08645d3856f054e0234039837b0d4206ba37fc1870dfe18d42d8841f0966154429d86c1089224f4251c4a319991bfe0c380e5126a12b425c84070dfe2e9c5c2856e8dff061c49a8625095a12ec5928e2f175a0e841d383a5054a039429c843b088a178424d873f129a03940c386ff0a7125362a28c9914691bfe2a286fe8e7f107439f899c8dff10ec506894d00fa1bfc3a68ea51932288a592c187126a2bfe3128e11097612b46fa8be88433061c10c85389453061c08a853b174e1e7a506c9931932264236ec4ad0db924d60c3853b022a11145d3856e91d7151429e8a2890cb1c241138597141120d611187fa8f7f0fec49e479986fe33223cac67b0c211e461bf88348d93294c4ac85990dce1b22126c24d0b711e3e22285388d9f26941c488648d9b087c6fa4355999a0e9400a8354897b01942124355803212f425442bf89fe1404245856c821b04140d640e58d9a0d540c380e5021a1e3c3c8899318720afc2a88b250be616f430489910d9e1c8a366c355030e039408685450f1e26ac49987970f3230e415f8551063e1b32243c08d0add0afe0c38c15021a30e45d382bf054e189430f8347069214ec24384570ade0f6c68781050a36190c2e788ea8f1f0d543b9c1870ae11cee25a8dc28b4f0e9c152808288b3121c22c459d847a169a296c4b50c4d0d561aa85cf01ca043429686410ee6167429e898a8b3b0ca42fe859d134a24c428885f3063e34e22cec3290bfa155c2ce8935135e144418f85f51a7116762fe85f30a2236bc6ea8da68a5b0d5419d852d0c760d641ad859d046e168470881a70c4e2fd42374571867638446fa435581ca043429685db06aa0ff42b8873b0ee7311c4c6473b8a5a176c1aa83fd0ae203940868545125e264c4c587910be60c7c2ab893d0e530e4c30645718f1e0cec04183a503ae060c6fa82370ae2370a289c5090a2621622b8c6d70ae114562858515109515c619d843d003615c404b83c1010503961a680e48e33041468746f38ab62daa36ec1870db90b7619088d681cb043416e80e5030e30e42a886c1164a1e52072c52d0e320b74072873b0de6015c394473b8e320b7439d80e486ab0d5466885a28e770d0421e87298bfa14f40868545116a17cc3df8a2b19a2171418f85a50b4634fc1fe8bfb06511c66072810d14111bce57f8b2507fa1bca16ec5cf021a0b743b9818718720afc60a8ba7054e189429d848708ae0f6c78885a88a5b04344fd42dd8e52173c072810d0bb6190431d8773030e283460a8ba70e763c442d483fd127a0b74153c3a5054e0e8216ec187174e154460a86410bfa173c086834119220e941d084b30a5a0a941d383d10ade1204236805d0a8a31fc2f9864f0e921b1c38c82dd0bae08842bf8910927f074467547738b9e039408685450ee51f3618f860a8ee714f41c3890a857f061c0868341057d1ca6072810d0b9e15145a146dd8c4a12ec5f443c38dba1c8a072c3c301ca1dcc394810d13f61e5660a8b3e8e5304342e785fd0be61e542de89fb187215442a5893f14260c7c3948c4c8f2b124c1948947063e34d23b9c3c3021a28cc2a58a148de7025404b83c10f290f0e072810d07861dcc3798a0d0aa21b0459287cd0de52c962ed8cce8f9b1b042e785db0d9a0c7c19088d88d9b1b34312853b0f83112449e46f38a7e1f3c3e686f3199d1dce1e180e5021a1f043e18947063e17cc3b98a0d0aa21b341a08c6e8d9b17cc67f83930d991dce0868ccf0b9e30241948f110bfa32321e1c0e5021a28cc62c8b3d12be0c7c60a8341192233fc2598d1d07861bee2848a4681cb061c08680e513f504ce181839e81cb061c099853f18b217cc5f981870de618dc59280e48de7173c1c3891c81cb015c0c387cd19a2255418f83c30b46169407283fd0de6281433082310c16173448e40e58c6e0d040c387cd0306015c0868c91093e168c2d283ed07fa131c50284bd01ca082c71e885e8787173c32083290bfa) (ReplayFast.packedGroup 6 0x189a520c08b01120efa516c0f306b51dae31c876a8cab19542d24a2981e6006a513c33d067e006a4dac3ff136928361a18a0c89e702746fe44ed89e613b43134a0d868a006a502c31304c127660d281a702d126d607f868506ba0cf400d499d8c7212dc1a2862693171444285898892b336ec00d80f509a1255e0d981b103de0ef24a7c11f160213f425a8dfc928b01b42364935875625da46ec11f06e922d607c835e911718941bb486587560ebc4da48619cc20a6a42fc3c5078e30c242bcb2510be157442c45158a221452428c55b0aae24523eec1810a75067e091819e88c7118c142828304ee2aca3ebc94d11b60e143fd47bf8c6e1efa3e4c0d101a6189a3e0c08d013a07ea3dfc34506ed056e0d7815b03611e6631b864306ea05440aa81ac835707ec0d5478f81ae14023b9c3ab16591cfe01b8095077e0dd2394c4bb0a6d11561d588dc882b160c15e85e708aa061c57583a3062a077c20a44558b060af42f385eb09121ca422a83e707b6168c32084cf13f51ca62c182bd0bd6016c2f3806d0cfa112c1778309047608d41978087017e006c0c181ae8e3f17cc3a247198a02013427d46ff84b21af236ec1870a751b3626586028d2f022c04483c08d030fac49e466387b2108232dc307078118ce79183588c2f12d435683ea8ac317cc30545258b8e1842286c319190d116629f89d2883f11643e4440f874e0e4e0c383a085bf0fec26a42db8032090a10cc6391c7904362f98d291c9a175a072c6a708e101f61c3892280171434072800b14b2256c3ec87d7063e01f4525810d13b60d042f9853f145e086466086e107be281452b821b0c5217141cf860b074e094e33187228433002c28680e506822f144d38a590be618dc4ad831f148615741c9860b0b7a0e24321851d10cd0436005850d01ca0434717838510cd01f628680e50016256c18f8a59030e01f4521821906822f1c1d283a70be618ac152864b0e921d4436386e505b60f3402e865a8433002c28680e513b61dcc086c37f134d002e10c850d0016257c08689ab044e0c7c62c8a3304a61b841f685c71a3d094e286800b12be04344d5821918b228cc18f8a4f044e291c315855d06fe277c5e383a70c9a1d243a886c70dca0b7c1e6805d0712078443580fb0365086610c850d001601f4523818712be04344d582270fba0c7c49a862b0c4a12b425d83a507420a9418683a7175a0b641bf86c513be36fc1db864d081e15443c7421980fa0862086c33b178a002c28687731115002e129810d0016143420f893312aa14fc4a38e290712205220fc253021a18d4005850d083e145c37083ed0be6190c2de85238d2a129e3848b6c883f129c31a841f063e14fc2f985610c2e0e9c24c8a30883f14fc20f44a78c6a0c7c2f986cd0ac2185c1d38499149910f628b864284a70434005850d1c5a1a0c21e8e2d06760d6410f853f0be60c7c2b08253146110f619d831f0be60d6410f8561149a094e129852486ab172419081e994e6165a086c50d021a002c2be843d0c660d045e383a703d21a5c1aa89510c56129c2ae864d0e921c24399834f0b8e165a1aac227063e17cc2b0864f0a4615741aa86808d2f24cc4cb855d063e17cc1c985c70c150d561f6871b06a907a64aa81e9063e17cc2b046338afa1a5c499895512a224ec2f984a7176e18cc3a54697863e1b342f98561176e2b0c4e6443d821a002c28686dd0d2e0d0421e46dd8a1a1a0a34bc50d0016043421e8bc7074e1a5c29f8a1f0aba2fea34bca2703d21d24384869683d307a451d443d887a107a366cbf3133d0d561c48858821b0cec5e2800b0a1a0d54086868392aa14fc4a34355867638bc0728637178e0edc1aa83590306049c1bd8efd0c930a2c2b8c51f0c850436286800b1c5e15c40bf864901060a9408681c30a7e30120e1c3af13a50436086853f143e15740e146498ace0f0418a8307021a14fc50f855d141912164828541123910f6623853f17e5107e637898c821b274c1c2885e8017002c03ec41f0aa21b0425981870c6a128c1a483410676158c2b28f1f0b62336c045810d024a01f432486fe821b12cc0c38635094616c428d87c1090a14046878073029a06ba03ec1fb0219002e00584ad1451002e38c834d030e28a410c86210c4a12ec21e83a1074a333470883a7054a1a0c5d6807d001611145778551038717cc366407d830e28a431283a5054a0e841d3843d0e320d3436e850d03de070c0d7853900ba10ec03e871f0d962b5464c895c8e33061c2868a290c4a0e841d283a7054a1c6471789970c5617cc4ce4719830e2bfc5144705844a331a319c3330c661c12385c51702e91bfe31a84850a02145c38c46cd8e7e393432746c98a36190a286c6c901ca143437f86cd1c5223aa366c6ff0d921b34072860d8a7a1832367c851131d183630688608d9b1b24072850d0dfe38b447546c98a7a1b2428686ff0d9a24c41c488131c522512366c6c90a1a18d437f831f0d9a146c7148545131628b42f986430b7a182c43287248d9b1b2428686ff0a8a1b3c31a86cd0a2e1b841f686430b7a1c2c6dc46cd909a0e244c546c98a1a1bfc7178e2d0a7a25142a2884d145a07ac2f986c90e4a1b34397470b8cf61a52364c5c70c11192631a84ab0dc21c443df84a28a1b143407286ff0c9238bc29e80e51796255c52989a1063e)) (q (ReplayFast.packedGroup 6 0x51c09d8b8084ff09fc63a8285154509fe13e827f15813af61d281d7073d3aee75e8eba9d8b0eac1d789b69d8715142a488789d7b07ac0f1887c9d77201c0f387e08e6b15b475380a08e63036c0c647218e421cd43984eb78032101a6c5caf50862362a63bc0ff0b012f6e07c85808f0f1e1c74687808f9f10046e247b78f9e1eec29e87b68f9f15042a387ce80130ee400480550026003c008810318ee04121d1c091011e016402b8eaf07820e8a415c5bd086220aa5acc6370c852d4e048808500aa0164589c32f05d9194e3298b52833b2c4c5ed819d16b13ad6048808f18de0efa759c091010a0cb2758c091010a0cba3e8c7d90a7a1f42757c34118dd3aa602d80590bd53a9e02d80570a72024c047805b00ae3c7a0fac05900ae07d23bdc7870e7e0aa43bd4b6f8e2a2dbc2364ea38032005c1a54e9d847222d25a3c2ef05e22d1c7734e91802e12e4711c53b1c4614d245bc5490a8a22da747c0fb07013a3602c805b1cf13a261778e85816a01c20b6c587046a05b25cbc5c7172d39f62a881169cef239c4d38223126539d679d840699bf337c4ad8221124539ce23380709cdf02d40d9424d8c620932736c32505e1085612f821506b139a611185969ccf12b42688e658a76299429a4e638476169272fc401099d1dae3b5801a9cb31e542cc4aef889a2bba593c1d9164d39562a88d16968317145a04e538c72047c2804e51823e05920dec5bf037717d43148744836f06dc0de81bb17f1222e30e888a995711fc211428399560a0c13f827718d932ae728826d04f232aa728cc8b04e231d2726c3f70b2501060108040829304e40a381491505392e00984049c9312a41624e478a42063a13dc3df0809010613d804081b303640964e3d887614d2711c1d903191cd609f81e10e421cd2710c59f048d387e00b84049c37006400b834b1c051e9e1b487a69c3320942ad88208d031a041cf430b8aea3592109c2130616097a707c0cd1d5604923dac7b5039e06b2602c0d51809383605c81fa851b0a340244e0b86123b7c2814e0981c60a6a703c0cd025137fe08f81669bf303f41af4def8c4616926f6ca27003603bc1ad4c7f867231fc5db4d2781fe38da1f4c6210a6e14ec1f48d269bd3189430f84fe976b17cc2538596972f0fdc5bcc6090cf6164a5b8cdbb099d2a3e1d3824b06ed23fe37e874c8fbf08f420b47db88a614d23e5cb2d1d062c0a3c9cb710ba91dd601b8b7901aa006a160c2c1056a002a3b0ce3f04c51cfe02c805505d21dd2164c20b04bd086e16482c50436179236bc5830bcd1b0636083f30f2600e401b837f0f4a0dec31286d687e71f2c1f946d7812e00e436b8c910e7d1b0631a86c107e618dc3b0855b06fe1e4a1cbc335072d1f2e2ad86c08f4f0d9c65847978856360a3bfc03b007200dc5da8b970b6a2eaa3b0c55b0f491b5e01c80370cc3188c30d837a8cbb0cd432e43f38cc21b042a88095010e00e401a86d70efe1f2c1f9851b0ec204ec09c81fb151d1b5e330803b007200dc01a8a77173210c436b8b9e8eff19843608097012a00ec01c84e30e2e1e9c1b383c11961198633083690fb61e5c3b08099010e126c3bf803b006a018428d88ff0f951f6e38b87a7012e025401d803706ca0f045d5477f8132021c01d80370dae126c5de46d78dae1dfc04c808709361f6c2e7800d0fbe104c20387110f951e5e38b83850f4d198638b87a684d715ec3a4874b0e9a1c24381866104d502a605482bd19651b5e1c383830f2e1b5c3d3436b8c520daa585c3691615315e036846e9167315c45946a1819a1a8235cc3e70d71379e0a88bfa9bc738540814dd384720d626e6c33f06b5372e10f8598879b0c7c1e64dc7847237d232ac23d0ca9371602a805b08dd36f60908db18a02131427f4daf82420dea3b5ca0d0ed5368608c837a9b3b096c5df4d99823e2c04312817a9af310042d140b1816201ca6b9cde50365217e42f8d13079630f26b1c5ab0b4a16142014d5f8c46186c1bc4d5d84b208726adc11b077d20b61d5882c9a7f077c1df4d3d817a0a8269ac4ad09620ef2690c58101f6283a68fc587046a169267fc0d3036133860e683bc99b706bc067810499a3061407681b08b630d141de44578b62115c00d4ccf8036060c5bc4cc9896a0faa663c341043114b631c852c9983068c64cca89191b07441534c83848231fe105821898ef06cc0d780f318ed0b6615482d898f70ffc25784d498ef015c00d4c6f80ae01641d24b1d963a320c1698c768d4b016c3524b2783be0e8258fcb1f19c22cc416a8c86963f2c7c16882d7164d2c7e58f82d318f524de1d783ab126d0c9e0428091064d30e62c283fd0b4530c60438097064d3056079818503611ca60c287288d3712cc34d4c0986060c242f34c0583aa049a52fca5f028204d45414bfb83aa03540924bf3813e0b125e3c30d05992f1607f84d50c4a0d6a592c37b06ee076c093473b964a1dac39d46818c4a188c3404bb7823e08640bd8bad862209825d3c79f0a7505f60be81ad039e037a018c4e300612db62248468964b0ce434d47a182761e82395c72b06e92c6e5638d1b0856348222bc4bb030a115c57fcd270a75115e29a853708ae06146f94aeb8aca06060c08536945b370c5138a2c95ab289c17e4ac387b2289a529c3af1dad293e6898c9305a233b2523c37b01b2) (ReplayFast.packedGroup 6 0x1b0c3ac46bf8bea0c8435f8cac84ef025c04a83c1007600e401b82770f163b443d584310f4e2eaa3d5c039006e00d455a836914f11e2e01d8039006e00d47a7836706ca29dc2188b9884ef025c04a83c1154a00e401a87ab15fa1de41c3827708c61e2c11f8c3095fb025c0438039006a0a7c150823b06592a9604c8097007600d430285c7154a3d3c3d685f51b362bf42158514954b026404385c7093635a253dc27115490a161428a7b02722a527a7c039006e2e7e1b38365173d3b4601c80371cef3d3c65c4e738f4e2eac1b28b989c9317c43044d778e86188408b4d618bce002a697c4e317ad33c67b38bae99bf15ec2df85928f2f2bdc3cb8d8c96ab17942f5830f1c912cae1868d769037100440d4b0d8a3618d4697499f9aea35842e98cf08ca7149c5aa41a199be39da0cbc1970ca5067602b8b2a832f06740d0819716191ee63dc8e73133d0a261448ed09edf10a46c44f6d98ce0f2c69c4f6b8b620e7c1de4c339a2a0f1c6194f69811e07d41df475d8c7214043ae8625009d1dae190831f10e5181e6dd84d48a5b36a43038daa809f14b43b54031809e00c27b3cf6709c613746a94f679aaa137c6b64f6586720de27b1c3c707962e927b0c6271ebf12ec25c801a9ebb053c0668eab024d298e13e8a62984b31ac62885b518493d6e0f6809f1dc13d662c18b069eaf04ec09a8a6c9eab2d2c0a08a789ea70af41764f5184720d7a571c05915c5285e50083f9142d39ce2ae89969aff16242c58be299ef361c67b85d31afd37ae7398dea9e9f0da45d94f4d896613fa7a5c3bb127a0a9a532c625095e12c479180c48a5f14bc53284d09e93136c26e8baa9e8f39ec236460380da180a037c06f159139362e0857b1c99357615d858b1ab93bfe1a28efe9e8b0e0c4734f439bfa1412785c5171e151aae1c487ee84531aac1144f41941a006c2c5869c9e7337f40cf4d99877e3662748c017020d39ce262875c9c9f3c3418889a49c1f02445068e0e91370eac44d4e21845a006a707c6391c9e2b02449c545112538162c18b158b9e398a474c28f162a0ba2464c323064a1cd23fbc7f71192078c4354827904e23a41c48808904f0e2c1c3882685f713bc01f82fa872f0eac1cb4d778c3e189476d4b798c522de2613c62b184d2e3e2248e909517074c0fd4a478a3639424d7c14f1c091ae61088e2083ab053c707419383aa064a32ac5cf0ca902de05b8e7288ef18e435c403188ee00c24d5c345148d19e620e867908d9269630e8a8a9327264c5c7842f084e2b824c9cd891aee10d457248998c36188c4944265862209923fbc1eb0fed1be64d585450a7a15244c989a5113212b44d785c50bea18a43a28b050aa20eac37c4edd8bea2c125cec6350c8525ee0f5857684d717d41358b6a81b303641ea84d08df304544bd44e58c56128427286f917393b362568f309d273b741d6839e8d4711241fe846e806700cc76686a296f315fc2fc85b88b870c6c2e140d781ae0d2a291c5f30a452c1e2f585e5061e1812582c2530c1114562fa8b788a271454289884f0a1e287a028c0511d25017602e8b05160d3a8e75180649e6f140406687188d9318d43644f358bea2cb447f85b8843b0b0c10e4f2f899a38540824eed86f20dec1888eec9e5b075c1e0473b86721cea720c3a70aa23662641ce41141a320a795c3370e653c76259811698ff31fc20b46579dfa105a309c5790c26195c2f34ba19de618840b84b8d87563a92561c3c7152909de13b8f1c85af00ec561418d831a06440ec853480bb01745828b8d05ae2e820dcc015020504de0dc81369a5334a474186949777021404781f88bf7034c5dd45d78bae17ec1ca4f29819208fc2d44f25819e063a494c065084109fe2e2892884ef09dc13f49298b8e24a278ec27f04ea09b45584f1980320b14165830f111113de2c58ef2808b13dc0224a73802a090a2e1c5c90bea29cc2e14f17944e0d725a7c33902f6048400d4b3386720862594c01702010b4e1698b3316420b445944a7194e22d3c0a08a8094e304d409d8a708c0f181c6994a3f947e156c52645b1868216c2788c09f0bce1172787cf0f171204ec54f4f0f828e04e45424f0d8c3a18941bc45bb882616ea5bcc5bf0af62de236cc0390db11cde0618de08293052439b4f0b8956397a784c51902e91b761a086dc9b970fb421d8c568f3f0fb46e54411843e104236ec1150dba2c9c3cf4f0783be15ba782c0f31a1d3c0615e85ea9def006c2c582c31de711342f54ce3810e0e3406086a508d931f62348a5f88de02dc73d482d8c46186c1bb414594be04f40a5814485ab0ebc41642d385a6338c16a8c8a85a70b5c1698c7c9de317f430284890bd53bbe02a8cce8db3082c76a449788fa118424b46af86061b62335c6af0cd53bb671f82609da33b4404580489dd70f942f24ee98b0616a2771c4831dc3030c24d4edd8622099a76dc4a905993b6604e80890935010605680409daf026c130428d81760a3276ace0300353b4e1cd8a409da3082c14482609d9f02e40244ec981120cba763c067036531d62688e2705ed2e3e6c0842b15e52e1e0818e3697030eac47b4b09875627ba4dcc3af075626e24ddc3af075626ea2ffc5ff04c91cde39b8a9d02762e1a39bc14b0e6d2c1658282d505a22c22582cb0505a62e3a2ffc5ff05452b06506817a850b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da2461c53d0a92230a4f4c62505be2832466c8cd14b127164e2854513b5270671987db06bd22be34188af18b20aa44f948af915e0aa44f4853d13d511664e0854508b128264758a2e915f282451944d5941a13523d4c8af17251da63b485490f513e362f98c269f17290c2a488be9eeb219c2a487f2919b15244664901920a24342a3890095cb26a42a2899089ab28b400a8632807703fc01d8ae509a90cc617383309b6b04a470384b109a11c463888e2a918f2d240ed81668f1f1e3c31348b9917215142a688c6917328c42a488b8914b14f4455453993b6152445242c182d203340b341d783ae36d20bfcbcb196d0286544808302fe0b0405040518ba601420c4c1891e4614e43128b269e47062429d45ff8bfe0a825a8c6211eea032251fca3f1423155c5a849ff93fe3c8c5084d2b85ee0d6a4c1cd2b131a152c4c149bf9f1626fc2a589c293bf3b0c11786729393277c2a289c89f17151c2a289bc9f132bac259872919f13e0645a8f2d06ba17ec79b4f2d8c4a0cfc38c4ec3941a0d6260cc1df03b613f2339ca0d0ce60d6a45bc8b70a92153c4df489f9832270c2a4889e9c1f0cec6fa8e0f1e5a3842707c33b1bea02041cf48b7913a151c45146b5916e383c51741ad9f023b0c4864067830628a40d883a5035a037c03386b507dd3e1e1288d6295cb08dc3ce465387fe194a415c3ff067a38ca3b3c82b0ece2b927c2c519095619ec7c1cba51e111cc65068e3306b5159625585350a763bdc2b2873093cb27d42a389e49f0315342a2887c9833153460c4f7f85e2038c1514f7d841609825f4c08d06591a0e5f4868286130c241504f798a563de27bdc7c90205223e449888f0a922632626c6231dd9284e25b85aa8cff313471e867e94032804509854b146108c6118801a9c7b154471e4e5f8b46206c30d86230c423bb406681270136076c72f4f7984c20c141754f77924a15144884f7581ea13524cec58313393dce0908eec9cbf161c130882c9b7b046c1db83748b5718e46de42ad88020ab472f410f8b560ff40874d379a6e0f146b64f7181de1e927b3c1651d9e058a7b0c58717493d7e2c28dea9e9f023404e81f8902f38743e4405f8fe6211c02f8816945714f42a28a2a940315142a38a00970f2e1c7a5ce1d13393d060058589009d3ca62558504996f32dc5254f238a9628ba575c4b315d5086e10d85e89e2f373c0b34e65895a3992482c5450a962412382c70511c9121e04484869def12b43134ef5876a0edc0504eef8f3a134426783fb17493b9e64185348f170d043c583a09dab09141754ed1822611a24f9c53f0a8a27ca738c4ad1e41224e2a688929c6703dc00d4da1868a36824ffc5470a8a27fa4d5c9ab1649388612c822f053d386e49e86269c1f22dc2a688c48f4f0ce471b87a706b131564a28c55037d37e619d83591c2238ac6f6c0cf020500d60c3833b006a04540ef82a69bbf114c2f24cb380da06ba656ccad00da32ca09bc021026d375e25482ca9b870a947794dbb8f3a13426bfc0fd1c6d33fe19183250141333e0458dde9977073c0954cb3840a134425886bf8d7e06c234cc69909ad0ba619782e8995b135c34c84d0994b386c2024be59946031a4abc06d12ad02d617582ef016a0cba057c29f015e0a723dacc050f69181e0eb8be4801b00343034ae3801a2b8a0cec00d03391d76006875c990700347af404f801a013a639c00d1afd194e0068652986300347a04be3801a38ca532c00d14c92eae0068e20919300344644ba5801a2f8a5c5c00d1c1d2dc60068f4a969f00346414b41801a3c5a57ec00d1e512bb60068b4e8bf700342fd4ad5801a3bba560c00d1ce12ad60068ed4954b003456040c9801a032239ac00d0e692a1e0068b708eaf00343ab4681801a1a0253bc00d15a928b60068dec88af003422b4a29801a333a352c00d0d49289e0068a2c8e77003439d4959801a2562506c00d144d26d600689b4927b003450647db801a3c8a3e3c00d1279043e006810e87df00341f747ad801a3b9a03dc00d00f501de00680768f57003477a47a7801a375a3d2c00d1b85028600680a08037003400d479d801a36ea3c5cc0506f11e262bc87428f0701b4177476587f61d923bfc2bd19663c023bcc48f1e3d1dc60068f5f0fb6006a3b2c00d080a05c40c58ef68eb3039c313471787121be2073c00d01cd1c460778633801a18ca361c00d045e3c8c2c48f608d830ae403686c107ba0f9c23746c1801a333c00d839b19fd04560068aed022a0ae47af46bf99c206ca0f9c1cd034607ca33dc3fb099d19ce0068a288b67005415c8ce087e702fc181832e8727033409342778afe2d02062ca87028e2e2a04cc67b1605025e09d8139154100ee07f803b0189025613e827518e5021e2158c4e8077189426a40399aea32ec2d98d58806f3d9c5d8403586760e4a006c717012e02541e0800d010e09dc04c86050ba20ebc1bf8385007200dc01a803b0eca1e741f9829b04721e2418f8ba506d232921f9c5d1052a22d43b88df90a9a1f1a01dc0390075021e0068097012a0f0413b80990b9e18141d7803907061e0c01dc5f50ce61dfa006c09704ee02640438039006a00342e78779065e1eb430286be801b1b0c1f98099010e00ec01a800d0d82101c24d899287e7146c1f987a48d8300dc01a851d0e22059407e86c08d87) (ReplayFast.packedGroup 6 0x17044dc463f87763eac36882d4822337f40888715013e086a0dac49303ee1c8416a8d45166e29c402f419196e213cc60c404d826e08bc3988589002e1e7411e804d03220cec31381b51cc202242438771031d06d600b85890f3a06d42298f230ee215bc24785e4836b005c09481f70ace063c04d809d036a3b641628c4110ae3a4c21185ff0c7e30347d18af5179e2c2c6994191847a08bc0c88e61011616247d641918fea005c09481f703220b7c39080750fd11fd600b8c1283230eec00b81290b12087c0fb83571f66189c0c8856718820b5442b8bf9187e1fcc3e5819b0fe931062b38f0f02922f2c31f809697e705242b2c2d5165d013609b822f0e6216243ce804d067630ba162c09b01120cb20c7c18f054d06665fd8adf07410136398801703ee2fcc1ad82df0c3e01d402685650fd21c84730808b01120234162856d033115962c484530ac91fa616a83bb03ee06442af87f10a8e1fa2026c73106b6005c3ce804d1a2e0b5c27884d297e71cc42c4879d06ae30ba09bc35f026e04225d9cad90856354a597c56710ae35b2415c32d165d04de1ac835f026e20ac774413786b20cf43118137011637d47d64b3b987604e47b145ed976604e462041998c46187c79483e10c0a17b209bc35906be03446fa833d1c663ecc0c883bb03ee09a47308e7b17e60b547da8e070ace215c5fc8b3b15b632545d88c3f033204dc29e87ee9f6b0d7c1ac861f0c4a034428b871905ae1b825f9c35f06b20cf47198fb51cc20d641af8df5067a38cc7d981f71c0e159c0a48f0f1796190404b449588462fcc24a4fb586b2188c30f86251bea3ed41f08b549f6b0d6430f85171e593ece2298e649f63188c6f18a0c9f5f2e3c753801a9f5b0b147784c1388a6388a5becc13027a2df276ec6291db93ea6754804e9c9716247d28df30c09378e22585ea974f2e9c29b4d1b8a8a214a65bc8670b7e21a25e5ccb7147e16fc5e54cb7947e16fc65b4c7188860faa227c443089e107a409c8150a7a204a5dcc0650a0119ce76182330ce529665da88548cbf276c4fa8a590cbe256a538c3f707f229c442043f5946e0fd450c49fd87ee0fe44fe46d197721b42636cc6d08d92aae555827d04ea31c257bc4c51bfa392c27f4ae195c2141221cc76708720182555caab04da2aea570c15109f52b1e72d8dcd024919ae22d82710cd5116e6988ac7086a346a20fc41f002e116a21cc4cd1bc510ce57b8fa9087210cc5704fab9a8a2b5c2158d508d631ac45834ec78c5a3e5a57bcfa91b0610d457b4e4b813a106263bcc7701fe3b1a5d1c40b1c963ccc07f8dba80d301a424d422b9db2124c00b84490456110c1de8ba29f53360457984371b493196632813917a932fe02d83db0e6130362b388571b45125620e8494979b016c22584d4861f102c20383db1112005c2c485eb061e0b140818e2a892b12542f6407989263b8c444403199a634c45798bcd1b1230346d182f500f200c2335cabb086a32fa137c66b04dd2afe1368abe9de33bc42f34fa7861e0b127d2c5e70bd2016c0734fa3957610bc6614abd957a09c413a8ac8957b2af41408ca886e70dcc1b48365175d0dce1b98cb4818b12541f54097812e03127d0c8990cc6168a7cfc47f1dc13a7e74f8b1e98db1a941ed8237080d1e5e140827d04ea31b23b3c7670f2d2ee609d8bb908562ef27cec5c50b8e28d42a28a569f2f17cc5824ec787f63e5a695c4010925348e2498992992f188c1f54b178b8a21b20fec1fd06b528ce3e58a388df728cc28886fa94672c5c51948c1802e040a0e4c207099a072213fc5c904fd1f3e064893d0d39153e3e7840116a115062a385410a9e230263dc87b0a7e21e257fc4ad15fe0f6c29d48ab8a8615044554b4190fa150c48e4afd86822e3c49e4a1584a21e0c1818eda9407061400d493b878a182a49cc9390a8a24ea451c8a30a86274a0b6ca030a96151450a400d880205b400646758cea08fc5a080ef15fa0ff47614b41847e0d745a08623192d2d0611f86751681292e0168d2a8a3307c476341e58a320792126c57f0bf20932504ca0911d614fc52549e19452348c00d47b787721eda462ca4b0a862312499c92f0a8a24ca002ce81000a0bc24bbc54713c125ce4b9854512ed072633a81c918f628327cdc34705720e9475e8f249f3330e43d2810e9f2f28341ad4aff895a2bfc5344f958a9215344274f9393d20d6a001cd3500051e7e3cf807e9cdb16840df4e0984a20fcc3c14d35978a31dc1ff8a2697870bbc5e182f09a47060c3038b7099c706fc3528944800701fc07f80029407280c2a38a32902f205c08149ef92961e8c4f74305860a099a63ac79d05721af201dc23d007522a617582f1075a3822452c8a511512cae18f8960951715ec69149b588420f8c267471186761c4208ac66f0229032e31480ca807726d463b803a94c700845314a6598ee299252ac0c115150e661cc8b2a85bf12bc16f468180d2338a23bc01708ed09ae52a8680819717241354033819600ca5f6cd3518e91dd652a877495fb19d457e475794aa1d5a13bc62f04ed289e5138ec28fe72fb43f981eb118926d663b89b480d701ac7364add9aae2b742158d4a9f1f0bc47c782ee9f231e0c1288f8f86460b327b4c32305391026701840898b30fe41fb884097270fe41fb89e08f3f1e7c5e249f38122)) (q (ReplayFast.packedGroup 6 0x38a168c2d106260c22168c60517d217fa05dc0bb00123a7407c805b13be005c24486050bfa022c22980730d7d02ee05d82390912140c45440bb8012016c4ef83db178a12241dd80bb0a3e1814281808b013607ec0cd40bb8bba002402d89df01760b4219ec993052e134a168c3db067d02ee004805b13be187c05d8f2d07b62f141dd85130926063e4c984d31df60cf205dc0bb0012016c4ef84890c0a17f404d84531d3102ee004805b13be0f6c5e2851f0c3e002402d89df07ce005c2828bfb01760494044868e831b2be42178d8e8013143c168818d03ea00243888dc709aa155400b833b031e12e429a856f013e123c4448e0e8aab0634004850f03ea1c446e3809b013a383c2c48b0689ab06340fa80090e220b446e3863509a9143e168818d03ea002438880171b8e0cec5e684491c1e026c0c744d586761aa47018c7c89a7135465e84d289ab13546d244d389a6360a26acf6f1b01134e2138d8c867f18d430b433d8532217a166c2fb059a022c04d809f00e22d1a182cc430796345217dce8905d50bce1d583af13650636004818d05a222cc5c78ea709a90b5e1518305053d0b460c688a6839317ac7d385e4836b1a945aa418d801205be07e835b0c4a2cfa0a5cc651796318c09c8bd2827b15143f5413798d20f2c69d405f83ee1fcc02f8b18821310a46a240e390761f2c41c40bb839e2b1a02ec57b0b2639341fc8b93075226f2018c031175e04ec56c4031827a052c53c4023819216a2004c1f7004602140fa89f31cc200c4004816f0126023c0fb856d00ba01e478783ab0aaa1ec202ec7630a7a1d7a018c16f00aa015c39082d50abe1d4a011c02304723d4408480231ba608e4312833b067a3d440188e3300ba19ec45483231d0a0b34177405d80463d446e9833d1c6608e419d819107760cfc0fb84cd0a2e04a402e863f07c239942b3850f0392145c6e9833b03ee0cfc0948641026d01766e982390c4a188c18788a8809b15245054023806201346fc804d0062038c02e835f06b6187c01182970c85008e506833f0c3e18941dd81f70c860a54011885f0a263cb416b83e1031a31f403a82d0804707dc0a48bfb004614dc459405d80ba398405d8109052e0eec0fb86430c6a066e289885e80bb0eec0fb805d02920b5432a85fd020638743e486350a2630f46b885f30fed038e026803103360d7c1ad833f036a398407180bd114e31b423841b5941a0cfc3118625045e06d47d788b285a30eec0fb82d50abe070e3f585450fe106d632a851f0776102c03a81b50c6a0bea0cdc04d00621954081851f0c6a38747bd405d837207f420c835700b90136018804d067637d47158e0f045e08f407b8e330136027c3ce818f033619ec1498be5156a18d42b7419b833618f4354419b818e145c2b7404d80620134117823d0f3a1cc400b81c31cc20a5c14480bd0112049452584d305e6023404483bb03ee190c31a848708462e9c28783bb05a2226c4dd86d1184a066c5be44d3838639840448a4b009a08bc3988031017a0a2414b879d047a005c044812505e602341dd81f70a2e121c2118ba709a6143e16a8a7089a70eec16889bb0da20f1c61242d18bda2f2c3fa41c3809a08bc39880170f3a07dc0e182d106b60b7c26982050c3e01d43f483d90e421c6409442d1802e08bc3ce83bb03ee0d5c168814905aa191431a84cf0d4a0fec732856710ae124c6b342d1802e04a431a8065179d070e026822f0e62005c3ce81f705a2070c16f872100ea1fa40e586a51c45070e31e84cd009a0d5c11782d10e620eec0fb8517038601e403286a90c7e399476c8f1510ae2b6c6a4842b1aa9070e44d85430a921aa473281c285a31cc400b8517025101361dd803103ee0d7c1ac86850c4a187c19e89c11bae013432282d11cc2038c05e80bb0112049426783d90e322cec49b8b1f0a1e2192168c2d10291191616a83bb099e1a941fd83d91cca124c38c856714e10b4620c805d81360224415404d86b200c4342804d1cc2022409280e30c4a187c6eb8089005a02ec05e83bb03ee0bcc0448517090e2e9c02e8b3b1026215c3228cee80bb0eec0fb82d5126e26ec02e81390bea30cc61482d1183929c642b8d668feb2ec409c8c3e809b0d6419e8685009a270217dc2fb09e2107c1f5404d86be0d6402684cd067a07dc3fa829b04ce145c045809f0936108c31f47f58c4a0134266862303ee0c3c31f8517084615d604f8be8861f124c7cf8c711dc1013628b8e06806300c411c8f51009a042209bc3bb012e1b4403cc079028e04e453c407996fe04ec549404d8062374c19d8625067a3d4439887f50472187c0c883bb067e188c0fb804d026e04a42b381490c860b5442b88a9165e01e414785750cda20da0c8ce6101c602ec17841379e6e0f84057c41b160d01360188dd3047219040578f7f067a0c8c1334031826e2bd459b835b009a040c06980cf02e2005c0fe823d045e0c3c0fb8a7116160a9c1d08e93011202745938ed9058a3a540c88e611bfa144c0a480309617040c06780d3002e07dc1dd8111179e144c5858dc917e52f3e31a8f3694e3040c06980cf02e2005c28f863514e204442828dd51c0239ec2384b378676283478c8fb09617144c11e822f061e08f44c98e61052e121c6d18da50c86301c5e54af5809a229a538c2a7013a2c9c7a146d19376) (ReplayFast.packedGroup 6 0xb1e04d82c71d790f3e2268b0686c72fec15381db074102060408356821b15f40864357873e3af41e0433f899a0cfa099c0c3004e04cc196414186ae2b7209fc13f14da051c5ad413f828204fc549435786ae2b442188d4086af10dc2148ad2845308a4332433f9182101a09cc1cf01b104d609a813f02722d2a09acb5b026a2dfa187c6a900350c26187830917650cc634a875b10e10c3e6a08ad1085e351a184c435084e2b4a182cc3707963432155c3af075626c2057c111015e162424a419b9e9e2dd20c8cbef08dd052e1dd85648213039c28180591f4902be38a811107ca02ba050c0651be612f202ec3c5078e2a44616842b1855007e7ab8f548013002400f81f513be0cec6e9800b00ba37d411e822f05fa38ac60580a102120aac749819105a2159c44481990742066c0d1851302950b460c384b908a614ea155c109003e002419d82fd1816147a0cdc56710ae19b4418854b105d064634b80271791042600f833b001207d44ef80b19ba6002c2c480b08143007c004833b1ba6002c0fa89df00ba22242c48e2b05fa37d411e8c0b052a0a5c20584930162147c28980a10176038e21189928177027c5ef40b1896a30ba050c3a10346217a02ec009003e0cec6e982fd00ba155473082d080bb002400f833b1ba6002c71581f50aaa02c41d080a100ba069c241868681633c9c18a8bde80bb002400f8c0b1bea08f42058555052a07d44ef833b1ba6002c2c48e2b05fa0e841cf80a103461784246833f1992066a00fc009003e157a029c0b11ae5007e05d800900ba222400f8c3900a631dc08481c907763e746ba405381760174004801f01c60eec61c8019111206445e28f1900a62f1444483bb055604a41fc85c71a950aae1dd85c71ae9038e0048bc501760174444801f1872038a115c57b0b6e0d8c2ca418f8f820712071c9b905e60fe436881c91b0d007e02e8009003202ec44481911e320eec1fa801f18ee0ff402980bb00ba2224004801f18ee0fb41fa85bd07760724071822b031e22d2115c51f0a2635c20e4c1290a8a17cc68e40e387da16f4071818f843e129c2cc40e38c6a0f6400980190c823e0200fc009178a0fd402e8019017622240c88f190776195400f80538cbe15144f68a370722252200fc0e307c600240e480bb00ba222400c8191178a0fd478c845f079e0eec0c78d4d19ce350c2e9847500a61bb43778e8b1d96007c1e88535115d007e134841b0c6a01941158295052e0d5c6858ad116d202b400f422b991e0aac6858ee11a89063e07183e30012072405d805d11122f141fa801903223c640c783d10a6a0fe41dd8129115e33ca0c7c3f501c602ec02e8009083622245e283bb07f204a41f183e51ad60c3c5ba8304825317cc5af40e3877600245e2801900ba02ec444819107ea3c6432a85bd002e063c227835905fa087c14a8297051604a4184822b1f563b64743812500f2038c763886e861335346a08ce71a86342c65785d30b6a2caa094c1290a3e144c184422b999215e42ca87090e4a1c1c36983f914663924198418f801201745e283f507760f9c224822b031e18d42988faa831f0eec0048bc51f560a5c45a851f0a26063a298c0170026006400482970b023e021fac00900ba0fd463b810887eb00245e28108832308e47c8410985e61514762405d82120f941ec85310b3a00245e281c907c6006405d85df00ba06441dd82cb1f3a352c6ba899f07ea0fe45af405d8da20172298c009017604240e483d9178a3bac32a85bd07c6103402e8a0102da15fc328850f91fe2cb202ec9b9137601743838dbf0dd205b433f89fa883f16bc2d68cb08663271c4f78a3282131954004841f0a6204241ee8017081603fc03f8f511a1e38b45a1850f036602c40398331011617fa084c531083e177c00c80bb00122f142278dd306b20b2c11e8493077604244dc82f30da20fe467b816c8a63002432a85310c822e8a298c493083e113c1ac8641052e264a227c625192d107e32a800907b62f1400c841f089e064611c8e9d03220b5a227c493077604243b389b905e626ec36883f91af6104c43284d3016227ec6f281b3035e18f42988de70d21107e249800907b62f142ef85dd1ba608e47a88e9d0c3e064420f851f1325107e24983e707b6107c2278aeb1f121064464829b11d206a431f45dd892600241ed8bc507ce177c00c83bb059619042f58fab052e22d42ee818e8bd700245e2893713260a6414b80b10bba2c7a2efc0bb0b12179400483db178a114c4fd41099ad204246a845dd86be22d45e785128b03002414b88b51cc2147c0448e0119f102ee00480bb0abf277c1f5cbdb141d02ee05d80090bfa0f940e4848d160d0f8630f8b548393016c1f089de81770fac05d80090bfa19542af8c77080e006400b83df039208e46718ee304a1157e6e28c5713be13562c48f191bc50fae05d800900b6277c22585fc8177195405d800909aa0bf407c86250c462d0c20583eb0b0229da26ac655017600242fe855f1ba608e426a807f0815157e2aa8655017600242af840b1c3e01cc07f8a651c5a343c28781b28abf155473084930176002419f89928aab022c04686048a1f1f0467081c50a690cfe2fe8bc50a3e13541ac835b045e03cc2818ea9067e277a281c5fd01ce177c0488e4a89ab189431183eb1d52277a184c3730062))) (q (q (ReplayFast.packedGroup 6 0x6243bc42c3858628a21b5c27106d5178e6ab85b51971178615e835685870b0c3ab45dd895a1d9470b45b7914615242db40af9682152405745438bba14f42a188868bbb25542a488848b6f14f445045ab84b208622cec29b18020dda2c5c57b0dce1c0c5c8836c843b162c10e45818a822292298c0090095141600b8a1289df00245a944cd8a7a22aa25ec4af0cf5129e2008e5e806b07d401a449981d23c8224ac0590d8112463378770891b027c7ac4485851623a222bc2bd1de110e62fa86088817186c6d080c888131a9477340279482009a05ac0b51ef10fa6312804e87c3189c7b084d0867f062c57f433d84b208720a0c61b0c460ddc187811902810c3e3108c4c85d316a47bc882c858f15ac2d442878cc63404248423d87fe08f211cc4ad047109763e48106847b03d43e74175895605d459485ab020108e65f68ba683bb077453440678f8e25643ce801b099a019a117c865082626ea10bc3db026107f60e7812c83bf11342468742835717d449d8498816b14ac12e80b4834f046c075419f80aa02140d5417b91b2151446a4161801231fa0a9c37b02a238da0a0c21701920244130413780aa0214589411180b20154042809105d103a60048f3081bf03bc00d40d3830a3c1202fc05f0909000e00480028163380c62b40af8a7a21ea02fc53d0a8e240a02ecc7b0a861534485403b91862312004c05f015e0fac4ef8009067602c2004c0af0076017c1f589df003238b431a865500120ce420b805d16b20a2c2db804f00ca0ddc5bd8a411bc1017602f8635015e00ec00480e90caa105c1f589df1c720ce400b8e2d01be044c06985eb04b60a1c2db80651db23a1c1df805d0281034e32a805f0c6a02bc71680090672105c0898e3901be0a2c14a837b06ee048c2788a41077e07ec04f849b010d02be02f8635015e07d419d8df51c5608bc2fd800901a61c4428d84bc81a702bc02f8635067607d46fa822f1c5617ec31380d31ba6195401d8111102e37b414583a50c86178c19f8c7c815f017c00484a7015e2ccc0778152815f002419c84a701a6017c31a811104b603a432a8103096e02bc7a540d380be00ec28b84ab01ee19ec2ed8632810f2c6c1e5808680ff22e42f888ba80bf017c00483391a4e18dc71c8e37082e03cc03f405f8caa00ec00480e9067218dc25380d3026e03bc0b0864302ba044c710805e82c3058431b833901d2195401d841706ee08bc4f98a2d02261aa463e41378012129c2ff80d38c6e0ce4074803b01ee03f45928259082e0a2c32184cd00bd033664184490a7614d43ee81a71e2a11b2057c1b90c72040c0668379077e077c057819e80bf31f46e2830e8077017c01d81f5067637d47158c0b13be374c17e822f01e600247a080d28077017c00483390fbe38e471b8d27082e03cc11780d300762e8c5078493009e277c1f2833c8077017c00480e9067238e471b8d27082e03cc11780d3007618dc06f813708ae12cc34d86ad0a6a0fa432084ef0bd636740bd41378012017c69389fa81bf0a242ee8e6081a718dc03fc649164900ee02f803b0012037c19c8e37082e03cc1178fa9141e039a01dc05f0076002407487df1c7238dc20b80f3045e14c4073840b0926147c24a833c8077017c03f80ff178a299401d822f04720d6c65f85e107c1017e06981f5067637d47158dd3045e08f402f8c83001210e431c804f026e38442c680650c0a37b428d8e52826f034c19d80091bea07d41178439009e18e402f86c303160e942f18f1a80bf034c715833b1ba637d411781f5058e017c0048fa90b121cc4453405f81a60cec71580090c6e017c6fa822f1ba60b1c0fa87110a0a124c032823d08120cf4249815d02a20dec145876680bf034c6fa8e2b045e0cec6e982c70a0a00242b3863700ea08f410f81fd022207dc1448287051604dc5e58f0f196e017c2818d1a8a0b07d407b879d01ce3244004448f8c5618a4524415384b2096c2ce40d38872002432a80d302a6034c00486550c0a2e1c21c411180120ce40fe837a81a7129c3028009087218e419c80e901be23042478581020607f412d80d302f634fc08885048c0b10e400483390caa1a7413d86e0887310e400486550c6e129c19c840b0bfe03bc249848f045e181432182970142264a302c48f045e002425384390bfe124c077865508160ce431b815d02a20dec14580a10ecd17fe2ff84168873002431b84a7067203dc07e8b2504b2123c144828b0142124c21c45ff8c6e0ce40fe837b0516147c5ac45ed9f5a027c35845eb85420b14760872a8bc318842c486588bbf380c44045dd94820dda2dbc6ad1da1054e0a9841682c30a2c20b4153845e054c599811f04b60a240bc81611e96167631c833902a6047c4f98d3f009e17ec00d83e50a09160611783390c723ea41bd83770b1204844f987da826f04dc04b885681bf0ce40a98b33023e16044f9825b002e03bc25b80df0e222efa2b2c25b0ac9160619c8153166627cc12c80e7009d15965df8d3f0a6d157e7d2805901ce377c00d4531811e27cc75481271abd140e3e58a8f06d512f60328e52894f38dc004448f882e0022246cb070aaa120c7a34475891e2c1a229c54b13d5113e40a85490fc510fe152816b1741106e6518e6687eb12cc73e43e78e2a031c262843f07a10b1e66682c71e49021e54d80871891) (ReplayFast.packedGroup 6 0x117e1c485fe84a7095c12984398012026420dc439083511060d588588873110421c444b8b820e240d5899688830e243dc81bc8873215c0de441b845614f443183891345095e04c80090a3e0c041fb8257071206ac4c44257909e095c42543f795ca0e244294253813218dc004858f022e077e0b885c103be0a3c72641df8b82077c1c481ab12fd077e2e081ab108505c6115854703bd045e25681d9022e05c43118487180a37841bc85dd1c6908ae36f89a883bf261c1c48848838f112c62b409981320214049849b00b60154009858f038e101c23581df0f86152c3dd41df8a8a151c3d941c78132176c3db40c584a61f3204cc1c703be031404c83f90a360c041f6800907ee10e428d841b04550fde1fb8439883628c21fbc3f7083717d431481bd1c822c1204cc1c703be031404c83f904ef171c13b8a31143e06ae54586fd0e061d3439381aa84ef0fb4115857b0a7a15242e38257116228740368c570d1a10ec51281290f2508ae2e388b9145601b462b868d087628e4094857d0f2502660e383f9018a077c00485c7013226345188947143e104c113862f0bea08aa04cc0090b8e0fdc12b89890132250a10dc2771c9101a6346821b00d2385a1fbc5c71296264451582271b721c9438486c70b2a165c6d985791b8628e204cc227013236e2127c019048d071e12781c70a360c04158854505e2148c52d41c7818a077c12783f7001215142e382f10a7e2b9445c8a45149a01b4250850908361c1c38686d30dea131c07081b1038e05ac1cb89f6883716642c98695043e15e452d82510e861134771894487ef002420d851b0602151429f83f70e0e1c246df87250356257452687cd09660cf40e4441b8012171c2a283f70e0e1c3c38486cb0e4a36fc0d58dbf0a7e151457288b9148a2574526822702e61f34250862b1b6627dc0e482a50756184c32e43f799be1664572822712b90fa620e867908dd093e0ef80c50b8e093c1788a30849f093c1c7851b0b8e14542918a2b147212cc19e43c38de63a0c66f438f8b8e14542918a23117228ac51c862b0ab601b4226874508da17bc76c8f151aed0ac608f832d0a360ac41f4833d823e0ac45808e530e2a0ada158c5891bd5093e00485c7049e26444978b6319bd093e2e385151736252a0efc0c5049e077c15881bd0aa21a4c4fd4277878609da178ccdf051f1c2439284388517146c6638b59051e0a4414582f11ca206a46ff424f818a093a180c5bd16b10ac60ef83f907ee27f44fc82578ab606f2127c515140108062aa825683bf163c1fb8a16818b077c24c841b018a136422f80f1067a09a41b0851d0c6e2ba425e8eef0b7a10845d5893d03fe09641bd83770236053c1d3829b19fe3b042398f9b057214841498ef7088a0bbc1f68579018e02dc2a885930e0e36fc1c78b85049e193c2528fa3060208043598e7f0dd60ac42208cfa894b334c18082010d6639fc37582b1088233f2062c4d918e6129425780c485f712a417d44a581e22e945d5893d1ab912660ef86070a3a134477781a7845a096463a81a687cf08b46ae421d895a31cc0ecc1170e863bcc0b8848703b22b8a0efc41b067a163c0ef83e70a3a18dc25e8eef127a09641bb837b02362ddc0a7821d0932384c108820d09960efc2618f1118f9087614d8cd91d82129410e86cc87cf0cf420d81df0012332c2a1831f0a3a2ba411384d70b7a08e61f68e5883bf1364004858f06c212b434d8afd07ce077c28e863715d23bbc2678e711dee12a42de81ff04b20fb42bc86610b26046c0a7870704720a6c6df86e9071e3364099846d0876002413485410baa093e2fe8c9f1f460634180824f0d6639fc1588c788a8315042eac5f30ba9150637c82270cad077e63981de8837163c19e851d04f601362a0804c84f712b420d829304f63242303c51d0b1e1a6459f4503895a2e9a19ec33d0b1e1a3c258c0fb0a3a2d0c7778cad045a0ae437f433d867a16f4574433d8d1e181c19e821f0d3a38a45a1861d0c4a12c438d83ed0db216644458707074e36fc356850312b91ab629e8bf48c0f1a3c19e821f01f62d0c30e86250962147438d8b5907da1b6414b8599111605a438783a703c21b941e641a784b21af444581a713490cf628e8b431dde188431282590d7a181c44580eb067a002a34ec0fb0d371474102468f8b1e1a1e38d8b431e661e722c0c2271069133640f8545104901362c084cd0099195e4b0895f0de6254a2d5c0090cad0cb61a185aa82e705cc005429f853e0a8c12d832d1bb239ba15dc2bb08d1110e22182ed08da2f1c24188888d0b01246ff467f9d02012405e8470857f18e428282bf096a006a332cb8b0cc919ee15c8c5a8cdf096c7b44665877e34fc04e8f388cbf368400d46599c860dea32ac089023624fa324c01104891916066801a8c7f0a6414b82508c0f03ec08d860706e9146607d851882f336f408d837502f2059a062c3fb1112112c0624633877e3c320e1cf950385185e00a834304b22c92302c06d19b60e0226ac2bb0f0511d6123820d16890b4616884d4856f11d42f241898896006a072c06d1c121e0c1288381035e0adc15d81ed019e0cbc072846c82e705cc31081888bff311c5b344919b8a315c225867288d31ca42484447897a256210dc09f088e086c223848308d117ae5ee83bc831311343a18aef030e)) (q (ReplayFast.packedGroup 6 0x247213bc53d0a8a242a0abc58f0132057c0348e37082e08cc6bf833902ad057e0af806901320b6c207841b05a6110413b8387130509de2e482d30b1e09dc1c386f907f2148a220c3871125103e04c81ad121a240429f891d121a163c13b85c707f2148c49342db85b6103a21ec3871995103e0af809908ad08962078224871f148c6e5879284ef01b40728e750d19077e1c3899083571e0c12883ed060607b40df415f8c6e057c04c806903be147428d81ab0a8a09fc5008277071d106e1c385fe8357151448485c703563dda207c387083509262078387087906861248387034110f61c5881c88370e2c411440f8ffe0e2446f4225900a0e2447241df8c6e02642c7845f0a8a152404c83e703be0894124c24911c1077e31b858f013201a428b841b03be12b40ee8117061e3bb46488343048a28521f3c4550fc20e2443a415f8c86163c0af43cd86da054422f436d867219647b242d385a624321b5c38713110b4e1c3898c8507147431b845e84ff172431485f50b161c9c305827906d509261c48800844b0e1c2a281a18716207a0abc6370ba210f41c941538c5218ac48d406980d2055c2c7815302bf02642e84153867218dc32185ab02a5055e03481a1079a009604c858f0c6e0d84012851b08bd0096194858f049200940ab815f070e24cc4c6831916ae321a0afc38713161434499415782be0892012c3290b1e09240ab8025044b163c12488e7121a236448b8225035a24042e383f9063e128431581730b3229fc47d87070bde17cc32e8789124d057e194858f049205ec2a28909063e156c20741578652163c12480250a8a244413f828f06d900962c785d1050614ac2e58c8b05022ac4740815702ba057c59082d3172a2d840128c1a844b159c19488d9122e247418f855d1911068604c83cd0b1e06842a2822504461102112c17b044a24ca1e6c06905b718dc04c858f0a3a117a0b8c33902e206e41ae8a73024f2c947218f7d06f2026c09341718672105c71b80f31dfa2c9209ec549027901a60b8844b00d212bc1c585c9064239643088c5907f21c9440887090d8e39a42ca8db304ae15e4152853d1de62132034c44b07ce05c404c858f079a243446c85c707f20c7c29f8a7f035a241448e85f3082e05cc49382db080e01a21e6c46b03d6171c0bd8db90e4a1cbc2a286c70dca169c5c083cc889702640b883e70896113c257c38b102a170c434444f8132112c69383390c6e0e2c2e5844f166a1c242ca853d0a9215e477b87ee8897349c0fb83290c6e163c225880710fa236450d8ecd015d112e69386370b1e02bc766844a894b0e2c1c3880e87cf02641f3849989320e2c1c384cc8933115c23583890a8a2382235c54510010f9e04c858f02e218dc23580990652163c12483e706420e2c1c38e19081f32242438de119090f9e04c858f08ae151c29e840f0712237c47283e7022e1be2207c58f081e1ffc08b880488d7145c22fc5d10c85115e22b838b070e209222bc8070712239a22ac38b070e1f92225c1f706523aec60b85490ed509fe2c7827e82e3087c22584170132163c0b881a1071207ac1c588d10b8e36e429e872f0e0a1b941e683a70d7611520dcc1b907270e4c5d68b4d16490e4e1bc83771dae0e4a225c099043e163c22584170341112e04c821f082e112a0c8c1910925112e2c785491105111e314862b1445110611388e08873163c0d0822304f209f411289310aae2b2a207c3e710190fde6448281155d0fd66408281154d0ed604a8aae84db09b43cb8a7b154509b613c826d04fa2aca0b8c5810ff208944074099813205c4007808f010a07ec2c8858f0126016c02a801300221adc24d83b5080e11ac45343b582e2024c04783b9087215b468b43458a1e2de2051c3410146050c1da834508ad0f9e2e38bb4868b060c07343318b7e3b7216fc3451b5d094e59482de83970694176417586860f9a0b8c25303960264004833102e2072422f84b30b8e117c24c83f70e2e15ec0de8e3d0f2505c631b80990012163c28b84ab0dc21414180817507da076c0b884050eb60f6438386891b7e15445b541db897a111c5f1893d04b212a41bb837b0f06076c0058a411d822182198c4410132002426185bf0132095c00484cd1f2a0cc41fc884f0fd60fd4314853d06823e5c207884c8883026428b86e106020fb4198c331051e148c43843f58b8e095c2be8f95109e20fc3f585f30a8e0cd41d5884114b2175c15283f484af21542a2886a839710e40e5825687f70e244474257895e095a0e5c1cb04a6026400483fb0882112c11543fb8c6e026430b80090b1e0a4c0ef83fb088e2bf42c68ef68883002404c86410b8e17f41c481eb0df217cc63587c116ea36b20eecc0503ba140a1fac21f044e1e0c40841cb813200240e5851f0602129412b41cb84a6026431b86170012171c0ef83f5051e337c1f680f50a82152422040f5839603d432245418b8e06ac3f643f590e208ac42e855b0c561c7a129c253013200242a0847707ea12661fc85c705e212621fac3f70af617d45cb838912fa06f41fa845e8a83094c04c800908ee130c2a0854387f214522a0c84f0a2a06f429e8c590aa23c7442644c39a3608aa23bc51709561414267870b1862039c23b83d9056e1a22129c253095f12fc04c80090a3e0c04252c49907f20bc224cc5450455) (ReplayFast.packedGroup 6 0x8ec03886370b9e2dcc0a986171cc637bc321866f0b0a1884797851f0f6a03246af817d00ce0efa08bc025032e18dc1158071004a045c0cf81e3095a1b740af4071834205c40138493047618dc2e78b731c0a185c73186430bfa29bc2c2851f064a01c400d8f8f0f160cfc77a8567050d0686013817102a718dc2e78b730c86100428f406f87a2107421083e30a6901a62a78d7880bf362c6d4404f889201a2013c027009e18dc012806f00fa017c10e80af02a6146c1124153815e0b4c0a984410b9a0e1c4cb8ae50c5e17d406283a70d7624d20a9cf77035a054c2e285f5018a0e9c1d586bb11f502be20d82da80bf0094013807d009e18dc28e81b500be10f41c3871b0802260202fc05f19ea02ba03ec07d134d01be013804f0c6e068429e806f0a0e142c0ef821b03ba089608f8b4f09661a447af85010ac60b1a0efc4d9036a26541c3891480df06840138329009e18dc037821b043a0c7c0ee851b023e34c478b86671e9907762a28549004e08940ee81de844b15142a48f7703bb18a40ee421d92660e1c0bd421b883609da037c53d004e0ca402786370a3a06d426c821b063e34c42498cab1b9e1004037421b91ae0e1c49842058a22142c1b58908836b12b414983ff127a0f82058c54505062c8c4c74027809e18dc0588b0d0b9e2ba43218507040a3e84653821b117228c4500895d0a7e0c7c52681b50bfa07240058a5b059627dc15483ab0722009c672421b8b8a18a42fa821b0a9a152c29f821d12a228ec50388bd018a06d41d5800b13e108762fa85c50826366c2fe82011a4a13942a8821d036a11a4453421d863e1a0a10dc5c5143e251c209831f1b3608046924205809e02c42e78ae9161a15142a4844703ba22e45008a2b129606d418f812900162c2442241dd8b8a17d476e86090e8a0e9c391855b16ba36fc45887730d76279a0ecc5ef0abd06d661c8583014e076425d82308163013c01280b10a360c0426c81a112b6295c31485f5018a1ad40da8a088343013c058851b09b20c0401288eb0a8a1a4c51a8551037502c601280b10342256c521862b0d6a282452b85f50b8a03140dac3a707561aec4fa41a1804a1514510862b0ab605fe51a813d8bea3be2058c04f0c6e009457485bd0162295c4ad8a43091e0c7c2fa860b018a1c9c1d383ab0e0627d42dd824b159902c6027803b804a152428e803b095a0a4c0588b430cc617f44668f8b1622232a01dc53d0a3a00ec2b38a3d14a21c6c0bf850b0826198c6c840b18a3a12b41028b43043a09ea027c025009e209c09e80b1093203d6370823d0e1502c60278457016215140d040b1804a013c4138457027a18dc29e8547044a0774256830f0c4e24f41a183ff01ea0922029c59b16a1013e09e821b0b9e329c02980b1036a002c14f80c90b46013c065831b892617f40e48a010b8a36b214fc017024212dc3328aa4816304f410d80530c6e173c2b840538c6e173c32180b116a21ae42008f2f00a60a7a10dc02504ae086c0128197027a18dc28b84ab08ee1b84282800b0bfa076c2028dd71c060f64280836f0a8e27944a087af1431086e012821b04af065c115c5450d9d086e012813d0c6e045c005815f03c7078c1c48b1683c70e2442d886d043621ba08bc025032e151c0cf81170387211c1c48984833f18340cb413d82e204f422b85cf16b2067c28b81c2836b173c6538583036a0d04027419f827a115c0b885cf16b2067c28f41c387f63e543f8419f845617d422b85cf03ee02c42c188990bfa17146358d9b082621640f188bc827b04f40c5c54907cd04f60b885cf031604f45ac418b82e2173c5ac851f033e0d040b88637016218842c184a30386062c06441b584ae12cc0da419f82e2173c5ac819f027b145c09e41b58b9e329c31b8583133a06d456242578b9e329c31b8583133a2b1455a80cb0bd9067e0b885cf16b2067c28f413d87f604f20cfc0b1033e070e665853d0a921aaa0cfc62103ba357c2b286608163173c5ac80b10b4505c60128171032f269c1c4886682e300942a4889507123dd20afc9ad12f20eac088c5c51db902561da8095157d041631b84ed06f1032e1fe893c816318dc26483ff1c3502667ae837480d312e45b68f150a69009601280690132163c19c809100b218dc75a81370b560dda012c02500d202c40ab80cb0b1e026432481111d4e04120abc0930122023c02d80570a363c7c7578d98804b032c2c7809900d219240588091010a0cbc088873f0c320092082c08f012615a42c78013080e02140248649064e10e41fa83f70cd20fe43de40cb813201a41dc8d21087a0ee405740b180d2004404c858f0162105c2778242816302c42c7809900d219240428e5d011e01540078057019604140fd819f08aa065c13e8740819702c40348093011e02642c783b9044a15b43248091010a016c02a805902220cbc25286190ab20c6c58e8529191102c603480990eee0e243aa407f867205c471b83930466105a034c15702be01a420b821f1c6e0ce431b8099016238e43d380ef116606b425c875900fe0d5445d40b182ae057c03484170466087c19c86370132095c64180b1038619cc3548e030a6a315c2a880cb1401070e1c581c2816306b44808673089202c212bc8b313f60b6c1c585c90642184472c872507da1c24248859704ad0b6e13b890d0a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x16029802700fa00ec00280231a3e045c2d18bad0281008e00280530c6e190c28e807d004e00ec68f815302ee008c019803d060e0cbc520840b192100f60198023004e00ec03e80051a3e014c0a986370c86147470a81770926141c7d080431f0e167c6488a411c6a0124204846300e2214402f40338046009c01d807d000a347c02981530c6e190c28e8e1500861e644168375159a064c3458409056e0c6a011c027007601f40028d1f00a6054c31b86430a3a38540978043032a14ac1308bad140a02d427a86d90136027c64d83710ade10241de84930046171451f852c80472f446838c0f006635a2002c09500a6009c03e8043007618dc320800500460c1c19781ed0eda0234071402380a618dc01d8095004e01f40218641000a008c7408ecf00920bb476981ae804700ec31b8053004e01f40518043175a368401180e10caa00f40b4816701620dbc090403d8caa028c5d68637007a0b94075834107360dec35081b0807b1c6c33e80ca800b166c2d080b5000a368401e8307065e05e41df8519090e0d0408a85de807b0944175830d0caa0efc1a082b9016600f204ac053004e01f4021803b0c6e0254051810b01c2005c0578641013205a40b380cd02360b8417380b1035e124c0aa8f6a81333a0414480990365033631b803b00a6009c03e80a30086038438d816902ce046c05880cd019505c61e5845a819b01f401380430c6e028c01d805301c205a40b3811b0162124c1b88929132502c60368c57019a06bc2d886a8815f005c085871b0c6e3b3c32080af06ea2b3435080b10926032c17386bf02ab01bc4c940cb8926032c335817081972af448040b1802e01b43518956815f028c130809f08462dd44c9409580fa18dc0298027008600ec2cd85a10cc602d400287bf11160dd41bb8b430686032c24980950c821a940578aab02e102be31b80b506ee0d0c1ba811b11162d0c566885f1c1604c45e189d9174e02ba04ac49302362d0c05a81f102aa02c40b8826d1c160cbc1f9809f18120bbc2b786fb034a14dc04a8a3f0be206320b8c20505a6142448b40b183e22d0c05a8901157a0cbc1f9809f05de15bc0d28537012a0e1c3dc4071825e0d84169892511f6245c03888e680a700ec22b863700fa014c32185470492129c28f4053807618dc013807d0086126402980b10b420ffc05a893d135502c60518641150d01f601d802500fa02c4413415f8512290446e40b387fe0382021c0b3004e010c01d815f024718e41a18235016a1f4c1bd837705720acc09183be82bf02cc1a18027008608d42c3803b0c6e02d43e989ab06f60ddc15c82b31ab5045e2d18585022d04a608f851b1ecd04864948d22816704840218129114e00ec0218121016619040a9c63718720382059c63702a604a40708e911ece19fc08d816903f20304059847081c324f4070415387fa032c07041298f3a147459f84cf07fe2e92090c03b0316115a063c6210b0a031a08ccd030145045e2d1861b0cbd042e05182e8820f347c00d40e1803604646d08bad06f1031e31c893d1ee6006a051c587046a16a203dcdf105f5010e012803b0c6e209c2e886430a3a1ad201dc03b00862c34013803b008601ec31c85cf16e6398c32185850a2e100a03dc0270076010c11d806b0b9e028c0878c3902420a7c55283b71dea07ec03186051165010e03d80270076031c08f851b16b2010c14580e103de07c4083833d1ca62c0438a848b0e6a23243898f1f04b6069446e839905d9041e727863281c30cb408f8dff02c60a6414b82910bf60bac10c88dd067a0e62021c4d90a3614140708f4f129e074c0fc8043020e291a063c025038600942a3819680f7009c01d80a3018e0cb428d8b590a0a0ac403d806d051618fc7c784851bfe0a545d5868111ba338c221849a80f7141419680e1199e3d3c5ba894f03a601ec23686a508e1038608f810702c5031e0128256814718e425585170e16141426c847703b60402033c63905bd00ee013803b0476019c31b85cf16e638147318ae90c8619bc6b185790c420fb47d0810f0232357c2838027074e368412580a3018e03842e2810a81c3171451140c7818e0384085c545148903863148f34818f288c1a28a2481470e9c6d0824b023218ac06387490e961bc438180a302161284263873301c20d4477f8893188e061c5df410b8b8a28c445c8a2b0dba2852051c1c90c5617f40518ca10b72151425084c706a626a2063c62b1d4a2cb41578a5a814718ac2fe81290c96366c6508bd90e921d2c27087330e060d3c2dc89908077009401d89ff0076019c3438025115901c625080c6807700ec0138067004a12c40388a430a8a2882038c0270076019c258806d07d204bc134802506c201c44d38a2f14ae142425085c50bea104c06389f5014617f46ca86411b35031e20985f50b8a18ac3b983ab0e921d2c36a86f70e060e5c79e84e71d3616ea038c0270076019c258855b0c5600942a2817e807700ec01286b4807718dc01380670a3a3bbc25e834304b2069c0ba822d084213441bb837b099e12a42fe89af02360bac1778ec108ca119c7cd80c70aa218dc1bb83a7004a123c32687510dca01c401d850b14ae17d40c64071804a290c03888be807718dc1bb83a7004a123c326874b0dee0dec08584e90076104c52b407183ce1672033c027022e) (ReplayFast.packedGroup 6 0x23dc31680ed12263e5c2df8f7681e70e0c06a40ed80da305407280250466076206ac01700ee3a9c06d800d009e037406a89c481bb23b42a288f281ab005c03b8ea701b6013c19085c901ba03544e440dd80da0394346821f0471036e0368c150c6e105c19c8233156a19cc2248c5681ab005c03b804f0afa035438487250ac103562ca8593043e06aa03bc07701a300144df4077809e0e0c480406380c6114c4f140638a8a25da027cea7002e0324036806300ee3b6478a872901a206440278bab00d5034600684610a6a1874312811280ef003462a4063802e003475380d1000a2bac25980630c6a33fc33e807709523b6c045849b037e3c0c67140c9800a00240644077802e045415280170aa201dc0b689ff021a26fa03bc2b50572061c7538cb3004e01dc1a48ce281a300147028009002e034406a80db045a11a206dc2bb05d503567538009002e0c5c06a849f0c42036c2268d77079e120c4a240db93fe26fc4c18a010c5a0ccc2fa857b0b7e0c7206ac5350302114467f40d1802e0324036844d0d1a0adc2c48406819326fc1bf8982815f02bc002837f08b102be2ff800905b600141c1845880570dfc49c40258c5a0ecc32587490daa36dc21f8ea0802f001444f801706fe223a00bc005113e00241c181ac801b00341c08cb3019e005c3c1867d046a08ec7ad8ce2802f005c00683811966033c015805700da009405783fd0d46315c354839d17060f5a012c00d070232cc067802b00ae034406485a907fa006c15c802481a30944181800d1966015c1c080cf021e005c01581871db614cc4a285cf03d9005e00683811966033c02b80170c76043a012c3bd011202745c180f2802f00341c08cb3019e015c057863b18710036012800d0056160c3e480170c762b1200bc00d004a160c01587c901da1f0408280d1047611e400b84610b4237f431e806081a3009470280e48057005c74680af09aa006a00bc3fd038d003600b806d03620094746800d082a160c70280d101aa03740c280db1d9e189c31a86370c7a05940a2851302950096036802b03de07c407b81bf08da19c41fe81070362042411a823b015e060c0c280f51782027c012867c821301b40d8846d0f0609443d68e09088a16cc7c7818319c5041e01580f7037e0ff433880ed01a103de01585db01ee042c08381091c11041e07b85db1a3e041c01580f7021601b407681b101aa060c06e818501b62f0c301859f0c4e18f47b3410b80da08ec2e786771a3e041c5e180ed17cd042603685a1015e334430140f798720ff462b847d01ed005e0368019002e0ff4671838d032100ae3e0810501ee30e40154105928a0304079402b8bb603443e0802b08b903de2e78b751cda3822068c107015e173c704402b8f8201b40c284bb0e5206c40e28a5503a6034431a81bf0056189c2cf825081eb17ac3518a0281e7126c4a240a99246152443f89230152151c48340a9924624642ad850b0a8a243c054874f0e0225ec2bb880903c23a3a054cf8d184e3a945c6892b0bde0e9c05488fc81d700144198383100503a623084971e66387c35340e38bfa0c4c1d68ef081af035c56b403b867600ea01bc03719e103865cf8e7681af10bc6a840cd8a42159a065c3950db61d4437185d6818f03fc7c940b58dc213441ff8af71e6d02ce26d84e317a902c640c83830ff502be11a801a8147083c06b409991c60dfc477409590ee0dfc43a408f998a13745cc4087825e012a042c50109fa12cc700407f9d5604aa021c043085210dc54b407d841a091c0048a6a80e3050c3118f0080cf39e4246847a80bf12ac32940598a3a2d0c30e864280ab026c764405383e6326201bcf49006d0136004821306ae0c440414043988a10c454a403d813e3b7a01dc357060e020a019c02b01360092013cc8d0741009605f832e804700541234005800a024c047802313e60ce40048091010a1a7c60f4023804e008c0ab8004804700141d18005004a009c019803b1d1a0214048804900b204dc011403b8f360e1c3c04033806600140498013084a00ec00280930122023c04280550026015c2e78b590936176c757815b0806358c1df8bbb16e6168c759882d0512021a01dc005006600943ec85450f8900ce01985cf15d100ce00283b9004a1f42013c005141e3a9c2ed804c80470214049849b01221804047869f00b20044120802306561e1c3c2877b0bf23422011c32b048209b2002c005004e008c0048417046e031c39d4027804600140b080230c72001419c8009004a38dc20b80330c86012c28b81130076019c1bd810309da13c4013821102121d9c5fe8c57092500ee31c80090672190c28b8113082e390c7be820b020a022c04f8aed07ca126c3b34033800a00242e840278c7203a42598a088047001419c8009004638e420b8e3701e618dc0934023800a008c013823f082d009e0118005004e002431b8033067206e4077841706da1e940a88f5d0c86168449486a91326297c24940338c6e0ce40048d7f1c6e0e4c11b8416804f38dc0024023800a008c31b80091c6e0f3420b40238672002431b807f1c6e03dc0938416800b001403e8639004e010c01d80230a36047c187812302522edc1a0893d0eba1c541ec85a900663c6c0d18dff02be1a12019c11f176e37a415f8e0103de1a12011c07d0086001407a803b0931)) (q (ReplayFast.packedGroup 6 0x14f40198005009e01544b5896903d6156c03789710b82104c628818f1b2d01561c4803a809f00141c4896e807b001469a806912c900ee0028017006620cc31588370ab604f441d40338a2e2e72016c00910ed00ae4b4855d12d50086075800910410076002803c801b35a46a8843115ad001e015800d004200b45298cb5009e2b6401d8e5b000e00c46898033003900ee015802d14a600340278ad9004230f40a3801d01f21ff442f803b06e5013e016800d004207541b980870ffa03e400ec00d004200ac0168a53003a2b6439e81d5187a0dcc020c87703ce23ca00ec00d004200ac0168a53196a0074689800710bd0076016800d0042007472d837310ee1ff407e854d11d900760068021005600b45298cb5069a30f40208b3900aa0ca417b82cf0bb20072020cead19b2324c167826f14c5001e05682f51cb6001c5d787a117ed00ce07c80328077015420c402d801a00840168eb9071600ac006802100760b5407c83c70082013c66781ec809f334c13a8af28083308c13a8a9c807732d413a8ad8805700340418df500560b84194402b9c560034544833b004200ac6898ca906ca0bfc01d885f07621cf472d8cc1039a2b245d4813b1cae02941398b30807700340108e2b005b2af439e885e805700340108e2b078a217c65a873d1cb609c41b980310ffa389400b400d80421a5c1dd800d1bea00b40158049157900ae1dd800d13e638ac01d80ef0d2e01046fa8a61062a0c34016804f005634e2027c04114c20c5401d83bb001a38ac0a6804f077600344f98e2b007603bc0208a61062a0c34015c02b01ce179a020c3bb001a0cec020835700760bf434b80538092333c0b3404180761a5c05d83ef19d500ee34b83bb001a37d40168e2b067602ec0108e5d00a62b7c0a48abd0ffa3c9c01d85f5101500ee66b836917ad00b6357803a801b003434b8048801b01dc033802d060e0c3402082eb048a01cc0068cce80e700b41838041061a019c03b82eb048a0c5436b8021157a02ec39c802b1b4d01061dd802d061a0c1c0108abd00ce01dc0538091062a1a5c1208041163e39ec03989e11112002a053c0a704823a7c02040a785da06a46674077804200b41838abd0fae019c186809b0d2e02ec5a486c900ee0bac76a85a1093605c462e4077805a00841838abd0fae0c3418a82c11f4a019c1dd86970482002c0208e7b163d019e016809b002a019c0978125028a0524057810080cf0054010802d060e2af418a830d00ee0dfc4a680a71f4a019c47a40a7814e00b203bc021005a0c1c55e8315061a1fec0538076815f006400881a316e1029e00c801500220c1c18a830d01360eec6678fa516e2002c4ec82ec80ef00547d286f900cf17cc7b6404f8796319a016c3c114c207440b3804e8043099455c806704262a64053834d0106294c6498a4f05d6234c1c2885f0ff2008445a8ad910e601dc74b873d04be0d742fb809b0059029e54c8ab900ce084c0538a4f05d60102053c06714a6098c1098c5a808323441bf88d28043008467682031a26293c114804080ef1cfc00c8ec280cf2ae4033828104fa2a64643406780ce0124767869710bd019e5648279155a39141e28ad8809f052401ec94d016100d600289c306fe0e0c4c68009121900ae2fa85f3125900962be838e802f005c01582cf004a002c01a803d06fe25cc03186f8807b002400b802b059e00940058035070600f40278063866e0ea403b402580c600ac1678017004a05cc0574025815e00d40318067089a0ecc01285ef1aee17a42a882a51c623afc6db4067806a019c004837f12e5019e01a8383007900d6015800500ce032c00480dd006a271411180a6806b005c002806701960fac031802b059e116401a82d1144d00d6002801700c600ac167845902e600d41d583bb00ce032c0048329063e272415485f319ba370468a4067800a005c031802b059e11640b98035066a0e1c06e80c9138a173c03389c9075601da064c02b044e029e053802b063e2c0c2df8794814f00144e3854513b9019e03380a680c700ac064890100c6087c1108983082e03ca031c02b0192240418c82cf002e034c005816d00c60b6436286d301b60342069c02b019224044fd82cf002e03944c180d307d603b4079c383137d03b631b8339082e38e43ac84b3024d0396002837f137d036e01582cf002e002c0b687a300c5019e226806680ef0aa403b40cb92da15144b340778be6032a027c9270a8a244a01ec8fb0a8a23da01ac9b30a8a26da015c005007a00d4004802b126500f601a817b000a0e0c49c4035815e005c0278077001a3a9c01a803d030e03b46598637068238241d28f3b155212545f1403d815e00d400b80771d4e0034027803d1e762aa400d804f002e01dc006803d043e036c106820b041e19f427b831700aa3b040e48c1f138a03744e485c903d100f6036800d0079036e01a804f01b500f6072878304a22f0c01e830300aa1eb400c81ed080e38ea06dc0db06fe3d12076c00d030e32cc70480271e761f1a06dc545070603561bf88e0806b005c03b800d009e035401a80db0a8a0e0c48740db801a0e0c491403581aa005c03b8ea701b600d402780f314a603d42a288fb066e18b407689270afa17cc15780cb0e920a943848f2b0f06130420840f5802e01dc75380db006a013c0798a5301aa) (ReplayFast.packedGroup 6 0x176c6d8803b029e38fc14d40958dc20fb428b86350c8616f42558b43007e03c400d8005062e0b147598cd90cb6080404a801300762dbc2548ae11f4a1d5c39b846d087602d406385f30df234b42a48b3c818f182c12a87250e12337c06340b5937203dc6b540958a2e18d410086e107da190c2de84ab1686006c0028e6b080a327457083df0bca02462a88075915a1ea469488b680af145c5ce801b0ba100fe28b80050c6a05bc38580c909561b841ec803f0ad5006e00d86350a2e001425580b4807f027420c8db0803712ac5a18f0b0c6a145c3708f0907fe03c45ce85a10036145c01f80050dc20ffc0b784ab16863c2431a8db1023a2e742cd8627012200445b88527161a1d842d0814f029a3c2c249832900ea0254136805714a603e4185806881233c2407880051f060d2c048811680af00442938b7114a6035c2ec403f8dc20ffc2558b430c6a145c02b8f830a4e00fc29784fe812b12ac5868b4302de001400e8094803719dc03d801a827b173c5ac413b98be314c2948be0826f35f46c2852917fd00ce019806e8257313c6308431153504a634b80bb0935049e06884d08247344c3d58d6c823f0344037410b8a4215b2084c5210779000e29d8002820f061c00141058972000a019c4b30005001e0048006804b00ac0124013802600ca036c3dd00d903161bf80c481670ebc477408f820a02cc04783f0816716b40594105823e0fc426e8d94811f023c26e85af1b2503f6432822f05e620f44dc40f99d461312019c019006503de2fa812281a312b400140c7919e152452d406f8a6a000a036c4cb080d018e19d8e2b01a2326202fc37f1071017668583cb1869016e1dd80e510ca3b144dd85530e39013e00e8a52804b031c022400380b60024002800300ba0074085891f0efa0ebc1c2804f116a38bc17e805f047e0eec0828025166e049a02dc0f900b626544d18d1900ed016e07c80031342016c586812880b703e407b4003800604ac00180f90211009646b88f900c62482001c05b004a000c02e405b81f20094498806f1345009607c805d020e0024012897500b601b42fa89a280db01b407e816b002e06c407d80c480b7041c00480f91301009607c81070012260409b83470692017407c810700120d842e380250df2016c038413780ba01b407c810700120d842e380250df217841918f52820f03e409b8107002d04de07c8128820f05bc06240038006005a062c01d070a031207cc37f002e001408380f900ba38a438d89cb07da274c1e189d6820f03e402e80170a3a2d0c30e8005003a0dfc32188f10b9e275207cc34d0056041a02ec05d027603e42a48136827700142db4137800a0174448837f1141017609b8009003a017209bc16f000a002400e88f1070a013a095c009021700740854129803a2392093c4931a21048e2f98a5c8243231c544406f8b7e01ba056c01d0159047e26d8d2e81cb00dc087803981ca00e208dc1d10cb5046618283c5078e30b208bca610ee904566678f4f033a07e401383b70741043e08a8009021e266a08ac01d1235043e002837f13a1039620f85e2819715542fe8483092e2c1a033c2c90429017e1948eb11c16017c0338217040d019e0b7823f0cea37d445a81190599017e76182331459008605d8f06803b0e0c08a85cd000a0e1c00b84bf003a14740b780670f1a25c468c85f5064225a4072860f0c6a12ac37c8723099e160c6df805f0ee6258a00ec38b021e045400b838704d2001400e883b1a6a07dc3f38d1903ce008431a8f0b0956012c24987610195045600b8115070e00140b7896f04fe25c208ac10f071617341348005003a20e419085450a4a20c439287090a921e7c3f3410f800a0e2c41b410d8aae15744e6410b800a23c2084c00512d5041e0028790820b0c7c16e41038ba21b22080c0bf0f5903f63168b0e81f30dfc03b40f780560112038c2bd0efe01c40eb85e880e726440048910809b0cec026402b870a0e24002802b111a00f62a48076805700f400288db025e00b42de85cf12e225bc2bd8005051e0cc40398b6b0b260eac2a883ed07f2258c4b38acf0dc200aa01ec269000a04bc01e40f580da06440df405b80b60622079c67b001503b625984f881d712dc3c740e78b42044a030c0610cc610ca072c57f0c161c9c39187031b7e19441268b6b081a39544b3400f801e387a06dcd891b4e16d466940d395062bec2718ae681a3033c0d1810281972a6c13a8c20819312ac79b400f802a003c7778f02818f0dfc01640c5808a02c600480af815a013e02780af0eaa031c00b40af900e151c3ff404f8fc2152440340438086013a056c0050fad029e0028614814b12d45dc407793521714002896d0ede01ce2fa849c80df18c42fa83af018901a6033800511e60dfc4734067800a0e0c1c3896c80ab133c00b404f98a2312c2158aa0808b20940278635002e145c25588290c5204f42a885571a2e13fc41187150089013e410862b1c3204f4414403d87161f5a01dc4bd003500ce7c28252804b17cc012402d800a00ec016861512da0e2c00488f2805b00ec00285470a92005c0168033113a1da461c881b1af20e242c38e33111900ce1c4803c805b00cc2a4803b000a013c1c5802c8067005c01d85470066001402783eb001203fc715804b06b61ed41dd89e90556007a027c0170076))) (q (q (ReplayFast.packedGroup 6 0x1424285803480a303944dd8865011e1c72025c12d00b500f600d805c80573a44015840680630bcc2888ec4805f0bcc1fc89b880430b0c079401d803a001404c40098096002400180210062147401780fb00a601a2017c01d000600bc1bf803d10e900be00e8005000621dc2a48068804300240028021075e01442de85cf005e005c000851d037604340688e2700aa14e41f68514805f0f1c1e2804b000a00bc00086110e5a1c04021c10f13ba010c285857680a300841d783c70012001436480170a3a01643218061116e187415684d10a7205642e38c60804300240018057002e0164088802106fe014202bc5bd1dba015c1bf8021809600bc000810f0012147400289dd0086142c6d180211ac9015e025800900063b74017851d00a203ec03b80538a7a049a028c03d112d012e25f8016806300740028030805f0074002802e805b000c0344009800600240228005005a012c1bf883b00a60004028883280a700142a1883080a3104c027803f1b6a36245de84dd0379013e320804d80060092016c003005a02b2025c00500bd012600c87c705720e7a014c09d011a027c2408028807f000433189b480630354476402f938e0dfc039402d8b9e0092015c59b04b9005600a802305ad00a6560811e803f15cc249400d94fa0d9c56940098056000e0028003000f000400b40038006012c76c802f005a012c04e8423001a001c3208308800f00bc024803f02de007c00e802d0012198c003812d07aa3c0c1af859f0b42003406580391eed001e00f81cf0cc600bc01f816f003a00b40048ed9001a30ec2e885a1116a0d7c0a880290062001a025c04b003d00fe00f801d005a00240578e07007d012600f804d06be0f5404d8048809b002400f82c90136012e09683d51b9900c648b8509006900a6004854503ce21e200fc009003a007c01480ae803f0024043802d025e00c400f807903ee03fc28f40498012019a021c10f0ab62772020c42708562b62001c003077500fe01f807f197604fa01fc01f08f204d2017c0290a6100b600180050012013a014c16f002d000e00481f5005e014402b8e2b00063a04025804902de03bc0ae80bd1f32134c75b86a708d9000e016833b000a00a40018c9901820702001c0290006010a014c03f000a018c0298028800700fc715833b06b2015c016801d005e001402681f500123b640948ebb00820f5404180ef01c208347cc80030485010e01f8e2b00ae00b4028802f067607d400280430256118476c82a71e2a033c7cc8e4700da01ba01fc02f0d920004016833b000a38ac0318ded007d015e01780650d9200bc249802d003a014402b4065892600b4028802f067600140048e2b00c605bc0778053005201240ae8089090e190c26982a70c3a08243a340539c560544029402980c605bc0178005009a019466a802917a10196031816f000a01340328abb00522a02032c06302de0144002804d0862330c5de802986d200a2031c02d003a014401780578676001400483630a6202c40fb8ebb012e2a6c2188c4e805b007471780b10a620cec002836318160144017804d00c6025c02b8285085210dc55b8a7d06d200b202bc33b00ae18d460581f51c06289c0894057803a38bc0588531067600141b18c0b00c6147c0a44051805e001419d81f506b238ac0288635173a01942758be3019e13cc1534051867600bc0048929084632ac04680490c7a018201fced9054d00ee07682a6805f18ec0358e2b000a190400380570076109c01780ef1c5e05bc19d8359009a002401f805100520d5c6ed820d0d2e0284739406b80ae00bc3208e2b06760d640fa80090c6a02947b885d080af1904715833b06b2001400481991c5e014c31a811d0ba20a9c0768f3e80a738ac00481d50676066472d83d3024100ee01d8e2b005e03bc717816f000a1904003833b06b201340fa8009007e0d5c10680df00a2373c6ed8089011a1a5c1538e47020a014c05286a90ade01ba029c01d000a002431a80290ade108c3368e7309b602cc6a240519c5607d4017833b06b2001400486411c5e00fc1ab820d01be00ec0b38c991e9e0704060899300ca18d4211403f8116014a01dc02f02de0cec1ac863b01cd00be320801d0a6202c40a4800500c6302c0fb4029803a001400480dc80370464213885e802701842d08992800717342e380a880031c2c00d86350a2e001400080c90dc239ac2558517099e001431a80010192000c27f8419013a15aa001c517097a001431a8001098a0322000c057059e03c42558b43007e006c31a8517000a01c400981e51b62176c08e814d029e00ec08181ff045a12a403582ef05d638fc3ea80b719fe196c239875705ee000c03a83c91e260004546802f02762fac5f88c03182206dc05582f900a1000603d802f027602ac00085291b56359c68285d30051000600085f31b3d01ee03d80010be62bc203dc529153e0f1c56d40758c6a145c00284ab15c20df403d8075189e0f1c6a8407b9aca036c4dd4075885e2a6c1e38ad680e3001400d84ab1686145c31a86430b7a1b841f68057007e3294078807b0d4a01c4735809115c1015e2558b43007e006c31a8517000a015c32185bd1e421b841f68095016a39ac2028c9d15c214041ef8551029e0a6c07185e500e902d604a8517095600fc00d863500ae3c840788b430026) (ReplayFast.packedGroup 5 0x1402380150176009c0068001002616f400580030f823d3c014871b024e05941f680cd052200841b984db0cd900a63e080fb1e9d009e0068013007e000400a80930b7a002c00180050176011c01480271bf636ec09384d707da00847a780cd082600dc00889ba80530014023801501760034009803f000216f40058003085600240108667005200da013c005008e003400080130b7a002c00180271506109c00480210cce136c5424027800a011c00a80bb001a004c01f80010b7a002c00180090cce009c01080290081009e26f80d2801b012c009803f000200542de800b0006010c1b080bb008e39cc148800d086a009c0104043802a00242418667007e000400280bb008e00a401b8d590bea043a014c3c5000a005400480290002004c2de81e10c221cb438087231b7e04345b58042809700fc00a80050176354c0048667090636443238d94808f000409c40278a1601dc1bf89db05e22772010c10f05e2273c1bf8998802b2dd4004401380261f045ba8013173a3bec0304013802a004c321861d16b22e74005802100c2124c6558ed91e2a03045ba819b004603d404f84831686003c75b826700950086321861d0041008e76c8f15093611f4037401596b2190c30f8013002a18741d0839f039a0eb45b280211c1900561dd869701760fbc08d802703960452009c6430c362d6400a801307761a5c05d83ef1ac237da009c0150c86187c5ac800b00260e7c1d083ad039a01f414e857502010056321861b16b2002c001820101c615542fe829d08ea0024244849a80272d645ce800b00260b142ba80bf1d663b940e280150846006200ac003008e0054096401396b22e740058003009a008c0fe80030016093c5ac8b9d048e082c15080b90842004c00c404d809a190c30e82a300430564268801680273784004400b8026002c76c80088027173c321861b0b46032c004400b80ae173c5ce8fa10c86187c0108c6f0c36168c58a85a5194e0164005819b03f202e4009400b801628a41ed85e480b3173c5ce813d0c86187c010805707420f4c6538e930c36168c58a85a500b2027c046857501022f242f28163019e1a9202cc5cf027a190c30f8021194e3a4c30d8b15001204cc69e849a80af04f4028c129001100862e786430c36168c0048d2b0b9e2e7409e83bb0042190c30d85a31f42002476c8f1501962c54653861d00a2118409882cb00de014c02a8d6f1ae235b42d68a1080ab1bec216899e80a7354c6a78d5919d2174c37d405189260022010c017027a173c1dd86430c36168c2d2861d173a134401f8d2b002608bc6fd8ddd023100661dd8050802300640088020806b)) (q (ReplayFast.packedGroup 4 0x14000800b000e0004001801d005a156c28580091db204a478a8d3680173d6c0044001800a0144004800d0016000c00780010c6a2e7476c801101d237447818eb70026049400a84fb1bc2120439b810b1e3e022c05e826702d20a6c0158113020e028a00ac001001612d42034011801e002476c8b9d0c6a0004006800b002a0064046847d090206440198b7b09f603ac66480110212006c18482990079006e018802f026d0046312803b00222b5200cc009001a3b8424d885f0036046405e805d085e2b0a00ac47f0e2a007a009c635010a378427e400f8012004c05e8de100120034655800f0232217c216801b0016005400c84df09b63d8c5c440198006008200ac0091db2002c00180d9006a0082009c009001a004c76c8b4880270034007885f002636d42894013801a217c0048cab023210bc00d800b0292004c26f8f6314e9004e087851510b5003e00484930012030c18b8cab0016004c14c828d0c86126c30e861b1db23b8c39b8093013e11f42ba80230bca3724007846705c6133c13580fd00a600e402a8a110245003e004849b08fa024c76c8cab001611bc007812d00320124777801680270024006800300263b645a480248027002400680030b7a3b645a48a670292011405380c50026156c4194013818a06ec41d400d802e) (ReplayFast.packedGroup 0 0x4001804f0001000e28e80168003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29305 : (runProg 6 (evenMask 217) (s29305,get4 s29305 0) p29305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h40 h46 h54 h56 h63 h64 h66 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s29305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5712 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z7377,Z1755,Z1755⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨(R u7 Z316 7),Z4917,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z987 28),(R Z6759 u40 40),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2012 71),Z7514,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3412⟩,⟨⟨(R Z487 u66 66),Z5138,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1148 7),Z6892,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2239,Z7676,Z2239,Z2239⟩,Z3757⟩,⟨⟨Z629,Z5365,Z629,Z629⟩,⟨(R u28 Z1396 28),Z7194,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u57 Z2521 57),(R Z7808 u40 40),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4790,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,Z5755,Z875,Z875⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z7418 u40 40),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z333 71),Z4958,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1021 u92 92),Z6791,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2086 57),Z7566,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3465⟩,⟨⟨Z535,Z5168,Z535,Z535⟩,⟨(R u56 (R u32 Z1200 32) 56),Z6957,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2295,(R Z7713 u40 40),Z2295,Z2295⟩,Z3823⟩,⟨⟨Z663,Z5391,Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z7227,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2602,Z7841,Z2602,Z2602⟩,Z4316⟩⟩,⟨⟨⟨Z162,Z4849,Z162,Z162⟩,⟨(R Z911 u66 66),Z5792,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1895,Z7459,Z1895,Z1895⟩,(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨(R u71 Z369 71),(R Z5029 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1064,Z6816,Z1064,Z1064⟩,⟨(R u46 Z2141 46),Z7612,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3522⟩,⟨⟨(R u28 Z560 28),Z5262,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1274 121),(R Z7022 u40 40),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7769,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3868⟩,⟨⟨(R u7 Z719 7),Z5465,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7277,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u36 Z2669 36),(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z268,Z4877,Z268,Z268⟩,⟨(R Z966 u115 115),Z6715,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1951,(R Z7481 u40 40),Z1951,Z1951⟩,Z3335⟩,⟨⟨Z440,Z5078,Z440,Z440⟩,⟨Z1103,(R Z6858 u40 40),Z1103,Z1103⟩,⟨Z2204,Z7639,Z2204,Z2204⟩,Z3615⟩,⟨⟨(R Z593 u92 92),(R Z5303 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1341,Z7093,Z1341,Z1341⟩,⟨Z2423,Z7785,Z2423,Z2423⟩,(R Z4022 u112 112)⟩,⟨⟨Z758,Z5532,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z7302 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2761,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z5721,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u66 66),Z7386,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4931,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z999,Z6764,Z999,Z999⟩,⟨(R u71 Z2019 71),Z7519,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3418⟩,⟨⟨(R Z492 u66 66),Z5148,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1165 71),Z6906,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2244 36),(R Z7681 u40 40),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3776⟩,⟨⟨Z641,Z5373,Z641,Z641⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7199,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u121 Z2550 121),(R Z7823 u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4794 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z885,Z5762,Z885,Z885⟩,⟨(R u36 Z1821 36),Z7433,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z337 7),Z5004,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1032,Z6800,Z1032,Z1032⟩,⟨(R u57 Z2100 57),Z7584,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3472⟩,⟨⟨Z543,(R Z5178 u115 115),Z543,Z543⟩,⟨(R (R Z1230 u96 96) u120 120),Z6980,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2310,Z7719,Z2310,Z2310⟩,Z3829⟩,⟨⟨Z689,(R (R Z5398 u112 112) u115 115),Z689,Z689⟩,⟨(R u32 Z1554 32),Z7244,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7846 u40 40),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4854 u115 115),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z916 u66 66),(R Z5802 u115 115),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1902,(R Z7463 u40 40),Z1902,Z1902⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5038 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1073,Z6835,Z1073,Z1073⟩,⟨Z2164,(R Z7618 u40 40),Z2164,Z2164⟩,Z3530⟩,⟨⟨(R u28 Z565 28),Z5271,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1280 121),Z7038,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7773,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3882⟩,⟨⟨(R u7 Z725 7),Z5469,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1614 32),Z7281,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u56 Z2679 56),Z4590⟩⟩,⟨⟨⟨Z288,(R (R Z4884 u112 112) u115 115),Z288,Z288⟩,⟨Z970,Z6732,Z970,Z970⟩,⟨(R (R Z1971 u110 110) u118 118),Z7486,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3355⟩,⟨⟨Z462,Z5082,Z462,Z462⟩,⟨(R Z1123 u94 94),Z6866,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2214,Z7653,Z2214,Z2214⟩,Z3627⟩,⟨⟨(R Z598 u92 92),Z5318,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1349 28),Z7137,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2449 u112 112),(R Z7789 u40 40),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z4064⟩,⟨⟨Z776,Z5543,Z776,Z776⟩,⟨(R u65 Z1704 65),Z7326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2769 u118 118) u125 125),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z5732 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1771 36),(R Z7391 u40 40),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4944,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1006,Z6782,Z1006,Z1006⟩,⟨Z2024,Z7533,Z2024,Z2024⟩,Z3427⟩,⟨⟨Z515,(R Z5152 u115 115),Z515,Z515⟩,⟨(R u71 Z1172 71),Z6926,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2253 36),(R Z7700 u40 40),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3784⟩,⟨⟨Z650,(R Z5377 u115 115),Z650,Z650⟩,⟨Z1461,Z7209,Z1461,Z1461⟩,⟨Z2576,Z7827,Z2576,Z2576⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,(R (R Z5769 u112 112) u115 115),Z894,Z894⟩,⟨(R u36 Z1828 36),Z7440,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z361 71),Z5012,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,Z6804,Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z7598,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨Z547,Z5200,Z547,Z547⟩,⟨(R (R Z1234 u96 96) u120 120),Z6988,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2336,(R Z7723 u40 40),Z2336,Z2336⟩,Z3833⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5420,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7262,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2622,Z7852,Z2622,Z2622⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R Z5823 u115 115),Z940,Z940⟩,⟨Z1911,Z7472,Z1911,Z1911⟩,Z3317⟩,⟨⟨(R u65 Z421 65),Z5057,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1077,Z6848,Z1077,Z1077⟩,⟨(R (R Z2185 u110 110) u122 122),Z7622,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3585⟩,⟨⟨Z576,(R Z5278 u112 112),Z576,Z576⟩,⟨(R u28 Z1291 28),Z7049,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,(R Z7777 u40 40),Z2401,Z2401⟩,Z3886⟩,⟨⟨(R u71 Z739 71),(R Z5476 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z7285 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2715 u100 100) u115 115) u120 120),Z4628⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4894 u115 115),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u28 Z975 28),(R Z6743 u40 40),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7496 u40 40),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3375⟩,⟨⟨Z470,Z5094,Z470,Z470⟩,⟨(R (R Z1128 u94 94) u118 118),Z6873,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2224,Z7658,Z2224,Z2224⟩,Z3708⟩,⟨⟨Z611,(R Z5322 u115 115),Z611,Z611⟩,⟨Z1381,Z7152,Z1381,Z1381⟩,⟨(R u46 Z2455 46),Z7793,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R Z4102 u115 115)⟩,⟨⟨Z795,(R Z5552 u112 112),Z795,Z795⟩,⟨(R u36 Z1715 36),(R Z7338 u40 40),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u56 Z2826 56),(R Z4744 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5739,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z7405,Z1782,Z1782⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z329 71),Z4948,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1015,Z6787,Z1015,Z1015⟩,⟨(R (R Z2080 u112 112) u120 120),Z7546,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3443⟩,⟨⟨Z522,Z5159,Z522,Z522⟩,⟨(R u32 Z1193 32),Z6943,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2272,Z7706,Z2272,Z2272⟩,Z3803⟩,⟨⟨Z654,Z5384,Z654,Z654⟩,⟨Z1484,Z7220,Z1484,Z1484⟩,⟨(R (R Z2586 u54 54) u58 58),Z7831,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4807,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z901,(R Z5779 u115 115),Z901,Z901⟩,⟨(R u36 Z1838 36),Z7455,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z365 71),(R Z5016 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,Z6812,Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z7603,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R u28 Z552 28),Z5212,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1265 121),Z7005,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7729,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3841⟩,⟨⟨(R u7 Z710 7),Z5425,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u96 96),(R Z7267 u40 40),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2635,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4869 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z945,(R Z5839 u112 112),Z945,Z945⟩,⟨Z1921,Z7477,Z1921,Z1921⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R Z5066 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6852,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2189,Z7630,Z2189,Z2189⟩,Z3595⟩,⟨⟨Z583,Z5288,Z583,Z583⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7068,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2406,Z7781,Z2406,Z2406⟩,Z3990⟩,⟨⟨(R u71 Z746 71),Z5484,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z7292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2743 u54 54) u61 61),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4911,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z981 28),Z6755,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),(R Z7507 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3384⟩,⟨⟨Z478,Z5107,Z478,Z478⟩,⟨(R u7 Z1141 7),(R Z6877 u40 40),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,Z7667,Z2234,Z2234⟩,Z3722⟩,⟨⟨Z623,Z5334,Z623,Z623⟩,⟨(R Z1390 u92 92),Z7171,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2507,Z7799,Z2507,Z2507⟩,Z4130⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5708,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u36 Z1726 36),Z7367,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u63 Z2836 63),Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5713,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7383 u40 40),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z317 7),Z4921,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z988 28),Z6760,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2013 71),Z7516,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413⟩,⟨⟨(R Z488 u66 66),Z5140,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1158 71),Z6895,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2240,Z7677,Z2240,Z2240⟩,Z3762⟩,⟨⟨Z631,(R Z5366 u112 112),Z631,Z631⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7196,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u121 Z2538 121),(R Z7810 u40 40),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4170 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R Z5756 u115 115),Z877,Z877⟩,⟨(R (R Z1816 u100 100) u115 115),Z7419,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u121 Z2962 121)⟩,⟨⟨Z334,(R Z4959 u112 112),Z334,Z334⟩,⟨(R Z1022 u92 92),Z6793,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),Z7572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨Z538,(R Z5172 u112 112),Z538,Z538⟩,⟨Z1209,Z6965,Z1209,Z1209⟩,⟨(R u46 Z2297 46),Z7714,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3826⟩,⟨⟨Z679,(R Z5392 u115 115),Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z7232,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7843 u40 40),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z4330⟩⟩,⟨⟨⟨Z184,Z4850,Z184,Z184⟩,⟨(R Z913 u66 66),(R Z5796 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1898,Z7460,Z1898,Z1898⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨(R u71 Z370 71),Z5030,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1067,Z6823,Z1067,Z1067⟩,⟨(R u46 Z2149 46),(R Z7613 u40 40),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3524⟩,⟨⟨Z561,Z5268,Z561,Z561⟩,⟨(R u121 Z1276 121),Z7023,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7770,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3875⟩,⟨⟨(R u7 Z720 7),(R Z5466 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),(R Z7278 u40 40),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2670,(R Z4564 u112 112)⟩⟩,⟨⟨⟨Z269,(R Z4878 u115 115),Z269,Z269⟩,⟨(R Z967 u115 115),Z6716,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1954,Z7483,Z1954,Z1954⟩,Z3351⟩,⟨⟨Z441,Z5079,Z441,Z441⟩,⟨Z1105,Z6863,Z1105,Z1105⟩,⟨Z2207,Z7641,Z2207,Z2207⟩,Z3616⟩,⟨⟨(R Z595 u92 92),Z5313,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1343 28),Z7101,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2438,Z7786,Z2438,Z2438⟩,(R Z4024 u112 112)⟩,⟨⟨(R u32 Z770 32),(R Z5535 u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1700 65),Z7308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2764,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4763 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5725 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u66 66) u100 100),Z7387,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4933,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1000,Z6773,Z1000,Z1000⟩,⟨(R u71 Z2021 71),Z7520,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3422⟩,⟨⟨Z493,Z5149,Z493,Z493⟩,⟨(R u71 Z1167 71),Z6911,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2247 36),Z7697,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3778⟩,⟨⟨Z644,Z5374,Z644,Z644⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7200,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u121 Z2551 121),(R Z7824 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z888,(R Z5763 u115 115),Z888,Z888⟩,⟨(R u36 Z1822 36),Z7436,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z339 7),(R Z5005 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,(R Z6801 u40 40),Z1046,Z1046⟩,⟨(R u121 Z2112 121),Z7586,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3489⟩,⟨⟨Z544,Z5179,Z544,Z544⟩,⟨(R Z1231 u120 120),Z6983,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2321 u61 61),Z7720,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3830⟩,⟨⟨(R Z699 u94 94),(R Z5399 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7258,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7847 u40 40),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4346⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4859,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z917,(R Z5817 u112 112),Z917,Z917⟩,⟨Z1903,Z7466,Z1903,Z1903⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5042 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1074,Z6836,Z1074,Z1074⟩,⟨Z2171,Z7619,Z2171,Z2171⟩,Z3534⟩,⟨⟨(R u28 Z566 28),(R Z5272 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1282,Z7044,Z1282,Z1282⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7774,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3883⟩,⟨⟨Z728,Z5473,Z728,Z728⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7282,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u36 Z2682 36),(R Z4594 u112 112)⟩⟩,⟨⟨⟨Z289,(R Z4885 u112 112),Z289,Z289⟩,⟨Z971,Z6733,Z971,Z971⟩,⟨(R Z1973 u118 118),Z7488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3357⟩,⟨⟨Z463,Z5088,Z463,Z463⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6869 u40 40),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2217,Z7654,Z2217,Z2217⟩,Z3663⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R u28 Z1350 28),Z7139,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7790 u40 40),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z4068⟩,⟨⟨(R u32 Z777 32),(R Z5544 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1706,(R Z7327 u40 40),Z1706,Z1706⟩,(R (R Z2770 u118 118) u125 125),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z5733 u112 112) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),Z7393,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),(R Z4945 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1008,Z6784,Z1008,Z1008⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7535,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3428⟩,⟨⟨Z517,Z5153,Z517,Z517⟩,⟨(R u71 Z1174 71),Z6932,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2257 36),Z7701,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3787⟩,⟨⟨Z651,Z5378,Z651,Z651⟩,⟨Z1464,Z7212,Z1464,Z1464⟩,⟨(R (R Z2581 u54 54) u58 58),Z7828,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R Z5770 u112 112),Z895,Z895⟩,⟨(R u36 Z1832 36),Z7443,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z362 71),Z5013,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1050,Z6807,Z1050,Z1050⟩,⟨(R u121 Z2121 121),Z7599,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3500⟩,⟨⟨Z548,(R Z5201 u112 112),Z548,Z548⟩,⟨(R u57 Z1239 57),Z6990,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z7724 u40 40),Z2339,Z2339⟩,Z3835⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5421,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z7263,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2623,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4863 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z941,Z5824,Z941,Z941⟩,⟨Z1914,(R Z7474 u40 40),Z1914,Z1914⟩,Z3318⟩,⟨⟨(R u65 Z422 65),Z5058,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1079,Z6849,Z1079,Z1079⟩,⟨(R Z2186 u122 122),(R Z7623 u40 40),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3589⟩,⟨⟨Z577,Z5281,Z577,Z577⟩,⟨(R u28 Z1302 28),Z7054,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z7778,Z2402,Z2402⟩,Z3976⟩,⟨⟨(R u71 Z740 71),(R Z5481 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),Z7287,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2735,Z4634⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4904,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z976,Z6744,Z976,Z976⟩,⟨Z1977,Z7498,Z1977,Z1977⟩,Z3376⟩,⟨⟨Z472,(R Z5095 u112 112),Z472,Z472⟩,⟨(R u7 Z1132 7),(R Z6874 u40 40),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2225,Z7659,Z2225,Z2225⟩,Z3712⟩,⟨⟨Z615,Z5330,Z615,Z615⟩,⟨Z1386,(R Z7158 u40 40),Z1386,Z1386⟩,⟨(R u46 Z2458 46),Z7795,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z4108⟩,⟨⟨(R Z805 u96 96),(R Z5559 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1717,Z7347,Z1717,Z1717⟩,(R u63 (R u56 Z2827 56) 63),Z4745⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4785,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z856 65),(R Z5743 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z7409,Z1802,Z1802⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z330 71),Z4952,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1017 u92 92),(R Z6788 u40 40),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7552 u40 40),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3445⟩,⟨⟨Z525,(R Z5160 u115 115),Z525,Z525⟩,⟨(R u56 Z1195 56),Z6950,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u124 Z2278 124),(R Z7707 u40 40),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3805⟩,⟨⟨(R u46 Z656 46),(R Z5385 u115 115),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1487,Z7221,Z1487,Z1487⟩,⟨Z2589,Z7832,Z2589,Z2589⟩,Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4808 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,(R Z5789 u112 112),Z903,Z903⟩,⟨Z1871,(R Z7456 u40 40),Z1871,Z1871⟩,(R u128 (R u124 Z3102 124) 128)⟩,⟨⟨(R u71 Z366 71),Z5017,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1056,(R Z6813 u40 40),Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z7604,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨(R u28 Z554 28),(R Z5215 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1268 121),Z7006,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7730,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R Z5426 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7272,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2638,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4870,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z948,(R (R Z5843 u112 112) u115 115),Z948,Z948⟩,⟨Z1922,Z7478,Z1922,Z1922⟩,Z3322⟩,⟨⟨(R u65 Z430 65),Z5073,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6853,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2194,Z7631,Z2194,Z2194⟩,Z3596⟩,⟨⟨Z585,(R Z5292 u112 112),Z585,Z585⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7073,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2407 63),(R Z7782 u40 40),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3996⟩,⟨⟨(R u71 Z748 71),(R Z5488 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z7293,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4654 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4913,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z982,Z6756,Z982,Z982⟩,⟨(R u7 Z1997 7),Z7508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385⟩,⟨⟨Z479,(R Z5108 u112 112),Z479,Z479⟩,⟨(R u7 Z1143 7),Z6878,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2236,(R Z7673 u40 40),Z2236,Z2236⟩,Z3733⟩,⟨⟨Z625,Z5336,Z625,Z625⟩,⟨(R Z1391 u92 92),Z7182,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2509 57),Z7801,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4136⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5709,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1743,Z7369,Z1743,Z1743⟩,(R u63 Z2842 63),Z4752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5717,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u66 66) u100 100),Z7384,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R u71 Z318 71),Z4929,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z990 28),Z6761,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2016 71),(R Z7517 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415⟩,⟨⟨(R Z490 u66 66),(R Z5141 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1161 71),Z6903,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2241,(R Z7679 u40 40),Z2241,Z2241⟩,Z3763⟩,⟨⟨Z632,Z5367,Z632,Z632⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7197 u40 40),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u121 Z2541 121),Z7812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4792 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z879,Z5757,Z879,Z879⟩,⟨(R Z1817 u115 115),Z7421,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z335 7),Z4960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z6795,Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z7579,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3470⟩,⟨⟨Z540,(R (R Z5173 u112 112) u115 115),Z540,Z540⟩,⟨Z1220,Z6976,Z1220,Z1220⟩,⟨(R u46 Z2299 46),Z7716,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3827⟩,⟨⟨Z680,Z5393,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z7239,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7844 u40 40),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z4334⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4852 u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z914 u66 66),(R (R Z5797 u112 112) u115 115),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1899,Z7461,Z1899,Z1899⟩,(R u63 Z3228 63)⟩,⟨⟨Z387,(R Z5036 u112 112),Z387,Z387⟩,⟨Z1070,Z6833,Z1070,Z1070⟩,⟨Z2151,Z7614,Z2151,Z2151⟩,Z3527⟩,⟨⟨(R u28 Z562 28),Z5269,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1277 121),Z7024,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7771 u40 40),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3880⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7279,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u56 (R u36 Z2672 36) 56),Z4568⟩⟩,⟨⟨⟨Z270,Z4879,Z270,Z270⟩,⟨(R Z968 u115 115),Z6725,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1957,Z7484,Z1957,Z1957⟩,Z3352⟩,⟨⟨Z456,Z5080,Z456,Z456⟩,⟨Z1108,(R Z6864 u40 40),Z1108,Z1108⟩,⟨Z2210,Z7642,Z2210,Z2210⟩,Z3619⟩,⟨⟨(R Z596 u92 92),Z5316,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1346 28),Z7112,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2440,(R Z7787 u40 40),Z2440,Z2440⟩,(R Z4030 u115 115)⟩,⟨⟨(R u32 Z772 32),Z5536,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1701 65),Z7309,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2766 u118 118) u125 125),Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5727 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z7388 u40 40),Z1765,Z1765⟩,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4937,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1002,(R Z6774 u40 40),Z1002,Z1002⟩,⟨(R u71 Z2022 71),Z7521,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3424⟩,⟨⟨Z503,(R Z5150 u112 112),Z503,Z503⟩,⟨(R u71 Z1169 71),Z6918,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,Z7698,Z2249,Z2249⟩,Z3782⟩,⟨⟨Z646,(R Z5375 u112 112),Z646,Z646⟩,⟨(R (R u28 Z1418 28) u60 60),Z7203,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R Z2556 u115 115),(R Z7825 u40 40),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z891,Z5764,Z891,Z891⟩,⟨(R u36 Z1826 36),Z7437,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z340 7),Z5006,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1047,Z6802,Z1047,Z1047⟩,⟨(R u121 Z2115 121),Z7587,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3491⟩,⟨⟨Z545,(R Z5183 u115 115),Z545,Z545⟩,⟨(R (R Z1232 u96 96) u120 120),Z6986,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2332,Z7721,Z2332,Z2332⟩,Z3831⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5403 u115 115),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u32 Z1559 32),Z7259,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2619,(R Z7848 u40 40),Z2619,Z2619⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z926,(R (R Z5818 u112 112) u115 115),Z926,Z926⟩,⟨Z1905,Z7468,Z1905,Z1905⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5043,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1075,Z6837,Z1075,Z1075⟩,⟨Z2177,Z7620,Z2177,Z2177⟩,Z3566⟩,⟨⟨Z573,Z5273,Z573,Z573⟩,⟨Z1288,Z7047,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7775,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3884⟩,⟨⟨(R u71 Z733 71),(R Z5474 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7283 u40 40),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u56 (R u36 Z2685 36) 56),(R Z4622 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z4889 u115 115),Z293,Z293⟩,⟨(R u28 Z972 28),Z6739,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7490,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3372⟩,⟨⟨Z467,Z5092,Z467,Z467⟩,⟨(R (R Z1126 u94 94) u118 118),Z6870,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2219,Z7656,Z2219,Z2219⟩,Z3665⟩,⟨⟨Z602,(R Z5320 u112 112),Z602,Z602⟩,⟨Z1358,Z7141,Z1358,Z1358⟩,⟨(R (R Z2451 u112 112) u127 127),Z7791,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4092⟩,⟨⟨Z780,Z5545,Z780,Z780⟩,⟨Z1712,Z7334,Z1712,Z1712⟩,(R Z2771 u125 125),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4777 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z5734 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1776,Z7396,Z1776,Z1776⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),Z4946,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1009,Z6785,Z1009,Z1009⟩,⟨(R (R Z2078 u100 100) u112 112),Z7536,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3430⟩,⟨⟨Z518,Z5157,Z518,Z518⟩,⟨(R u71 Z1175 71),Z6937,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),Z7704,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3789⟩,⟨⟨Z652,Z5382,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z7213,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7829,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4284⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R Z5774 u115 115),Z897,Z897⟩,⟨(R u36 Z1833 36),Z7453,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u71 Z363 71),(R Z5014 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1051,Z6809,Z1051,Z1051⟩,⟨(R u121 Z2123 121),Z7601,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3501⟩,⟨⟨(R u28 Z549 28),Z5204,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z7003,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7726 u40 40),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3837⟩,⟨⟨Z705,Z5422,Z705,Z705⟩,⟨Z1590,Z7264,Z1590,Z1590⟩,Z2632,Z4522⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,(R Z5828 u115 115),Z942,Z942⟩,⟨Z1919,Z7475,Z1919,Z1919⟩,Z3319⟩,⟨⟨(R u65 Z424 65),Z5063,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1082,Z6850,Z1082,Z1082⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7625 u40 40),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3591⟩,⟨⟨Z579,(R Z5285 u112 112),Z579,Z579⟩,⟨(R (R Z1313 u30 30) u58 58),Z7059,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2403,Z7779,Z2403,Z2403⟩,Z3980⟩,⟨⟨(R u71 Z742 71),Z5482,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z7288,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2740 u54 54) u61 61),Z4636⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4905,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z978 28),Z6749,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1993 7),Z7499,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨Z473,Z5098,Z473,Z473⟩,⟨(R u7 Z1135 7),(R Z6875 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2232,Z7661,Z2232,Z2232⟩,Z3713⟩,⟨⟨Z620,Z5332,Z620,Z620⟩,⟨(R Z1388 u92 92),Z7159,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2461,Z7796,Z2461,Z2461⟩,Z4124⟩,⟨⟨(R Z806 u112 112),(R Z5566 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u36 Z1723 36),Z7364,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4746 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4788,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5753,Z859,Z859⟩,⟨(R Z1813 u100 100),Z7410,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z331 71),Z4955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1018 u92 92),Z6789,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7554,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3446⟩,⟨⟨Z526,(R Z5165 u112 112),Z526,Z526⟩,⟨(R u32 Z1196 32),Z6953,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u124 Z2284 124),Z7708,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3806⟩,⟨⟨Z657,Z5386,Z657,Z657⟩,⟨Z1490,Z7223,Z1490,Z1490⟩,⟨Z2590,(R Z7833 u40 40),Z2590,Z2590⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨Z141,Z4809,Z141,Z141⟩,⟨Z905,Z5790,Z905,Z905⟩,⟨Z1879,Z7457,Z1879,Z1879⟩,(R u128 (R u124 Z3103 124) 128)⟩,⟨⟨(R u71 Z367 71),(R Z5022 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1058,Z6814,Z1058,Z1058⟩,⟨Z2131,Z7606,Z2131,Z2131⟩,Z3519⟩,⟨⟨(R u28 Z556 28),Z5260,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1270 121),Z7010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7731,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),Z5454,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7273 u40 40),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2666,Z4556⟩⟩,⟨⟨⟨Z247,(R Z4871 u115 115),Z247,Z247⟩,⟨Z954,(R Z5853 u115 115),Z954,Z954⟩,⟨Z1923,(R Z7479 u40 40),Z1923,Z1923⟩,Z3325⟩,⟨⟨(R u65 Z431 65),Z5074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6854,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2196,Z7634,Z2196,Z2196⟩,Z3613⟩,⟨⟨Z587,(R (R Z5293 u112 112) u115 115),Z587,Z587⟩,⟨(R (R Z1339 u94 94) u122 122),Z7076,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u63 Z2413 63),Z7783,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4010⟩,⟨⟨(R u71 Z749 71),(R (R Z5489 u112 112) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z7298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2757,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4914 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z984 28),Z6757,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),Z7510,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3386⟩,⟨⟨Z482,Z5109,Z482,Z482⟩,⟨(R u7 Z1145 7),Z6883,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2237,Z7674,Z2237,Z2237⟩,Z3754⟩,⟨⟨Z626,Z5363,Z626,Z626⟩,⟨(R Z1392 u92 92),Z7186,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2512 57),Z7804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4160⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5710 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1744,Z7371,Z1744,Z1744⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4761 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z5718 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1762 u66 66) u100 100),Z7385,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z319 71),(R Z4930 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z997,Z6762,Z997,Z997⟩,⟨(R u71 Z2018 71),Z7518,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3417⟩,⟨⟨(R Z491 u66 66),Z5142,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1163 71),Z6905,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z7680 u40 40),Z2242,Z2242⟩,Z3775⟩,⟨⟨Z635,(R Z5368 u115 115),Z635,Z635⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7198,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u121 Z2542 121),Z7817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z5761 u112 112),Z882,Z882⟩,⟨(R u36 Z1820 36),Z7428,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z336 7),Z5002,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1025,Z6798,Z1025,Z1025⟩,⟨(R u57 Z2095 57),Z7582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471⟩,⟨⟨Z541,(R Z5174 u112 112),Z541,Z541⟩,⟨(R Z1229 u96 96),Z6978,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2304 46),(R Z7718 u40 40),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3828⟩,⟨⟨Z683,(R Z5397 u112 112),Z683,Z683⟩,⟨Z1553,Z7242,Z1553,Z1553⟩,⟨(R Z2610 u122 122),(R Z7845 u40 40),(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4853,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z915 u66 66),(R Z5798 u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1900,Z7462,Z1900,Z1900⟩,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z389 1),(R (R Z5037 u112 112) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1072,(R Z6834 u40 40),Z1072,Z1072⟩,⟨(R Z2160 u58 58),Z7615,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3528⟩,⟨⟨(R u28 Z563 28),(R Z5270 u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),Z7025,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7772,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R Z5468 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7280,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u56 (R u36 Z2678 36) 56),(R Z4570 u115 115)⟩⟩,⟨⟨⟨Z287,(R Z4883 u112 112),Z287,Z287⟩,⟨(R Z969 u115 115),Z6731,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1963,Z7485,Z1963,Z1963⟩,Z3353⟩,⟨⟨Z461,(R Z5081 u112 112),Z461,Z461⟩,⟨Z1114,Z6865,Z1114,Z1114⟩,⟨Z2213,Z7652,Z2213,Z2213⟩,Z3620⟩,⟨⟨(R Z597 u92 92),Z5317,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1347 28),Z7122,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7788 u40 40),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z4052⟩,⟨⟨(R u32 Z774 32),Z5542,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z7314,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2767 u118 118) u125 125),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4768,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z5728,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1768 36),(R Z7390 u40 40),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4942,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1003,Z6780,Z1003,Z1003⟩,⟨(R u71 Z2023 71),Z7531,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425⟩,⟨⟨Z514,Z5151,Z514,Z514⟩,⟨(R u71 Z1171 71),Z6923,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2251 36),Z7699,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3783⟩,⟨⟨Z647,Z5376,Z647,Z647⟩,⟨Z1447,Z7204,Z1447,Z1447⟩,⟨Z2560,(R Z7826 u40 40),Z2560,Z2560⟩,Z4272⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4802,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R Z5768 u112 112),Z892,Z892⟩,⟨(R u36 Z1827 36),Z7438,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),Z5008,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1048,Z6803,Z1048,Z1048⟩,⟨(R u121 Z2117 121),Z7597,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3495⟩,⟨⟨Z546,Z5198,Z546,Z546⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6987 u40 40),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2334,Z7722,Z2334,Z2334⟩,Z3832⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5408 u115 115),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7261,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2620,Z7850,Z2620,Z2620⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4861 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R Z5819 u112 112),Z938,Z938⟩,⟨Z1908,(R Z7469 u40 40),Z1908,Z1908⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5047 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,Z6838,Z1076,Z1076⟩,⟨(R (R Z2183 u110 110) u122 122),Z7621,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3570⟩,⟨⟨Z574,Z5277,Z574,Z574⟩,⟨(R u28 Z1290 28),(R Z7048 u40 40),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7776,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3885⟩,⟨⟨(R u71 Z736 71),Z5475,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z7284 u40 40),Z1659,Z1659⟩,(R u124 Z2707 124),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4890,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z973,Z6742,Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z7495,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3373⟩,⟨⟨Z469,Z5093,Z469,Z469⟩,⟨(R (R Z1127 u94 94) u118 118),Z6871,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2222,Z7657,Z2222,Z2222⟩,Z3668⟩,⟨⟨Z609,Z5321,Z609,Z609⟩,⟨Z1379,Z7146,Z1379,Z1379⟩,⟨(R (R Z2452 u112 112) u127 127),Z7792,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,(R Z4096 u112 112)⟩,⟨⟨Z785,(R Z5546 u115 115),Z785,Z785⟩,⟨(R u36 Z1714 36),Z7337,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2825,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z5738 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,Z7400,Z1777,Z1777⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z328 71),(R Z4947 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1012,Z6786,Z1012,Z1012⟩,⟨(R (R Z2079 u100 100) u120 120),Z7540,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3441⟩,⟨⟨Z519,(R Z5158 u112 112),Z519,Z519⟩,⟨Z1182,Z6940,Z1182,Z1182⟩,⟨(R u124 Z2271 124),Z7705,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3801⟩,⟨⟨Z653,(R Z5383 u112 112),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z7218,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7830,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4806 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z5775,Z899,Z899⟩,⟨(R u36 Z1834 36),Z7454,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1053,Z6811,Z1053,Z1053⟩,⟨(R u121 Z2125 121),Z7602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3503⟩,⟨⟨Z551,Z5208,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z7004 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7727,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3839⟩,⟨⟨(R u7 Z707 7),(R Z5424 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z7266,Z1591,Z1591⟩,Z2634,Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R Z5838 u112 112) u115 115),Z943,Z943⟩,⟨Z1920,Z7476,Z1920,Z1920⟩,Z3320⟩,⟨⟨(R u65 Z427 65),Z5065,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1088,(R Z6851 u40 40),Z1088,Z1088⟩,⟨(R (R Z2188 u110 110) u122 122),Z7629,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3594⟩,⟨⟨Z581,Z5286,Z581,Z581⟩,⟨Z1322,Z7062,Z1322,Z1322⟩,⟨(R u63 Z2404 63),Z7780,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3988⟩,⟨⟨(R u71 Z745 71),(R Z5483 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,Z7289,Z1680,Z1680⟩,(R (R Z2741 u54 54) u61 61),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4906,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z979 28),Z6751,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1995 7),Z7506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3382⟩,⟨⟨Z476,Z5105,Z476,Z476⟩,⟨(R u7 Z1137 7),(R Z6876 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,Z7665,Z2233,Z2233⟩,Z3719⟩,⟨⟨Z621,(R Z5333 u112 112),Z621,Z621⟩,⟨(R Z1389 u92 92),Z7162,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7798 u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z4128⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5567 u112 112) u115 115),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u36 Z1724 36),Z7366,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u56 Z2831 56),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5754 u112 112),Z864,Z864⟩,⟨(R (R Z1814 u100 100) u115 115),Z7417,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z332 71),Z4956,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1020 u92 92),Z6790,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,(R Z7557 u40 40),Z2083,Z2083⟩,Z3447⟩,⟨⟨Z529,Z5166,Z529,Z529⟩,⟨(R u56 (R u32 Z1197 32) 56),Z6955,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7712,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3809⟩,⟨⟨(R u46 Z661 46),(R Z5390 u112 112),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7225,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2596,(R Z7836 u40 40),Z2596,Z2596⟩,Z4300⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4816,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z908,(R Z5791 u115 115),Z908,Z908⟩,⟨Z1894,Z7458,Z1894,Z1894⟩,(R u124 Z3105 124)⟩,⟨⟨(R u71 Z368 71),Z5023,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1060,Z6815,Z1060,Z1060⟩,⟨Z2136,(R Z7607 u40 40),Z2136,Z2136⟩,Z3521⟩,⟨⟨(R u28 Z558 28),(R Z5261 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1271 121),Z7016,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7732,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5457 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7276,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u56 Z2667 56),Z4558⟩⟩,⟨⟨⟨Z267,(R Z4876 u112 112),Z267,Z267⟩,⟨Z964,Z6713,Z964,Z964⟩,⟨Z1924,(R Z7480 u40 40),Z1924,Z1924⟩,Z3326⟩,⟨⟨Z436,Z5077,Z436,Z436⟩,⟨(R (R Z1102 u30 30) u54 54),Z6857,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2198,Z7637,Z2198,Z2198⟩,Z3614⟩,⟨⟨Z590,(R Z5294 u112 112),Z590,Z590⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7089,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2415 63),Z7784,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4020⟩,⟨⟨(R u71 Z751 71),(R Z5490 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z7301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2758,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4915,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z985 28),Z6758,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2010 71),Z7513,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3388⟩,⟨⟨Z485,Z5111,Z485,Z485⟩,⟨(R u7 Z1146 7),Z6887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2238,Z7675,Z2238,Z2238⟩,Z3756⟩,⟨⟨Z628,Z5364,Z628,Z628⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7193,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u57 Z2518 57),Z7806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4162 u112 112)⟩,⟨⟨Z811,Z5711,Z811,Z811⟩,⟨Z1746,Z7373,Z1746,Z1746⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29305 ok29305)
