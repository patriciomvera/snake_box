import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25990 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053962168901124186) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 119859653066816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130517866820010022) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 9887652990688889487364) (lf 125354526933016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174669997) (lf 1035951066443415636) (lf 16174669997) (lf 16174669997)) (node (lf 14430134423) (lf 828753600296828940) (lf 14430134423) (lf 14430134423)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 900818887158333492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 8855473108646722584676) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025195727) (lf 8781650082664010203198) (lf 123710025195727) (lf 123710025195727)) (lf 3244351)) (node (node (lf 103364831690900) (lf 8855419040162426601526) (lf 103364831690900) (lf 103364831690900)) (node (lf 14430052547) (lf 1130517865612050452) (lf 14430052547) (lf 14430052547)) (lf 8121016421) (lf 1035911486507892760))) (node (node (node (lf 1335443) (lf 15704612970) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1008916274136907848) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 138002266783818) (lf 16040845519) (lf 16040845519)) (lf 8121147447)) (node (node (lf 113261375783050) (lf 1008900880973905964) (lf 113261375783050) (lf 113261375783050)) (node (lf 3959857203) (lf 15704342612) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 7969849206241004863510) (lf 53332287332377) (lf 53332287332377)) (lf 3277077)) (node (node (lf 48929945346069) (lf 117659824472116) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548469) (lf 136355146301546) (lf 1548469) (lf 1548469)) (lf 141302345490641) (lf 3178833)) (node (node (lf 53330676293657) (lf 1116998268757737530) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 1130517865746268182) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962027) (lf 100059450884103))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 8486511190180933402696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206673) (lf 1130517869235929162) (lf 15101206673) (lf 15101206673)) (lf 1121531563521802424)) (node (node (lf 1712273) (lf 9150566939844758159404) (lf 1712273) (lf 1712273)) (node (lf 9002857885867424759972) (lf 136353804124246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 855785095410728998) (lf 136903762043033) (lf 136903762043033)) (lf 3277089)) (node (node (lf 119309428007063) (lf 9150666023434607001652) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575609) (lf 138001058430984) (lf 12953575609) (lf 12953575609)) (lf 7181459523) (lf 3514795)) (node (node (lf 2885984291) (lf 1117012562409111610) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1130493677161185312) (lf 119310502109321) (lf 119310502109321)) (lf 1941677) (lf 128652189450298))) (node (node (node (lf 9740205143286557491204) (lf 10201235480) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (node (lf 5704933397) (lf 828750301493461000) (lf 5704933397) (lf 5704933397)) (lf 17249018049)) (node (node (lf 29138736029715) (lf 136350985551916) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 8486529217773582450784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 1071961177267748926) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 10404368998033136959498) (lf 9150485880549023481910) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 134702523580428) (lf 14161633475) (lf 14161633475)) (lf 125909316706469) (lf 3375481)) (node (node (lf 15369281699) (lf 7896107289032050409536) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478159274122) (lf 1130534359092019232) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584211025) (lf 117653516222475)))) (node (node (node (node (lf 155659) (lf 1026943867054456839) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 9150593972437638709312) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (lf 2056403)) (node (node (lf 11610988677) (lf 128653061865496) (lf 11610988677) (lf 11610988677)) (node (lf 1581229) (lf 15033172052) (lf 1581229) (lf 1581229)) (node (lf 53332287348821) (lf 828753600833699860) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 100615582834835) (lf 8855337974269622157364) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614280857) (lf 9150639028225121796196) (lf 136901614280857) (lf 136901614280857)) (lf 123160269373654) (lf 3440961)) (node (node (lf 2214846491) (lf 9150593966940080570422) (lf 2214846491) (lf 2214846491)) (node (lf 15503909065) (lf 1103469879702585366) (lf 15503909065) (lf 15503909065)) (lf 8121016393) (lf 810742494416699403))) (node (node (node (lf 872488965) (lf 774702704428941336) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1080973869248577608) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540187664) (lf 134705074077790) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16712130791)) (node (node (lf 5435957261) (lf 900814489111822380) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 972878684917268506) (lf 66526963769417) (lf 66526963769417)) (lf 3227927)) (node (node (lf 18143619751945) (lf 8412724202890844700724) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 1103464381204840456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709622460577) (lf 3293521)) (node (node (lf 87046201075363972919787536) (lf 1035937872303685690) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973352521) (lf 1130534358420930582) (lf 5973352521) (lf 5973352521)) (lf 9224444023324234301610) (lf 100064886947894))) (node (node (node (lf 13221601413) (lf 8265042148516679974936) (lf 13221601413) (lf 13221601413)) (node (lf 164929764409380) (lf 123158724870216) (lf 164929764409380) (lf 164929764409380)) (node (lf 132505178546321) (lf 1130525566220091472) (lf 132505178546321) (lf 132505178546321)) (lf 2105595)) (node (node (lf 1812127763) (lf 8486529189186280128556) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 8855446081551400173658) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903761928345) (lf 972878685722574886) (lf 136903761928345) (lf 136903761928345)) (lf 3309861)) (node (node (lf 119307280490633) (lf 1053942375476838454) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526433) (lf 1130514566271811592) (lf 12953526433) (lf 12953526433)) (lf 15369789635) (lf 3228009)) (node (node (lf 12013838499) (lf 1080987063388209210) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1130496975696117792) (lf 58829979639883) (lf 58829979639883)) (lf 132507192090855) (lf 1138746))) (node (node (node (lf 10268844169) (lf 8855401009271242670104) (lf 10268844169) (lf 10268844169)) (node (lf 1433771) (lf 1008923970718318676) (lf 1433771) (lf 1433771)) (node (lf 12544182333624451366932) (lf 909828288926007304) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1157561459784024256)) (node (node (lf 10182981044251920580612) (lf 8855256909476329340980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 936859785516154954) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3424565)) (node (node (lf 119857170497674) (lf 1026920777310175286) (lf 119857170497674) (lf 119857170497674)) (node (lf 11953868501719538221060) (lf 1130517865075179532) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1099004218327990436) (lf 3539321)) (node (node (lf 11611185285) (lf 8486403099391829803072) (lf 11611185285) (lf 11611185285)) (node (lf 15906463941) (lf 138001058660388) (lf 15906463941) (lf 15906463941)) (lf 17248952529) (lf 125351037140999)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 125357211287616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1712335) (lf 1130517867088445482) (lf 1712335) (lf 1712335)) (lf 1728691)) (node (node (lf 647215) (lf 7379508371979579588652) (lf 647215) (lf 647215)) (node (lf 16174817453) (lf 1117018059967332436) (lf 16174817453) (lf 16174817453)) (node (lf 53332287348809) (lf 7674701299961603538964) (lf 53332287348809) (lf 53332287348809)) (lf 3162383)) (node (node (lf 100065759912082) (lf 1008905279020630068) (lf 100065759912082) (lf 100065759912082)) (node (lf 9150449853405433594008) (lf 136354743648356) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1843297) (lf 3195205)) (node (node (lf 2080595991) (lf 8855464076158700388406) (lf 2080595991) (lf 2080595991)) (node (lf 117661570236610) (lf 1103473178237517846) (lf 117661570236610) (lf 117661570236610)) (lf 8121098313) (lf 1116987273641295883))) (node (node (node (lf 1409392645) (lf 8855247886883911794712) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8855401035659521736776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 1130514569895690302) (lf 15101206735) (lf 15101206735)) (lf 16577781943)) (node (node (lf 9731940489) (lf 109962706092076) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 123159664394326) (lf 169328347856932) (lf 169328347856932)) (node (lf 103971162662587912732344344) (lf 936849888300892192) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162395)) (node (node (lf 88520954929301) (lf 8486529193584326639668) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466734) (lf 1130491476527284232) (lf 12886466734) (lf 12886466734)) (lf 1013431976446263456) (lf 3359063)) (node (node (lf 12953329809) (lf 123151745450042) (lf 12953329809) (lf 12953329809)) (node (lf 14027399365) (lf 134702523695130) (lf 14027399365) (lf 14027399365)) (lf 15906726117) (lf 1116992772475125814))) (node (node (node (lf 7231862348606289805445) (lf 9150485864056349065240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 9150611991234194735176) (lf 11611234469) (lf 11611234469)) (node (lf 5839151171) (lf 1130534362850115672) (lf 5839151171) (lf 5839151171)) (lf 2105581)) (node (node (lf 14161191059) (lf 8855473077860397006892) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 8855473103149164445786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117012018962432152) (lf 972878685991010346) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260711)) (node (node (lf 6789122479188201341064) (lf 8633941017687197483062) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3539307)) (node (node (lf 15235113123) (lf 1117018059967332410) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 1130507970812559392) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 131407411994831) (lf 1008911878976176192))) (node (node (node (lf 221195) (lf 8412724187497681911832) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1117010363385823316) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7969849198544423469064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 10268876933) (lf 1080962874132086836) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297269) (lf 126458870415456) (lf 136901614297269) (lf 136901614297269)) (node (lf 794709) (lf 1071971072872398928) (lf 794709) (lf 794709)) (lf 3359031)) (node (node (lf 10403094669) (lf 1116992771199762486) (lf 10403094669) (lf 10403094669)) (node (lf 125907571876035) (lf 1130485979774369812) (lf 125907571876035) (lf 125907571876035)) (lf 7449927719) (lf 3383707)) (node (node (lf 15369281669) (lf 963875879145603136) (lf 15369281669) (lf 15369281669)) (node (lf 14027366541) (lf 1103512761596231716) (lf 14027366541) (lf 14027366541)) (lf 679987) (lf 131950724382804)))) (node (node (node (node (lf 1597573) (lf 15301640203) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 8855491103254022799424) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 134702926594110) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 1695889) (lf 8855247897879028072492) (lf 1695889) (lf 1695889)) (node (lf 1974417) (lf 1117019159478976596) (lf 1974417) (lf 1974417)) (node (lf 48934106505241) (lf 8191120063133374562326) (lf 48934106505241) (lf 48934106505241)) (lf 3293455)) (node (node (lf 117659959222418) (lf 1116991671688134708) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 131956831289446) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510223393) (lf 3162443)) (node (node (lf 6375596055) (lf 128655075131446) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178882) (lf 134702523662358) (lf 126458200178882) (lf 126458200178882)) (lf 1630363545429098538) (lf 98961684070411))) (node (node (node (lf 4630683653) (lf 8855256894083166552088) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 8486484168583169130568) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206729) (lf 1103512763341062206) (lf 15101206729) (lf 15101206729)) (lf 141303956054201)) (node (node (lf 1187977) (lf 1080958476085788716) (lf 1187977) (lf 1187977)) (node (lf 101716973740181) (lf 8855473100950141190230) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 855785095276511268) (lf 136904298930391) (lf 136904298930391)) (lf 3326235)) (node (node (lf 88520954929289) (lf 8855473082258443518004) (lf 88520954929289) (lf 88520954929289)) (node (lf 21475369022) (lf 1130494775062216712) (lf 21475369022) (lf 21475369022)) (lf 1859683) (lf 3211615)) (node (node (lf 123708011454617) (lf 136347495596090) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399305) (lf 1130517866014703642) (lf 14027399305) (lf 14027399305)) (lf 1974509) (lf 9328820282))) (node (node (node (lf 1122313) (lf 1026904284635758616) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 9150620998433449492552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (lf 1941693)) (node (node (lf 12013756563) (lf 9150638997438796218412) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 128657491050586) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376087579) (lf 7969849217236121141290) (lf 6376087579) (lf 6376087579)) (lf 3309867)) (node (node (lf 7969822190145161576584) (lf 8043681236124437119030) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15235326147) (lf 1130484879725854732) (lf 15235326147) (lf 15235326147)) (lf 1876069) (lf 3359091)) (node (node (lf 10773348923200854310916) (lf 15704342586) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 1130517866417356832) (lf 14698504387) (lf 14698504387)) (lf 1080995317913600174) (lf 109956800512007))) (node (node (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1080983764853276756) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 8191237149027105013768) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 810731505810817156) (lf 8633941016587685855284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 9150666047623862812768) (lf 12416639129) (lf 12416639129)) (node (lf 105784551419033653416149022) (lf 7969876249829001691198) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 12684894357) (lf 117659958689846) (lf 12684894357) (lf 12684894357)) (node (lf 125907571875973) (lf 1130496974890811412) (lf 125907571875973) (lf 125907571875973)) (lf 16040911015) (lf 83572212531224)) (node (node (lf 1368103) (lf 1116998268757901376) (lf 1368103) (lf 1368103)) (node (lf 114362766885004) (lf 138001058676774) (lf 114362766885004) (lf 114362766885004)) (lf 2007267) (lf 14362435670))))) (node (node (node (node (node (lf 286725) (lf 1080983766665396314) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 8412724209487914467392) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1130522264866586662) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 1206973497100812292) (lf 8855473066865280729112) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581231) (lf 1053965465221333076) (lf 1581231) (lf 1581231)) (node (lf 14967038103) (lf 855785093665898508) (lf 14967038103) (lf 14967038103)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 8043681235024925491252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136902151184565) (lf 9150621013826612281444) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025162959) (lf 7674755369545411149892) (lf 123710025162959) (lf 123710025162959)) (lf 3350935)) (node (node (lf 103364831690892) (lf 119858981978166) (lf 103364831690892) (lf 103364831690892)) (node (lf 15503794371) (lf 1130534358286712852) (lf 15503794371) (lf 15503794371)) (lf 6913040457) (lf 1053925882802143243))) (node (node (node (lf 1597587) (lf 16643981323) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 1026930672914825288) (lf 1515657) (lf 1515657)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 1187857) (lf 1116987273641410604) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1117024657037197396) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 828753601236353050) (lf 66526426865737) (lf 66526426865737)) (lf 3326229)) (node (node (lf 18143619768329) (lf 8265123228703135580212) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548461) (lf 136355548954736) (lf 1548461) (lf 1548461)) (lf 123710025113761) (lf 3211601)) (node (node (lf 10625612834976808763408) (lf 109956800512058) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5973286981) (lf 1103500666028621846) (lf 5973286981) (lf 5973286981)) (lf 131407411765419) (lf 864791188308672523))) (node (node (node (lf 13221568645) (lf 900803493995544600) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 8634085142770878251080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948497) (lf 1130522267282505802) (lf 16174948497) (lf 16174948497)) (lf 1153058410180837560)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8412724223781565628506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 882806693175001126) (lf 136904298930377) (lf 136904298930377)) (lf 3326241)) (node (node (lf 88520954912905) (lf 131953475846196) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575585) (lf 1130507969201946632) (lf 12953575585) (lf 12953575585)) (lf 7181459491) (lf 3391845)) (node (node (lf 2886000675) (lf 14630469690) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013001) (lf 1103473178908606496) (lf 119311039013001) (lf 119311039013001)) (lf 1957999) (lf 131948912001035))) (node (node (node (lf 9740205143287027277830) (lf 8265105198911463276568) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 9150666034429723279432) (lf 4228243495) (lf 4228243495)) (node (lf 5973385237) (lf 828753600028393480) (lf 5973385237) (lf 5973385237)) (lf 17248952545)) (node (node (lf 46732801122323) (lf 7379517383576880857140) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 8634103170363527299168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 909834889216999492) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522861)) (node (node (lf 10404369013426501148682) (lf 109963377180726) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15235375299) (lf 138001058463756) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 3408249)) (node (node (lf 125905692565667) (lf 8043681241621995257920) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027415749) (lf 1103473179177041956) (lf 14027415749) (lf 14027415749)) (lf 141303419363537) (lf 117657073008724)))) (node (node (node (node (lf 286739) (lf 1026943867054456843) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 123158187999296) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 138001058709546) (lf 7449731147) (lf 7449731147)) (lf 2056371)) (node (node (lf 1155205) (lf 9150666008041444212760) (lf 1155205) (lf 1155205)) (node (lf 1417361) (lf 1035953265466703956) (lf 1417361) (lf 1417361)) (node (lf 48934106603593) (lf 936849887495585812) (lf 48934106603593) (lf 48934106603593)) (lf 3260685)) (node (node (lf 118207768879251) (lf 9150485879449511854132) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 128658162139236) (lf 12953526425) (lf 12953526425)) (lf 123160269373646) (lf 3522881)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (node (lf 15503843523) (lf 1130491477466808342) (lf 15503843523) (lf 15503843523)) (lf 8121098341) (lf 94561892663307))) (node (node (node (lf 1409359877) (lf 8855211858086892765208) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 1117002666804412488) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716473473078771728) (lf 138003608961118) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130775)) (node (node (lf 2214731785) (lf 8265042159511796252716) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8412724221582542372950) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 999900282681540634) (lf 53332287234073) (lf 53332287234073)) (lf 3277079)) (node (node (lf 48930482233365) (lf 8486511179185817124916) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372719) (lf 1130485978969063432) (lf 106115691372719) (lf 106115691372719)) (lf 141302345441441) (lf 3342673)) (node (node (lf 10805780625) (lf 1080973869248479290) (lf 10805780625) (lf 10805780625)) (node (lf 48933703852041) (lf 1130491477735243802) (lf 48933703852041) (lf 48933703852041)) (lf 9224435015574619766954) (lf 1008906381418037302))) (node (node (node (lf 11074183301) (lf 8412616101106624823320) (lf 11074183301) (lf 11074183301)) (node (lf 164929764409356) (lf 8486529204579442917448) (lf 164929764409356) (lf 164929764409356)) (node (lf 8855446076609906933904) (lf 1103512764549021776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056429)) (node (node (lf 10134659219) (lf 8634103141776224976940) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 999900283486847014) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162407)) (node (node (lf 119309428007061) (lf 1080963973643714614) (lf 119309428007061) (lf 119309428007061)) (node (lf 17248559265) (lf 1103496267042521096) (lf 17248559265) (lf 17248559265)) (lf 15369789603) (lf 3359083)) (node (node (lf 15235063971) (lf 1117015860944044090) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 134702523744288) (lf 58829979607107) (lf 58829979607107)) (lf 132507192090831) (lf 900825487919087680))) (node (node (node (lf 13490135177) (lf 9150548914451132366872) (lf 13490135177) (lf 13490135177)) (node (lf 1433767) (lf 1026938369496236116) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 936849886690279432) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 10268876947) (lf 100067638165556) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719541) (lf 8634112177562782056544) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 972888582535184458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473717)) (node (node (lf 10805797013) (lf 1035927976699134006) (lf 10805797013) (lf 10805797013)) (node (lf 11953940559313576148996) (lf 1103500665357533196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 15369347237) (lf 8855337980866691924032) (lf 15369347237) (lf 15369347237)) (node (lf 13624713357) (lf 1130507971080994852) (lf 13624713357) (lf 13624713357)) (lf 1153054011731837136) (lf 125351037141003)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 8634112159970596012096) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 1130522265135022122) (lf 14966989007) (lf 14966989007)) (lf 9224480056518695862450)) (node (node (lf 81605370723245044590002182) (lf 8043591158634331406380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174653585) (lf 15301640276) (lf 16174653585) (lf 16174653585)) (node (lf 66526963769431) (lf 828750302432985110) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 117657945956498) (lf 1026919677798547508) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638576050203) (lf 8855491124144743727206) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3227973)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 126457663258818) (lf 1130494776001740822) (lf 126457663258818) (lf 126457663258818)) (lf 1621361844068057160) (lf 1116987274916986924))) (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 9150548940839411433544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948559) (lf 1130517868430622782) (lf 16174948559) (lf 16174948559)) (lf 16577650871)) (node (node (lf 10805715085) (lf 981879282807242796) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 8486529212276024311894) (lf 169328347856916) (lf 169328347856916)) (node (lf 103972048106303450790821912) (lf 972878685319921696) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195163)) (node (node (lf 84122774184073) (lf 8855464075059188760628) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 1103472077786349576) (lf 105565935550638) (lf 105565935550638)) (lf 1153045214564909216) (lf 3408215)) (node (node (lf 15100813457) (lf 125351037141050) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 138001058578458) (lf 14564270277) (lf 14564270277)) (lf 1941739) (lf 12214951990))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (node (lf 11611234445) (lf 125357748158536) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 1130534363252768862) (lf 14698602707) (lf 14698602707)) (lf 2105533)) (node (node (lf 10403111059) (lf 9150620983040286703660) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 9150621008329054142554) (lf 101717107957911) (lf 101717107957911)) (node (lf 9150593986187843141784) (lf 1071957877793341482) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3309863)) (node (node (lf 7969714099905612644488) (lf 105565330604086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 1130525561388253192) (lf 1614019) (lf 1614019)) (lf 15772442819) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 15301640250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1103489671583268896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407411994799) (lf 1026926274868150283))) (node (node (node (lf 352267) (lf 8486511163792654336024) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 14362001492) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 7453367386077380771848) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293443)) (node (node (lf 12147957909) (lf 12080070708) (lf 12147957909) (lf 12147957909)) (node (lf 12953526455) (lf 8855491120846208843872) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 999917876880851032) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 12684845205) (lf 12214501430) (lf 12684845205) (lf 12684845205)) (node (lf 15369543875) (lf 1103469879568367636) (lf 15369543875) (lf 15369543875)) (lf 16040911075) (lf 774702701744422923)) (node (node (lf 125906229502117) (lf 1008911876090396736) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513037) (lf 1130534359360454692) (lf 15906513037) (lf 15906513037)) (lf 1666396739890462770) (lf 136347495596043)))) (node (node (node (node (lf 1204363) (lf 15435874315) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 128655746220096) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 138001461477438) (lf 16040714443) (lf 16040714443)) (lf 2023543)) (node (node (lf 1433739) (lf 98967589650476) (lf 1433739) (lf 1433739)) (node (lf 16174817425) (lf 15435874388) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882073) (lf 855785094336987158) (lf 66526426882073) (lf 66526426882073)) (lf 3178773)) (node (node (lf 1253401) (lf 12080283700) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 136354877866086) (lf 12953559221) (lf 12953559221)) (lf 53332287299617) (lf 3195211)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 138001058545686) (lf 1646665) (lf 1646665)) (lf 1630361895557480490) (lf 1116991671687872523))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 9150566955237920948296) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948553) (lf 1130534361105285182) (lf 16174948553) (lf 16174948553)) (lf 1153058410315284696)) (node (node (lf 14026940553) (lf 1116987273641623596) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 936849888569327652) (lf 123709622509721) (lf 123709622509721)) (lf 3178785)) (node (node (lf 101715631349911) (lf 9150620987438333214772) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223028256) (lf 1103475376321282056) (lf 175926223028256) (lf 175926223028256)) (lf 6913040483) (lf 3277151)) (node (node (lf 1008911880453030032) (lf 688186) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14564270217) (lf 1130525562596212762) (lf 14564270217) (lf 14564270217)) (lf 16175177901) (lf 119856096297018))) (node (node (node (lf 9739988966106397196292) (lf 1035911484024717336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 828747002958528520) (lf 14698569875) (lf 14698569875)) (lf 1153058959936815292)) (node (node (lf 14161240211) (lf 128654404042796) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9150666044325327929434) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 936853188446388286) (lf 6107521051) (lf 6107521051)) (lf 3375405)) (node (node (lf 7969822190145161560200) (lf 8265042165009354391606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 1130488178260787212) (lf 1663171) (lf 1663171)) (lf 6778806309) (lf 3391859)) (node (node (lf 10773348927598900822020) (lf 1117024657037197370) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772246211) (lf 1103500666699710496) (lf 15772246211) (lf 15772246211)) (lf 1080995317645164718) (lf 109960491597896))) (node (node (node (lf 1400971) (lf 8486529178191163850776) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1117012562409111636) (lf 16040583343) (lf 16040583343)) (node (lf 16577667287) (lf 7674755336560062316552) (lf 16577667287) (lf 16577667287)) (lf 3178761)) (node (node (lf 1237015) (lf 8855301945472603127860) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 7969903271426765963326) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 12684894349) (lf 8265123229802647207990) (lf 12684894349) (lf 12684894349)) (node (lf 15369543813) (lf 134702523645972) (lf 15369543813) (lf 15369543813)) (lf 16577781927) (lf 981868290979348504)) (node (node (lf 10846928735012479320070) (lf 12885590080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129756332376204) (lf 1130507971215212582) (lf 129756332376204) (lf 129756332376204)) (lf 2007251) (lf 1008926172627337306))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111563) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8486511185782886891584) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1130525563401519142) (lf 6376005711) (lf 6376005711)) (lf 2023603)) (node (node (lf 9887652990688889487364) (lf 126454038577176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1974447) (lf 1080987063388209236) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 936849886958714892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 84023517546408279848181766) (lf 8265042163909842763828) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 126459138850916) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099727) (lf 7969930296323065118788) (lf 122610245099727) (lf 122610245099727)) (lf 3375425)) (node (node (lf 103364428988556) (lf 8486511180285328752694) (lf 103364428988556) (lf 103364428988556)) (node (lf 14430101705) (lf 1103466581167652886) (lf 14430101705) (lf 14430101705)) (lf 8121098343) (lf 1080947482781679640))) (node (node (node (lf 1597603) (lf 16644137080) (lf 1597603) (lf 1597603)) (node (lf 101166211170440) (lf 1035937872303784008) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396716473473078771784) (lf 138002669437008) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7986798647)) (node (node (lf 1140957193) (lf 8633941012189639344172) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 16107044948) (lf 12282405043) (lf 12282405043)) (node (lf 48933972287513) (lf 882806692369694746) (lf 48933972287513) (lf 48933972287513)) (lf 3162391)) (node (node (lf 48930482233367) (lf 8855419039062914973748) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1130480481410842632) (lf 1564735) (lf 1564735)) (lf 141302345490593) (lf 3244369)) (node (node (lf 10625756950164884619280) (lf 1008916274136809530) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 1130522263792844822) (lf 48933166948361) (lf 48933166948361)) (lf 9224444023324234498250) (lf 900819990360948790))) (node (node (node (lf 10000375941) (lf 7896107267041817853976) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8855446071655795523656) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1130525565817438282) (lf 132506252353737) (lf 132506252353737)) (lf 2056427)) (node (node (lf 1543675923) (lf 8855446056262632734764) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 8486511200076538052698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 909828290939273254) (lf 123709622395033) (lf 123709622395033)) (lf 3178789)) (node (node (lf 101715631349909) (lf 136351522422836) (lf 101715631349909) (lf 101715631349909)) (node (lf 17248559295) (lf 1103489669972656136) (lf 17248559295) (lf 17248559295)) (lf 15504023779) (lf 3457381)) (node (node (lf 11208532131) (lf 1026943867054456890) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 1130494776672829472) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129856929895) (lf 136347495383051))) (node (node (node (lf 10268778629) (lf 8412679151501408124952) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 7010528434717234380808) (lf 48933972254741) (lf 48933972254741)) (lf 17248952513)) (node (node (lf 46732801155093) (lf 8486322028001467220020) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 8855464099248444571744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 936856486981271620) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375413)) (node (node (lf 85232590957989897410068490) (lf 981884780365381686) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1130507969470382092) (lf 1613893) (lf 1613893)) (lf 1099008066820260036) (lf 3424633)) (node (node (lf 125906229436579) (lf 8265042170506912530496) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906513099) (lf 1130496975964553252) (lf 15906513099) (lf 15906513099)) (lf 16175194321) (lf 119856096297044)))) (node (node (node (node (lf 548883) (lf 1026943869671735392) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 8486529200181396406336) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130507971483648042) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 11610988677) (lf 131951596797976) (lf 11610988677) (lf 11610988677)) (node (lf 1974445) (lf 1053967664244621396) (lf 1974445) (lf 1974445)) (node (lf 66526426882133) (lf 972878684514615316) (lf 66526426882133) (lf 66526426882133)) (lf 3293453)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711688377) (lf 9150666049822886068324) (lf 16711688377) (lf 16711688377)) (lf 123160269340878) (lf 3547567)) (node (node (lf 4228128799) (lf 8486529194683838267446) (lf 4228128799) (lf 4228128799)) (node (lf 15503909059) (lf 1103472078725873686) (lf 15503909059) (lf 15503909059)) (lf 7584129097) (lf 94567328596012))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 13422461000) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298454544) (lf 134706147819630) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130743)) (node (node (lf 5435957257) (lf 8486403088396713525292) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8855446079352376918102) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 7674728324857902694426) (lf 66526963769369) (lf 66526963769369)) (lf 3293463)) (node (node (lf 48929945329673) (lf 8855446060660679245876) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550638) (lf 1130488177992351752) (lf 105565935550638) (lf 105565935550638)) (lf 141302345375905) (lf 3391829)) (node (node (lf 12953329817) (lf 1117002666804314170) (lf 12953329817) (lf 12953329817)) (node (lf 5436416009) (lf 1130493676758532122) (lf 5436416009) (lf 5436416009)) (lf 9224444022773874507946) (lf 1026920777309929483))) (node (node (node (lf 13221666949) (lf 8486403077401597247512) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 8634103157169387765832) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 1130534362313244752) (lf 1728595) (lf 1728595)) (lf 2056381)) (node (node (lf 10403094675) (lf 9150611975841031946284) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1071957877524906022) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211559)) (node (node (lf 119307817394313) (lf 12214288438) (lf 119307817394313) (lf 119307817394313)) (node (lf 9445602264933595545760) (lf 1130517864806744072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15772475619) (lf 3391851)) (node (node (lf 11476983971) (lf 15033172026) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 138001058627616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 132507192090799) (lf 105558753935371))) (node (node (node (lf 900803498022609028) (lf 8855419023669752184856) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1564847) (lf 1035945568885194836) (lf 1564847) (lf 1564847)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 99516071190675) (lf 900818886352912436) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 8855473106447699329120) (lf 12416639157) (lf 12416639157)) (node (lf 794715) (lf 972891881070067792) (lf 794715) (lf 794715)) (lf 3506485)) (node (node (lf 10805797005) (lf 1053942375477051446) (lf 10805797005) (lf 10805797005)) (node (lf 11953940565910847266820) (lf 1130534357749841932) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1099008066820014244) (lf 3219847)) (node (node (lf 12148056197) (lf 9150485886046581620800) (lf 12148056197) (lf 12148056197)) (node (lf 15906463885) (lf 1103489671851704356) (lf 15906463885) (lf 15906463885)) (lf 974899) (lf 125353654517844)))) (node (node (node (node (lf 1204357) (lf 1080989262411497483) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 8855473088855513284672) (lf 12416508069) (lf 12416508069)) (node (lf 16040730831) (lf 1130525563669954602) (lf 16040730831) (lf 16040730831)) (lf 2040053)) (node (node (lf 1187979) (lf 8264952087519248678956) (lf 1187979) (lf 1187979)) (node (lf 1581201) (lf 1053968763756265556) (lf 1581201) (lf 1581201)) (node (lf 53332287348761) (lf 828753600967917590) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 963870386017198226) (lf 1035926877187506228) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414164371814629418) (lf 128658296356966) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690018337) (lf 3260741)) (node (node (lf 6375596059) (lf 8855473083357955145782) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 1103475377260806166) (lf 126458200129730) (lf 126458200129730)) (lf 1925227) (lf 819754091852234763))) (node (node (node (lf 4630618117) (lf 7379517368183718068248) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573321) (lf 1130522266477199422) (lf 123709085573321) (lf 123709085573321)) (lf 2039929)) (node (node (lf 1187981) (lf 1008900880974118956) (lf 1187981) (lf 1187981)) (node (lf 169328347742228) (lf 8855464093750886432854) (lf 169328347742228) (lf 169328347742228)) (node (lf 103972048137830297449857048) (lf 999900283084193824) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3244315)) (node (node (lf 101715094462613) (lf 9150611980239078457396) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819284142) (lf 1130493675550572552) (lf 12819284142) (lf 12819284142)) (lf 1153045214564843680) (lf 3277145)) (node (node (lf 15101075617) (lf 126450682986554) (lf 15101075617) (lf 15101075617)) (node (lf 13490495625) (lf 1130507970409906202) (lf 13490495625) (lf 13490495625)) (lf 15906726061) (lf 105557411708939))) (node (node (node (lf 188423) (lf 963853888913047576) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 8634112164368642523208) (lf 15906218155) (lf 15906218155)) (node (lf 14430134467) (lf 828743704423596040) (lf 14430134467) (lf 14430134467)) (lf 2007277)) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454455960) (lf 7231979454286396899370) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162411)) (node (node (lf 7969822190145161576596) (lf 900819986669961270) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 1103512759717183496) (lf 13624713411) (lf 13624713411)) (lf 15772442787) (lf 3309935)) (node (node (lf 1351717) (lf 1080990361923141690) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 1130514567882424352) (lf 14698537163) (lf 14698537163)) (lf 1080995317913796814) (lf 1116998270033264704))) (node (node (node (lf 614411) (lf 8855446045267516456984) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1026940568519524436) (lf 16040452267) (lf 16040452267)) (node (lf 14564384979) (lf 7674728314962298044424) (lf 14564384979) (lf 14564384979)) (lf 3318163)) (node (node (lf 99516071190661) (lf 7379562419573154644020) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 9150639026026098540640) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690034775) (lf 1071975470918910040) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 12684845197) (lf 8486466144289054965814) (lf 12684845197) (lf 12684845197)) (node (lf 15369576645) (lf 1130491477332590612) (lf 15369576645) (lf 15369576645)) (lf 15504007335) (lf 83566776221707)) (node (node (lf 125906229436549) (lf 1026926274868314176) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906414733) (lf 1130496976098770982) (lf 15906414733) (lf 15906414733)) (lf 2023669) (lf 136348770959444)))) (node (node (node (node (lf 1335435) (lf 1117021358502264843) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 136352327729216) (lf 1515685) (lf 1515685)) (node (lf 1827023) (lf 134703329247300) (lf 1827023) (lf 1827023)) (lf 8121147495)) (node (node (lf 1695883) (lf 100067101294636) (lf 1695883) (lf 1695883)) (node (lf 1080969475363537040) (lf 1080992560946430036) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 53332287332425) (lf 936849887629803542) (lf 53332287332425) (lf 53332287332425)) (lf 3195157)) (node (node (lf 18143619768341) (lf 8412679166894570913844) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581245) (lf 9150666053121420951658) (lf 1581245) (lf 1581245)) (lf 123710025179345) (lf 3244363)) (node (node (lf 1318945) (lf 136351656640566) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 1130507970141470742) (lf 48933703852101) (lf 48933703852101)) (lf 131407546245347) (lf 1116991672963498036))) (node (node (node (lf 9463472261) (lf 1080947480969297944) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 119860189937736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399313) (lf 1103500669115629636) (lf 14027399313) (lf 14027399313)) (lf 1153058410315284664)) (node (node (lf 1319057) (lf 11543412780) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 8855491115348650704982) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 972878685588357156) (lf 136903762043081) (lf 136903762043081)) (lf 3211553)) (node (node (lf 119307817394327) (lf 126455917625396) (lf 119307817394327) (lf 119307817394327)) (node (lf 21475368992) (lf 1130496974085505032) (lf 21475368992) (lf 21475368992)) (lf 7181475939) (lf 3318163)) (node (node (lf 1335331) (lf 14362001466) (lf 1335331) (lf 1335331)) (node (lf 119311039013061) (lf 1130534358689366042) (lf 119311039013061) (lf 119311039013061)) (lf 1941733) (lf 123154631229498))) (node (node (node (lf 79791760533807327459983364) (lf 1080947480969510936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 8855491107652069310536) (lf 3154468903) (lf 3154468903)) (node (lf 5973385299) (lf 7231817306008113594376) (lf 5973385299) (lf 5973385299)) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 9150666019036560490540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 972881985465417790) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 1269787) (lf 8486403093894271664182) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1130491476795719692) (lf 1728707) (lf 1728707)) (lf 6778560549) (lf 3539315)) (node (node (lf 11611185315) (lf 16643981370) (lf 11611185315) (lf 11611185315)) (node (lf 15772377291) (lf 1130522264463933472) (lf 15772377291) (lf 15772377291)) (lf 1076488969238724782) (lf 981894679258415176))) (node (node (node (lf 1663115) (lf 8855464059666025971736) (lf 1663115) (lf 1663115)) (node (lf 1433773) (lf 14630469716) (lf 1433773) (lf 1433773)) (node (lf 14564384919) (lf 7969930263337716285448) (lf 14564384919) (lf 14564384919)) (lf 3211529)) (node (node (lf 47832447000599) (lf 9150449850652492824628) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913148743045081579550) (lf 7969930293024530235454) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 12684796045) (lf 8486484158687564480566) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 138001058529300) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108016365720846502) (lf 1026904284635267083)) (node (node (lf 10847144907794593103878) (lf 117660629778496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129755929673868) (lf 1130514568285077542) (lf 129755929673868) (lf 129755929673868)) (lf 2007219) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155655) (lf 14630871130) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 8855446067257749012544) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 1103512761730449446) (lf 7449747535) (lf 7449747535)) (lf 2056419)) (node (node (lf 1187981) (lf 8855491081263790243864) (lf 1187981) (lf 1187981)) (node (lf 16174817455) (lf 1117015860944044116) (lf 16174817455) (lf 16174817455)) (node (lf 1777753) (lf 828744804740546580) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 8486403092794760036404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 8855491123045232099428) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708973774) (lf 8191291225207982391364) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408193)) (node (node (lf 103364831641740) (lf 8855446061760190873654) (lf 103364831641740) (lf 103364831641740)) (node (lf 15503843529) (lf 1130488178931875862) (lf 15503843529) (lf 15503843529)) (lf 7584145481) (lf 10201686040))) (node (node (node (lf 873787397950750852) (lf 774702702684110872) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1400875) (lf 1053952271081701448) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 134704671424600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986667575)) (node (node (lf 2214731789) (lf 9150449846254446313516) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 16643981396) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 936849887898239002) (lf 66526426865689) (lf 66526426865689)) (lf 3211543)) (node (node (lf 48929945346057) (lf 119858847760436) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 1103463281693196296) (lf 35738356244535) (lf 35738356244535)) (lf 141302345441489) (lf 3260753)) (node (node (lf 10625756967207516225552) (lf 1026930672914726970) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899512329) (lf 1130525562327777302) (lf 4899512329) (lf 4899512329)) (lf 9224444023324234498218) (lf 100061195714571))) (node (node (node (lf 11074117765) (lf 8043681219631762702360) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 1130534361910591562) (lf 123709085524113) (lf 123709085524113)) (lf 2056411)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 8634085152666482901082) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 936849888703545382) (lf 136904298930329) (lf 136904298930329)) (lf 3227941)) (node (node (lf 119307817394325) (lf 981884780365168694) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953559201) (lf 1103492968507588616) (lf 12953559201) (lf 12953559201)) (lf 15772459235) (lf 3539301)) (node (node (lf 11476967587) (lf 1035951066443415610) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1103475377931894816) (lf 1663051) (lf 1663051)) (lf 13503521126143398363182) (lf 475147))) (node (node (node (lf 13490004101) (lf 8486466127796380549144) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 855785093397463048) (lf 5704818709) (lf 5704818709)) (lf 17248821441)) (node (node (lf 46732801122309) (lf 8633895980591412068404) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 9150612004428334268512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 999906881764573252) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3391797)) (node (node (lf 14698111123) (lf 1008906378532257846) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 1130514566540247052) (lf 55531042054213) (lf 55531042054213)) (lf 1099008066820260004) (lf 3449251)) (node (node (lf 12148121765) (lf 8412616123096857378880) (lf 12148121765) (lf 12148121765)) (node (lf 14027415693) (lf 134702523777060) (lf 14027415693) (lf 14027415693)) (lf 16175177937) (lf 123154631229524)))) (node (node (node (node (lf 548899) (lf 1080987065200279648) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 8634103152771341254720) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 1130514568553513002) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 1417357) (lf 136349643374616) (lf 1417357) (lf 1417357)) (node (lf 12953428113) (lf 1080989262411497556) (lf 12953428113) (lf 12953428113)) (node (lf 48934106603545) (lf 7231979442191768993812) (lf 48934106603545) (lf 48934106603545)) (lf 3326221)) (node (node (lf 118209782145171) (lf 981883680853753908) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622809) (lf 131956697071716) (lf 16711622809) (lf 16711622809)) (lf 122610177982670) (lf 3178821)) (node (node (lf 6375612447) (lf 8634103147273783115830) (lf 6375612447) (lf 6375612447)) (node (lf 15503909071) (lf 1130493676490096662) (lf 15503909071) (lf 15503909071)) (lf 8121000009) (lf 94563637493771))) (node (node (node (lf 4630585349) (lf 810731501447970840) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 8265105225299742343240) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448521) (lf 138004682702958) (lf 14027448521) (lf 14027448521)) (lf 16577781975)) (node (node (lf 5436088337) (lf 8855337969871575646252) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 9150593984532266614870) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 828753601639006240) (lf 66526426767385) (lf 66526426767385)) (lf 3326231)) (node (node (lf 48930482233353) (lf 123157382692916) (lf 48930482233353) (lf 48930482233353)) (node (lf 12886466742) (lf 1103469878763061256) (lf 12886466742) (lf 12886466742)) (lf 1153045214564909264) (lf 3490133)) (node (node (lf 15100813465) (lf 13422362682) (lf 15100813465) (lf 15100813465)) (node (lf 5973286921) (lf 1130496975293464602) (lf 5973286921) (lf 5973286921)) (lf 16175177963) (lf 1116992771199516683))) (node (node (node (lf 13221798021) (lf 8855337958876459368472) (lf 13221798021) (lf 13221798021)) (node (lf 164929764360204) (lf 8855464086054305038408) (lf 164929764360204) (lf 164929764360204)) (node (lf 5839167571) (lf 1130525566756962392) (lf 5839167571) (lf 5839167571)) (lf 2105589)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 125358956118106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570648) (lf 855785095679164458) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227943)) (node (node (lf 119309428072601) (lf 7379562420672666271798) (lf 119309428072601) (lf 119309428072601)) (node (lf 1597507) (lf 1103500665089097736) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3441003)) (node (node (lf 12013887651) (lf 1035953265466703930) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1103486373048336416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192058031) (lf 105562445086784))) (node (node (node (lf 106507) (lf 119856968712216) (lf 106507) (lf 106507)) (node (lf 1958063) (lf 1080981565829988436) (lf 1958063) (lf 1958063)) (node (lf 12618104422856315822162) (lf 999900281473581064) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3195139)) (node (node (lf 12147925139) (lf 1035926877187293236) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 9150621011627589025888) (lf 101717107974297) (lf 101717107974297)) (node (lf 745557) (lf 999913478834339920) (lf 745557) (lf 745557)) (lf 3522869)) (node (node (lf 12684894363) (lf 1080963973643927606) (lf 12684894363) (lf 12684894363)) (node (lf 13490495683) (lf 1103464382010146836) (lf 13490495683) (lf 13490495683)) (lf 1892455) (lf 3416479)) (node (node (lf 15369412773) (lf 109964048269376) (lf 15369412773) (lf 15369412773)) (node (lf 15906513093) (lf 1130514568150859812) (lf 15906513093) (lf 15906513093)) (lf 811059) (lf 128649974677515)))) (node (node (node (node (lf 1335429) (lf 1117018059967332363) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 126456722931776) (lf 11208532105) (lf 11208532105)) (node (lf 1695947) (lf 1130534359763107882) (lf 1695947) (lf 1695947)) (lf 2007269)) (node (node (lf 1433745) (lf 8486313016404165951532) (lf 1433745) (lf 1433745)) (node (lf 1974465) (lf 1080990361923141716) (lf 1974465) (lf 1974465)) (node (lf 66526426882121) (lf 7010528442413815775254) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 117659959230615) (lf 1080962874132299828) (lf 117659959230615) (lf 117659959230615)) (node (lf 1414164371814629402) (lf 9150666050922397696102) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332689952801) (lf 3342661)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178888) (lf 1130496975025029142) (lf 126458200178888) (lf 126458200178888)) (lf 61030076604459) (lf 864790088797028363))) (node (node (node (lf 2483200005) (lf 8486322012608304431128) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 8412697192288196706376) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595529) (lf 1130525565012131902) (lf 132505178595529) (lf 132505178595529)) (lf 206716307161176)) (node (node (lf 10805715081) (lf 1026915279752036396) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 125358687682646) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 828753601907441700) (lf 123709622509769) (lf 123709622509769)) (lf 3277083)) (node (node (lf 119307280507029) (lf 125356405981236) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (lf 1153045214162190496) (lf 3342681)) (node (node (lf 123705863905425) (lf 131948912214074) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564335817) (lf 1130514567479771162) (lf 14564335817) (lf 14564335817)) (lf 16175177957) (lf 5637619723))) (node (node (node (lf 319495) (lf 1008889885857841176) (lf 319495) (lf 319495)) (node (lf 11611185293) (lf 8855473093253559795784) (lf 11611185293) (lf 11611185293)) (node (lf 14430134419) (lf 7010429355525432049672) (lf 14430134419) (lf 14430134419)) (lf 2007229)) (node (node (lf 14161207443) (lf 8855491092258906521644) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 9150639022727563657306) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 7674701312056231444522) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 7969822186296669536392) (lf 7896107283534492270646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (lf 8634112179769926238370) (lf 3482023)) (node (node (lf 55528894341157) (lf 15435874362) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772278987) (lf 1103496268653133856) (lf 15772278987) (lf 15772278987)) (lf 1080995317913796782) (lf 12886040640))) (node (node (node (lf 1155211) (lf 9150593950447406153752) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1035947767908483156) (lf 12819226791) (lf 12819226791)) (node (lf 14967054551) (lf 7969876220142187741192) (lf 14967054551) (lf 14967054551)) (lf 3547567)) (node (node (lf 12147925125) (lf 8486367063997741006900) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 128657893703776) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 1071978769453793374) (lf 53332690034719) (lf 53332690034719)) (lf 3522871)) (node (node (lf 10805747853) (lf 8855401025763917086774) (lf 10805747853) (lf 10805747853)) (node (lf 13490495621) (lf 1130493676355878932) (lf 13490495621) (lf 13490495621)) (lf 16577847527) (lf 83568521052171)) (node (node (lf 8412526040113556504708) (lf 1080969471202066496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129756332376260) (lf 134702523793446) (lf 129756332376260) (lf 129756332376260)) (lf 2056437) (lf 1008923973604081750)))) (node (node (node (node (lf 1597579) (lf 1117021359777448042) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 963880277192114248) (lf 1351817) (lf 1351817)) (node (lf 1958095) (lf 134703731900490) (lf 1958095) (lf 1958095)) (lf 8121147479)) (node (node (lf 1695919) (lf 94563637608492) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1117021358502264916) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 972878684648833046) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 13745439023113) (lf 8855401024664405458996) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 131957099724906) (lf 12685058221) (lf 12685058221)) (lf 123710025179297) (lf 3342667)) (node (node (lf 53328528793625) (lf 900825483422728250) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416069) (lf 1130514567211335702) (lf 5436416069) (lf 5436416069)) (lf 130307900137643) (lf 12080021515))) (node (node (node (lf 10000343173) (lf 10201022488) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 8412724213885960978504) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16175079633) (lf 1103503967650562116) (lf 16175079633) (lf 16175079633)) (lf 9445854497302812229816)) (node (node (lf 14027071633) (lf 8265123224305089069100) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441666201) (lf 828755801064947750) (lf 119311441666201) (lf 119311441666201)) (lf 3244321)) (node (node (lf 119307280507017) (lf 128654940913716) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575613) (lf 134702523547656) (lf 12953575613) (lf 12953575613)) (lf 7181492323) (lf 3342687)) (node (node (lf 2617548835) (lf 1053962166686400570) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 1103472079396962336) (lf 114912455598217) (lf 114912455598217)) (lf 15906676909) (lf 125351036928011))) (node (node (node (lf 9740205138888510980100) (lf 1116976278525345816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 9150639012831959007304) (lf 4228243499) (lf 4228243499)) (node (lf 5704933445) (lf 7674539163777948139528) (lf 5704933445) (lf 5704933445)) (lf 17249018081)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 999903583229689918) (lf 122610245066955) (lf 122610245066955)) (lf 3440941)) (node (node (lf 10404224882845061103626) (lf 8855337975369133785142) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1859779) (lf 1130496974353940492) (lf 1859779) (lf 1859779)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 12148056227) (lf 900825484228100160) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 1130525562998865952) (lf 129207314800843) (lf 129207314800843)) (lf 1974385) (lf 1008916274136809479))) (node (node (node (lf 1155085) (lf 9150611964845915668504) (lf 1155085) (lf 1155085)) (node (lf 12953444525) (lf 1026943867054456916) (lf 12953444525) (lf 12953444525)) (node (lf 14967038163) (lf 8191291192222633558024) (lf 14967038163) (lf 14967038163)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 105565196386356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526453) (lf 8634112179761805312100) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 8191327250706466537534) (lf 123710025195735) (lf 123710025195735)) (lf 3473723)) (node (node (lf 87971266199692) (lf 8634058111277509328950) (lf 87971266199692) (lf 87971266199692)) (node (lf 13893181635) (lf 1130514567077117972) (lf 13893181635) (lf 13893181635)) (lf 7584145509) (lf 1026904287253135384)) (node (node (lf 10847144912193109417990) (lf 8486484164185122619456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129756332327052) (lf 1103496269055787046) (lf 129756332327052) (lf 129756332327052)) (lf 2056439) (lf 1035947770391609434))))))
set_option maxRecDepth 524288 in
private def p25990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284a46bc3390cf319e437c48cb85120c3414b88d71196162c46c49519b3219144a88beb8512236a4a8c6451436182c2ff82e313b2191460d83271331239e2be841f0bb108a611489d8904335ec15842298c9a17dc30585ff1c221be43b886db045220844738d991b6e2e3c17282c3171e19342fb86070c96367c10981870ace01fc322893f1616075c12748e797662086114870584da37e2114c2291042384437c87710e0a254410e8beb0672239a4a8c821183523e615082b08453208412282cb11f236dc5b18c0d04520b2c6db824516c630340398c1b12a2091c5b28223168602d46cc8b9d00f2191c322816902da008c5e8818b1b8e100405083e104de2dde618840b18752d8e03c86451c29254660d821d17d523e616588211b6e2ed2410c2450c8a23e45b183271042286c5bb8951175d2dde3228821064a09143058e171a9e24fc5bb8e158482384e0108d8c96ef17dc303864b0c8a2ddc5f24b6391f20c945b14e119c220c9447c831905462d8e5b18d991c252d8e1228645175e263e03d895184d208fa47ccb631c323852473c5f70c0e192c322856711f225444c781d711cd23e617982ed11f2075c5074e158bee181c32586451332386c5d68e1d05da385270ec64d0bee182c303864b0c8a0b0470a4e1996c619141938a1b1c32386e10e8bb29c3317dc30586070c9619145d68d4f1c2b24fc5bbc1d70ace2c2a5b1c3250c8a38541938a1b1c2e2ddc5b14be98b162c2a5bbc645061622243058d4f127e366403c85f70c8e181c3258169019a0d242b38b0b03ae2ddc5e04b638c9a19241a6816d16c6091c5f44e178c8e191456c864d0c9208741a681b509da2bda70acd99064a384e2fb860b0c0e17fc325864513320b8c17482fb042a082c5908567162a16045854e118c9a17dc3058645062e0a8c1508999127e0bb41618b8f176a09b4708419f815e024c0cf84269c230cc43228bb311cf0bcc17f88e696b3048c08f8b7502da2d6234ec69d0eda19f2707cbaf0b2e2eda5a9cb531659383620a80a0971f03346c64b7796ee04745c74e0b97aa062c5cf4def9bde2e1c0c48b8a9c132f240c4818b175e36645cb46d58ed61b52703c6470c8a35446074e05972e2de459e8e03823e03fa700c6bf0cff1d7c33f4dff8c8e19146a88b489be3191c322840b1be137f602a80931b9e041a6fdc7710df137e619882f3066937de1da806c9beb02fc29481ba9be719146a84df19aa22ff26f7c18b03222eaa0a1c03f02851a1e3b686869bdb19143238d509bd7376c6244de9877237926f3c6910ed61a126f2c64d1bca01b409c813303013796326803d007e06126f1c6950125378620c850e9bbf08b44ea4ddd8042090a6ccc0791b31376e20e86471bb3120c2874dd79aa22eda6eac07d1ba7103c0504dd18ebe1aa26e7c6a90ebe1a526e6c07100e62eba6e5c411184937263b586a49b8f015401680ab0246016c6cbc0931b2e19ea35bc7530d6d37161a082d5065d36c614483308d9736c43654dc384ee0b926e0c76b0d9536fe3b686b2985f09b461783309b7b1acc3b686929b3f09b46cf4dbb8d7606926dcc33101420cdc20081a30126365c35d4db784da0cd2336c66d0cf6016a6dac0cb022136ce35587530da136c63b5867a9b5f1af43b6869c9b5b0ee40364dab882202826d0c07b1b4136a603b8079030530be136833505e630ba6d3c16d16d919d635681c303f619d43694d938c8e19146c94da5836a14d23a6c76f0e99368e36980930cea1a626ccc6471b313686139823e9b3f0d0c1984d9d80f236626cdc1c303f5366606981689b2f1dac3484d958c8e19142048d939aa2311a6c8c0970669363e0f78d4e9b1b191c6c5c07902d1362620e850e9b0f0d4c3248d27072610742974d85887217aa37bc27b066119de33b86f69acf359c37c4d83821a0b926c0c08707fd35866b086f89aff0a846bec637056635ee3b186e78ede1b9a6bbc6191aed35e6190865a9aef0a941614d758c5a185433082f70c7d35ce30a865d0c7935c630a865d0c7535be0e480268cf319e43824d6d8cf21c1419d4d6b86760b3c6b4c7050de31dc43784d678ee21b926b2c29f0565358e07e82ce9ac31dc43b04d5f8c2a18ea6aec1b50a6d1cc63b887308dd31d9c374429b85360a1c0504d5b810e06cc0c14d598c4e1254238c0fd08e1355e30385f91a2d35562d983dd07ed354e20e84770a0d354603e841706b60f826a7c61905fe0c6c16046438cbe190a6a6c3930c5e0e420a1c0b7028601b26a5c7530d55072e04e8026839307240e586129a93105c1c84d47817e05341e1806c9a8b17ac6a1c26f1a8310840504d3f8c0218342424d3d8cc2190a69dc6290c8134e605b814d078201b20a3c14709a934de26186429a6b18543214d338a4634c6209844a93b319144ec4d2f817a0a72696c26f0bb534ae296865a8a43148432d4b53969213745a94d298c3207bc2b64d2788220ec41a983929a3b104468e4d258a46104c2854d2388220ee41c94d2181760efc0364d1f88220ee41c84d1d8772112a0f2c1f503ca009a68dc621095a18da68cc3230cb5182630485fb1a2f0c7432d4d15839a08ea3a1c76f0e85344e21a84470141344630f849b0c6d343e6878a85091a2ab2687c493093e29ba686c6210c6d17b631b85ed0561342e1518327062934260e682710421) (q (ReplayFast.packedGroup 6 0x3a247348c3b080e391c7464e89884613646f587c11d1230ec2038e8f1d2338a47464e8f8c8e142c287860b0bfe19241368d9f06620cd429b834108f20b92746c4d90c8e37ac287846b0f8201c40298c359bb611dc5ce8c35019206440938e8b8126373c0804e8989b23a1e21186470c9619141378d511d0b311c741c07707f53a063238c331a4a2f4273fc15d031237bc5e882dd066939f63238d251b3e30ca73dc6470c8a39e603e83e09bd7107426c47c189b2191c30585ff0c8a0c943e080a3015602940568e7906262d7403b841d1cee37b46f58d2517aa2f146ed8e7505d22e2c5f082cd0b2e25226f5c32509e6182c2ff8645188237ac7368c0105d20b3473a89490b2e31325aec64716d234945ae4e798c8e39c46928bc91b622d72738cb691b6230425b6cc171b622db23e0c6470c8a35443e04c438742109a452c07d0c8e19141f083550c9609ac7318d8101411f0645283130326136403880530c8e39c4200850f08d61f046ed8477173e310c0648127020239ae354875f0d6a057a3e0c4d9114a39c432384010a160c4c322840b08060f243e08e6b1cd231342208e7784d60282735c6450f820c9430585ff1cea39ac6048ddb059a0ba44a44e7584de311a739ce01035139c6452825f0326136403880530c8e024c34a875f0d52136c6ed841d173e143c064846b08ee04040938c429cdf191c20e850f08d6014c7358477019204040938c509cdb37ac5d04e6b9bb62ea2733c19300e2399a72cc0530c8a3962722c053000a017a6fec41308423132452c6470c8a354426c8e6b114a391403d8269188d229645282670326136403880530c8e024c34a875f0d5237f45f58ddb083a2e5c28780c908d611dc0808127182537f6452826700e2064c02980930d2a1d7c35484d90c8e385426d8ddb083a37f45cf4e1580a6191c6ed841d1726143c064846b08ee04040938c02988f191c324841d0a1e142c0508477018202f429b499984ce01c40c9864717ea376c20e8dfd172d229626c8e6b064a191c30585ff182e311c03d89991812385420183c91bb631341748ba91a4a229406482cd1c622f8270acc1700f6266460483251c52064c03886471bb610745d48dfd8a1e0324166846b1bf92fce34a875f0d9e1a443b5867b182e01ec4cc8c09064a38a4029864517e609a40df8e15048607ec08d802105960b340888ba89cd7108472a8e6984f2384272ac6470842143c235850b032601c4324864504de17642f28ddb08ee14dc05e80a100f6303c5fa8e55172e098c2018e6781920b346fe4db184d236c2615c26d18560cc2731c07d1cc539961aa8d809cc7103c06080a0987730bc61d4e1d8156367c5ea4bef9882192429a8bd50a2e2732132c0530c8a01ec4cc824317fa00940de81c704ca2fbc049802d0d22368c3b5856f1c39136632386451aa2136426d8c4498570d046154e618a2e1ef272fc56f1cbb107c2ee4e5b8886028272cc5dd1caf15bc6d14e558bca30421e9cb9d173e05941e94e53879a381a728cd511862393e2cb83d09c9b314c26e8d929c972ea42058b9e9c932fac7088e449c8f391c12f82611c2230ea723cbeb181a38446ca4e459c0e102c60b4e3f9b2a38fa721c6470c8a30dc6a884dd1861390670384dd182938fe6068261187538f604986910ed619ec02f4e3b80a6048c0804e398452383c5de43d38b2e0f4a6cac25f1b2938de33f87249c67165c7194e118c8a38420b2c25f062600340078165079608ca71ac0c909ba0582719c4db137d38c60918a129c5f048c58f4e2d8d22024a715cd51186138a6714826504ce2fea714cc0904c630ea713cd511889387633d8e1c9c4b15f41cb4e238c8e0c4c26c89c29c43165c4df4da39b4607f270fc597181938761c9839b00bd1d6e3b7875b0be537e63238df9064e270a70dc647140138560298e1486530c4c1944e1986a60e4270bc0ab00c7014c0314e15805a016a5f9cc1717ba2fca336c0530cd938462bc85dc9b2b099c60b440d881a36526fcc647130519b633686909b8f09bc2ee4bdd838e2f726dec47902251c4e3af87129b6301dc3228253047d35ee6f380929adb0c4c0498dbd02bd353e13785ea97d701ec4cc4be993b20cf25eec64500f609441204ba59c02068a4b6c97f12d9239e30385ff0c8a239a5b8c053014a020402e8b598cfe1a2258fc0c901fd08c61898230943709a412149998c8a266250ccd99171e054237dc76f0df5284e02980ab0316068c07f8dd10d7d1b663268d8d019a061c03f8d9916b22dc40948b8a8d1b1b6439e868c941f06e429b49d98eca1c224ccc1cd04e2090a4bfc97f171604bc595497f824e0494598496d974a2f740918b5092a317942ec46f99ada1be23b2c7670ec9236e6cc8bb28e5b1dbc39648cb85420aca452c33711962762114c229114923661368330914b229413686451b62236a452c9d90bee182c30385ff0c9619144528bb511b20a3414488cb163e254417082130416159c58a857f161525462fb86070c96191410e82fb0ace2fa459048d98c8a236a452c9d90c1617fc3228d9912a2086417488a517d6232e32288cb064e286a465c645133122964a88d990c1617fc10c82e90c8e191445288cb12fe13bc4b648cb93b20a8c46b8316914b191430385f7043a192c2b388cb043217fc4528a0f051a09f450c857f11ce) (ReplayFast.packedGroup 6 0x5941358e4701261a4c3b6871b17d61364323864512fe13ec2e1497f89fa39a40b244fb89fa059413584d90c8e13ec05e896d900e028227dc6970ea61cec0b28beb09b2191c4e184fb0626145c5e4495180ee01f41fd44fd82ca09ac5f584fd064a367c19a8dc51cfe0b2c16e841f185e200603880531816098404986950ebe1aa45cd8b1f02462f32359c647138513f627e841d07a513f60b28beb083e38fc26c807100a6191c32280930d261db438d84fd0b8730347288c3a89fb05945f5841f1c7e01c402980930d2e1d4c39d86930eda1acc26c864709fa300c20e8c1489fb2fac038864709fa270c27d846b0626145c2898e071c6a2f246098b97027a170c08943d38326065461b416582ca13644a883d312da30bc13683310682191c3228c251aa2030461080a100f620042cb8c0a92db09b419883410d4a30921e9c95102ca108c74783d292a325440b2826d06620d046e5495182ca02741368c4707a71f042118d9f0c9214d41e98c2a8f8309b419883411b3e2f321e9c4d90c8e145c566426584ba366a0b2c6470c8a0f4c0b28c3304ca10043528b7684cb0f4c0b28c3300e2014c3238265186e3a0420981890d4a143c714846b01261a546ed875f173a1aa4746426587a6059461980c109b201c402986470c8a065413286a51c5230ec04986930eda1c6c6a88c310dae02841348e4e8daf191c322807b1c3e2002352c64504de2542132c3d302ca06a62088c3282cb0f4c26c86470c1617fc322819302ca10040d4850f0a1639542888d511bb611dc1748e4b1bf209946f882cd1305099602c8647189a39bc6288d250d4a25fc5f0876b1d2106a6323864503521034629840b1c4d06a620086470c8a09bc2ec8d510bca31242048c4082cb064c26c807100a6059472a8e2901261a543af86a91c2a05941e9841d032601c402984d91caa38a404986910ed61aec323850b0a22143c23584f300b2182c2ff8e671cda349428e8ddb05d22e2c4b68df9035105960c9807100a60f4c3e08c011c52024c34b87530e761a4c3b6871b0d221dac33d84d90c8e059460186450c8e35440c9807116ba1b5c703826904c92d766248c150182395a36bc0710326300426c86070bfe13f423586d70736389236bc4d900e22d720b2c19300e2014c04986930eda1c6c36b86b309b22fcc0b28d929803191413785d90bca0a4c6008c1104c6070c72c47c183260f4c26c807100a6191c322809d013e107c71480930d221dac342841113860c4c6088e71047e00a474b416582ca0f321e9c7c107a6101c2018e871b250f4e1e987c100e2014c323841d0a1e3a1c2358e29186926663b6871a87a71f0426c83d3080e100c72a8d9287a7064c3e0842309b201c402986470c921914627850f0a1611ac72a8e2901261a4c34a876d0ebe1acc36b871b0d5239bc70a8d511bb611dc73383d30a6e266405e8e5780f609a40504e558c8e19141378d51188e3954722c3130f75313e20e87c096bb39141e647c189b201c402986470c8a1f045e28b5d186e2fec0ca8d511862313c71480930d221a4c3b5876d0cf61c6c1e6834f001e39141cd8e56989f191413785d90bba0a4c2b78c0d075a09740014bc58c8e191420284031c4d2d760c987c109b201c40298647189e38a404986970ea61cec5ae8c051386201c27d83130a2e2fd45e282691ca702f40504b5d8c8a191c6a880710326014c04984d91ca63a246018b5c9d3704f474cc47d02252d76349876d0e3613640388b5c9d130e6c038819300a60d3c0078e579cae0e4a729c6930eda1acc0c984d900e23a64729831302c5394e32286471aa21a4c3b6871b032613640388bf31ca609a41e68264989f1364323864504de17642ee856f0526313c6018bf4989f064c0388263075a000e02980930d221dac33d805f0006368a149c64500f608fc14980a08f83136403880530c8e191404e809f08021f0461b81951aa2107c6188e291876024c34886930ed61db4342871b079a00146278e4f9c9e3032627c6451b6208fc74b8b648f83100426c807100a6191c3228193083e38a404986930eda1c6c6a887c116ba300e18989c296bb108c32583cd16ba381a3e0c05309b2107c2008071032638a404986930eda1acc34b87530e7619143238d5118063a6c1d5839b0d2a1d7c367834f001e1f0423583950ade07f23e0c1930802399c27e8ba7189e11f43e04c03832610040388c0517fa13f427d846b0a22145c2898e35178a300c5c9813d1d113a6e322864708461364324864b1d323a6c56c8a3d070e2b542e285eb15b93a6e349876d0e36100426c8071079a364a74cc6910ed619ec7224e97848a0212749c13d02253a2604c860b0bfe045c0dd834905c12d766d883fa8f83182c2ff87c10232044c0a082e08f83064c03885c38186058226cc4d90f82170c05180ab014a02b47408b5d04da367c03b8bd91bd7104c05045c38b863a2432384d91bd6142c28787c102ba193473e8e93018239dc74ac07703053a4e3248e929d231aec0d44e8d819238ea2e1c5c30c8e13646f5850f0c1617fc1368331066a0d0424182e48b873a342e187c10c8e19147488b779aa22dda746ce890c8e13646f5850b0a1e1f0461d86490c8a09bc73e84770bb2179429b4e899bd61364323850f0a163a24211864904d63a346cf8e9388ee14da746c7c11bd6))) (q (q (ReplayFast.packedGroup 6 0x2f7a117cb8b031e2e9a115cded00060594114864705262fac13b8331066a0cdc16582dd04561c6c70e840d00f205a40618d9f0d4a1b5c2cb8c2e8457000c1498277066a0b7416a8beb0cda191c148807902d2030c0018b8f066a0b2c198833702ca08a402c864d1b3e1b6450c86d7030e08bc115808f104d0a46001833102ca08a432285c7175e08bc115841f0bb20a6c148878c8cdb0a4c27e864700f205a40618003171e09dc19a82dd05960cc419b8beb00a6367c34886d90dae026420080731b72024c5ba802b0cd913f6001829304ee0cd416a816517650f866cc88d907c236da206c0ab000605946cf8baa87c30d0417242938006059430585ff04da0cc419a834111b60b92140c16d07f5066e0cb819b1bb62e1a081cb651751000e0b282290c8e1914001810318760a042cb8e2a8503040c14982691819040e00186470c96191427e810317d609ac34886a90b8e108c03e83e11cca39da081c6470c8a35440018e2909fa059411480530c8e182c2ff87c100f236640b4869105d2030c06682690502143c235840d0cea165c5fe8b9f16fe070c166811f02061aac3a986d10ae2080233acd99181e2e5c0cb8692881b014c5d48c171812065c166867516d10a06134864700f205a406680c31b3205941148053033610343498e0717fa2e7c5bf81c3059a047c4a680ff045a1aac44e875305021b444cd85c504011a4e323807902d203340618d9902ca08a402980750816165c5fa8b79172e047c16680ff0d561d4c34b8093015602945e4816d16bd10360b2819b0c8e01e40b480cd018636640298c1718a62da4039840d0d561d4c34b869301251f0632285c700f609a411f875585160282349c0ab014a2b62348c64d0c8e1f022e3c1651c7113f60b282290c8e19142e3869117d61a4c27e85971aa2104462046d7972e38c45e446a982ca08a45dc8bbd1cc6383a348c1650b8e1a440cd809f013a000c32386451c521b5c6cc81690042030c06682431aa21aa4208871a8daf10445dc4691813e02740b282290c8e19142098dfd08322ee462081690b2e00841218c108b8f027c04e800302ca191c20e819b0dae2fac6ca8b5b1b3205a401080cd12fe15bc5f58d9502ca066c056840100a60e1c5ae807301261a4434c876b0e7a19ec3aa8b6d0bc2171a5b6c0ad00a62ea45c1802b023e0eb402e4b5d8c92192c21185eb182e17841d68a648daf059420e819b000638a4056809f013a191c3228b5b1b3205a401080c3019a090c6a886a98802059411480530dae01cc04986950ebe1aa45b4859717fa2e7c5ae8b7e96d3014c5d48b8316ba302236bc401013e027402980590dae2fd45cb8075059a024c6e78e0496b702b4200809f013a059411480530c8e19145de8d511c1e2edc5ee8db1047e01d45d68b5b048a024c0168de701092d962cb8b9696bb0b347014ad99b4e2f824a8c64b12a125fe30585ff0422086417144d984c62fd2001c26f02ca19343238003176a01e40b480cd083e1362001c6a504de05943268647083e000c5dc87c180f205a406684d989b20282001c6450d4a191c3258d511d061914352871b083e09bc2ec800304be01cc0b280531cea066c5e280930d221dac39085df0d4a1c6c1d684288e37059405580a5015a2f645b4816d1771000e35281650c9a191c0018beb175e01e40b480cd083e39dc26cc0b5017a061a149c1650c8e19145da8c0d00f21362001c71b04de0594322841f0bba17642b782931c0e30445d78bf500ea100c03c8263075a311c0cd80028e3702940568e708daf05943238645176e303c26ccddd02d1066e0cb819b174e36645dd416589b2059405587c089b31b5c26c8165014a02b45ae871b0c8e19144bf8b6518760f9c618859715b125fe36b84d910011b5e26c8165014a02b45ae871b0dae2fac135841112fd1b5e0b280a516ba2db426c80a30c8e181c2ff864516ee2b6440380a1050a1b5a5bbc4d902ca02940568b5d08221c6e3238645186631347388313137e165c38d4b5d96ba1a9620a86a496bb059405680a501462da41378077163f107c0504a139bf2386a4b6c6470c8a389a452c2f905c11c6e6a88c408daf2b742e2857d15a913ee18982cd128d059626c864702ca2fac13584fb08021b5c7248e110e3630ec205896d11491c6e20684d90c8e1c6c2e148a5914a310236bc401080e100c7348d9289f7059413584fb0dae064c73f8d9f1cfa0f4a36bc4fb02ca09ac5f5807102ba014c32686d71b3e0cc419a833705960b745ae8e11185e284c13080930d2a1d7c3548b1f01823a540504a1397922e5c09180c914252d76038805309fa1a4c13080930d2a1d7c3548411163f014c5ec8e2f17411b5e27d816504d62fac26c81a91c221b5c400897e8daf30cc61d80c11cc61b5c050497f8c8e30444b6c0c112d906a627e81a91003191c6014693883e104462644fd8822304227dc16504d6191c27e84fb0326064473f8d9f07a637645ce44fb89f60594135833505ba0b2c6e28d9f064a13f45f588011cd230ea27dc4fd02ca09ac26c807100a6191c3228e4701261a543af86a909f639a43498c3b186e354462386d78dae30c2349c26b17d6136432385c30a1e1a4c38dc3130f76311a349c46b00a6120c23b8b971826032409381008b87191c3228c1518a635441898e21188913ee038805309fa) (ReplayFast.packedGroup 6 0x1d7c34f47178ed638b2335c76b0cd51c363b587188e171c3438546ef8e1a1bba371c70d0dc51c463a0872e8e0b1d5c3a246738ee219ca381c7710e951c06381873e8dc31c0c39b46d98e061caa36bc7030e2d1b2639e86c88da71d4c39d46d18ea61cd2360c7530d8119be3b6866e8d9f1db438845f38eba17ca339c7590be5004633980108ce319c4008466f8cde0042335c66b00210f2e05580530795099602b826485ab062416a46438c2a190a359c6151a751ac630a8d3c8d5b02ec68e46ab817e34ca2b3c6170acd0b1630c82c4858f186416345a78c8a169a121c07b048508ee03d823a847b01ec11e423f80f608fa354c07b1a29090603d824089cb191c27245ab8c8a16aa273c64709cd13a632384e889c7191c27145658c2e15922b6c6170ad915a630b85688ad7185c2b545a98c8a16a22d6c6450b59169632285a48587186416142c98c320b22160c619058118f630a863c8c831854320463f8c2a18fa275c64709d5041e1e38106833701ec0cd4003800637fa352c6291ae11a861ad8d488d33010c69c469780062d4234ac00316911a4e0018b3c8d23000c5a1463b87e6196a26dc5bd0cb5102e09781a487c3032c07c43cb974a016a1e4c1311b690b5603882d48653154c01342dd849a0a6e37582778eae1b82115c4bd0c5618ea114c51f1aa50806285850d08a613a20b4c26300ae064c1948d9b0d9e1d7c3804107810a182c2ff83e1010a09b419a8169020e080405c80850bfe182c172826d00ee028416e842f1bc908060428d9f09b5067e381871e82d30594083c7050109040e3b586b08127031408e80fe810b000c042821904362d02042c103010a01e432381690042066c0b6815d045217dc303864b0126059410f8567020e0ff40118015077e0df2049c2230125066e3228a1a82cb000c5a040938006192c5a48b3d0b2e066c5ab408580060a6c08180790c8a02141348e130485021608180850446059410f80b90126181c2ff80850afa01e432381690046348a0b2c103010a02e413786a50446087c0b2828d16c6024e3268649069a040c6cc860b0bfe0ba41158c210c0e182c0e98a131b3208040ae822900f2192c03a83c90796302c5cd819704ee0fec1fb8171007a2fe40e18d9b0da61cf434c86730e52024c08d806d07360dbc01380c30022067c5ba80371781067e0cf8c2481271a64356809301fe03145ba80af17010596322816484ef0b345fc420180aa015c5c9408582ba08a46cc807900062ce45a48b311656015c1318075031a0b341008b570816165c59e8b6317ba36c41228b35164a029c0198084840301d402b80030c8a09bc3528b4d04ee100c04986950ebe1b3c3488201037a070c1218b3c8d2309bc3228e5e8207040c10d800304322d0233ac20b1a4d19b61a9837c8b8f010c69045c3961e13f62c08b1883fb015c0fe44fb8d2e024a26dc64d03050f4e25d84b700d90b76058864b1bca0ed41fb42d5818e057a149c4c50a6d040e081807b04d236c4083822f818236aa0d4c0c11bd5066e35283fa820f192c1fd40859af60212081c103020e066c5da4107832606441e98ddb1739040e6e68003035208bc71c82930536182c2ff82e90626040c5fe8b9f059a2532081c3130c1617fc17486470c8a041c26d89bf0206165c1668c08820f0c4c32386450f42251c4a484dd0206165c0648c53083a143c2358e6b020d0a6e16e8b42852708bc71c860b0bfe06a4174822b0006191c59e8c0d17ea2e5c02b80c9059a0a4c20e850f08d6041c35587530da2087c5f281bf03f50a4e3238e41130508be001826f0d4a0a6c352826f0352192c149841f1d0a1a94137864b05aa02e411742dd8446306a16ac60b0bfe0ba4001864716722cac5a18b5309f50a4e352826f0006192c59e80b9083e08be74180a08353192411782931c720b740d480b91bb6170c09c82d509fa11f40dd8de90a5d170e11782931c72376c16e80b90b8630c47218c3b0b2e37a461b8bd10c8e192432285351866145c56345c39bb638e42e185c71c4625b22e3c3130c8e191471945c39bb6393440044fd827202e430585ff06920b84088801b09b30a0c050440d850a02820d4c099052608bc16e81a905aa0e146f241a9845e0a4c6ed8411035230c4622831317dd06a63248535035230dc26d85c28353191c32284dd035220045e88c3b0a2e165c56342dd8006191c3228b4316922d5c1898597137e376c5a94293845e000c322826f052602f420f85dd0142376c009840d05ba2cb2206c0bd02720b541c4806c85bb000c3238b531c8a2d0a16ac1390c1617fc08b822305c10a4e352826f00060a4c14dcb2d0172107c4a880a085271a94137822f04563734322841f0bba376c2b78293180a31145ef8c4900ae070c20180af1b450a4e35286491bb614d4137800305262d4c72184dd01720c4c6208bd51cc20282149c6a50c92376c29a826f0006191c3598313168630cc5e880b90a2e1fec050427780062cc40578b4c845f000c59e8223181508ae115825f04ba2fea115c4d91819059647385d68007000c115829304ee0cc419a833705960b740b28d9f1bde08bc20c869082cb13f4001829304ee0cd416e82cb06620cdc5f58d9f0d2205941178421185d0a463a986a082cb08ac0b282291c12165c705422f8c8e01e40b480c31b3208ac1178e310332)) (q (ReplayFast.packedGroup 6 0x1fec27887e4866b0cd427988070f5701f403c84e6866b1eac18e846b103e198409a809d01360cd4286834d035a204a64cc6290c79204e03d80791956337c189878701fa3262403c80709ea204a6acc6610c791eae61987aa9a3712e469b444d889a346a6a9c06b02b134e603e807b142601dc00f80130b6634e268dcc330fce333c3e7c4ef0ff51ea62db865a889b1ea403e80790f9e13c427687790fca346c16784e709d21d843f184f3089a1cc46ac47cf80ee01e43e74d498b5616b42d785da9a8307bc2b34d3d897e121269dc4a701ca35f2641c5b9190534e61fe83fb08720df2699c07700f20612619c31d00ee01e46194ccf813a01f403c82cf0a1a139a3d5c7ab0f5313c43d44cb98dd223e2641c07d00ee10fc1fd4c33836a060a5e2c6271ac5207e18e80770036004c03c830b05fe30ca3e8c6fb0de51f2e30c8bc4865b112c1fd42cf80fa01e409dc45309d104d63e4801b022203ec03b80791a6604d409d832d059e194c3e5432d8036044404d807700f20cb43e7c31d035a060a167c2cf063a06b41a647cb9a72060a3d8c6191af11e9603b8079035e060a167c7b10f4a0b3c3e7849f09461f4440f87ca859f188415183270bd20b3a3d2c7a9093e128c3d587a5103f06bc3eac4390a6d1ec603d8079195233441898cdc8f27188415183271ad504ee00d8111026a34cc3e48119013634ec32c865306460c74190832d0f2504d603b8079027604d40bf479380fa01dc009807b1a6e1ec43ea8793064e333c641822d048e207c3ae8cb89a7701dc03c8da91a730f240c24d378c5618fa699c07700f204dc09e817e839f073c0e886129a4b147c2864d2197e639e268ec07508121c5a68ac0f50591314e1f4865a98a3107c1cb4c4f84d20944626c1c7047531261368c4786860cb22f6c7070e121b9c3b285ec988b01040364c438b1e162c52b4a4f8b0a16242c08a4e95b713bc56d4a3789de28da2afc53d0abd3106027835693b327646864c218c56308261dc4dd079930de39b805e8af315e41084c358d16020a619c0f90309308625c8c2096b32d640404c318b7a15923afc0390ebd30be2d985a68d3b0e94232805d0d3a03a2615c0551d15308632f8d5e983702dc0a6806c982f153c3188612982b026404b85d89827034c08c4c1188ee303e20e839697d7105c5f54c0d854a0c841614c0b8dd21c22604c08f030d0c2618482c2980b131c3214c03835214da600c30d0d612ff607982c297f7079c1604bf58cc2196a5f9c45309c92fbe2d7865a97d70d6c1c94be58cba196a2f7c5ef0abd2f866af86010acd2f7e37782b08ad7183c2b54bdd8c660b8a5ecc31b03de0b225eac0bd1a8a14ba5e8c6630cb52f36035815a9793198c2228536978b0c6c32d4bc187ba13a25dec1af0a612eee37e86e911952ee62a385a4976f06d41a64bb587ba138a5d9c54b004d2ebe32c86530bd52eb603583c497570dd41ff427384e60cc25d4c7630c6d2e9e30b84da974b152c2a4802693b3276419d4ba18366028237fc24b04ee1bfa5cfc6e304992e760a5818097370a8418c4b9780ea01cc2cdc53d0b352e4e1a983b307212e2e05f8dea970f37243424b838a9a1692282c5051703114c2714b7f8b820ff25bcc45309fe138a473c3530906239a509c5b114252dde1a181ba85a711f41db811505a6209a5bac4130a192dc6047818296db00b402f43298aaa0ca25b4c023019e03441cc85738ae615dc3094b6589ae143a5aec5b30f192d6e136829c85b319641fd42d385a60b645abc35f06ba184a5a9c07304be35b25a8c32105810d1e1a583470cb52d36208839296930edc1cb4b438c0218f25a0c2a505812cf61dd806c967310741cc4b35880a1c5a598c02907422cb639b805c8dab16cc2d545e99ad20ce22f3c5470ac908ce2f485e70cb5057e29d855e80170c4c12f81030daa057c005823282bf0c4c0c9815e835309b40d4478d8f1a176a595c54d0b55172e2e580a0964b044c011839095b30694563c0830d0e1af21abc35706f9286e13d8d409433107424183969427151c2d549bf8d3e1a224bfc5af0b5525b671b842692a3032c74c49498756146c03189479c020692473c41d07210d6633f869f1ba20d6402e48db8e6e016a18ac2a1062922761be85bd07f5209e208839090030ac43e0c6e70e0e0ce23d0c51b03491e362ec85730b551dc604b83308edf00f40588dac8edb372434d476b8e2e36ea3b3c0ef03be009a3afc46501d111e623c81168ebb16ac2a3855503ed1b2e1a98398839307240fb426580be1b2c13247598cfe017a3abc6190c2a0c423a9c6730dc91d2e01081128e9310441cc47458b66196a3a0c02101aa0b0c0fb467784f602822f9c6770be50d66074848b02010d5e1ac83570c251cfe32e8d348e7b0b9c089473b809603e239bc67d0e6b1a1c04142e78c660b8216fc2df0c0a0b9a397c0571b4508c603982308e5702b4621472980de2dc2049c18b01251c7e0c58e3a8e37185469b405f80a6017a02dc05300b50186029806080bb014c02e415f80e2057a0fdc05703f505860388160810301bc04043cf80ea0f3a0b1c07102c507fe02b81fe82030154080410580aa041207fc05501fd0f3603a83cc87a301d41e8408380de020a119c073046508ae30a822a8deb1d9c37a46dd8ede1b7238cc75f0e911b1e3af86c68d3f) (ReplayFast.packedGroup 6 0x1240c24ee5861e18f2771c3790ac93b862768edf89e229f25cec14f17393b762e28af09db7114c75c4d8385f2360a76cc1c704813b5e2a285689dab16dc6dc4ed38b6e15b2768c30b02b53b3e0f8856c9c87390c4914acb893e128c253884885bb0b74158497b89de13c44bd4a7b959629ea766c3750ac938d62de808b1c69390e25084a5148d389e54484a9145926264c4849d12c127ce4f984a913bd259e4b384a312b5248e43b8851093a217a488c4190a190cb603b807d012a0274196490f9222248c276890e945f28bc7138e431d9929e62768a789d8728bc7138ec310be12545384a2f9da228bc7674ed194d22a1c24b8a20945f12342518a2e9223248c4884ecf948e122c5574ecd94e212445154ecb8c4218744cb4ec983de0b1a763c53f0b8a1662483c591120d3b16482859112593b0e2568493095221126d4c095037636a2059c181030a02cc0dd4e6b9cd60ff2760c1f10ad13afe0748daf0349085610a863c9d7b18c410585450af93aee2db8be49d0318c47404eb98afa3ade20f83909c9716f47254e459c8a1b7a583c4c10d652936583858b0b222932583cb070b1e297275ac1d710013ace14f8d7c9d63152c0f085669d5f18bc3094e758b6e39d24b2c96509da259a53dca7b09da2a1a756ca7509da29fa755c04f06f92ea614f875b17512b2e27884ef1595248e27784f112453aa627784f115993a9e27789269d4b113c3394625853e18943394ea3893e24aa5d9c56d0ace0dec5d94ea18c620b9274fc4f114112bd62788af49d3b075c410c8211a193a5e32e8e829d2b18cc08684849d2310fc29a4e8f833a0cf2746c43f0a5d3a2e21f85ea9d13128c6864e8785321032742c43b0bd53a0e31682fb0c793a0610588a49cff075c73ec29f056139d632e85ea9ce307546dc4557891a127c55542b583ae0ad21b1c3630aad208614f88209cdf103c2254db19b6218da736c58b0b1e2422735ce79081e0ffa52fc58b0b1a297a734c2f305bd399e01080230486027c73c4e6582ba2e6a731c023003203e2730c0211b15397e21e80a09cb3185432f865a9cab11540134be997d218da728c6630a5d393e0e881c70acd290e24f84a31485393624f84a31489392e1ba88109c9302fc2254e4788361762722c6e90569390e24984a9143d36c66d887629c83115c3094c0b98160cf2561c4ef15852f9630a8be49c7f17d432d4bf58c2a2fd26b3cb9b1ace23e271dc5c5153538e61bb83fe9b7736ec6864e3586f60ffa719c58915c138be37d8d0a94a3127424f8a509c5b07ac2b34e2b82aa0f040a84e2980d6054a713c49d093e12245194e2589262152711c2750bb11d6605687588ecf07b43b342d382820b4a5a9c19316a5252605689488e83032c3a04e078836381a701c0a71c051c761a8871c881702ac2054b69883e2da270ac61f1c29286e03b8a1a96ef02f45bb4de9818e37a26f7c0571bdd310e2c08c429c1302a40414ded84da394a598c0a9166108c612f82308e5300a43944dd7880638225fec32117f935c60188dec8af3034c6b8427984f215e25ecc2ff17b1024e02a80928e37197c38d4d1b80e2191432380751bad2ee62d88bb883e70c7c0f946a98cbe346a177c0f305dd09c613886a8808f011c0fb4e2180e201cc5cd4e1f88422e7e13a80a0972f107423b8b928ea32e5c0eb8b9f0ea1387600a802306f9386e2a385b10acd3856246844f08e5384e311861f163538463198631072929862c685870b222c0a52cca5b0b8a2982426c8510b0a2132527c57f0b1a162c52c4a4b94a2293c5254b5980522d6250dc0b11435383e2a880269c170d4c4134e0986a20f32703c5a31a412d660528b5900b50dae01d839f0aba0daa702c41909c2142a6e5c5b30aa60f6c2d245d78646198c6e545d58baa027c2eb4495891e125424d8a869c0700c456c4dff8d9a07f2293c5270cb537f6301861105d11b2636481d881ff066407f4df9843a159a6f8c17b0cb5251e0c580ab128d37be03981c30cdd37b605380829bd716e42b34de9806203a26f3c69f0d6926fe01880a7137d379632883fe8c77149c31d49478246251c02d4ddd8b6e2042380c4f90e021aba6edc72d08d137660df81fa9b9f08b46854dcd8c3e18da397c1c30e5d372e2dd865a9b8b041c34a4dbb8ec61b9c6b24db98a8a159a6d8c6e7056936b61ee85a49b4f170404783fe937f020c4df80e89b4716dc2b24d9b805e01741b586cf0cf90bde31682f71ab1200614f88008ea71d4c1584d998d9e0da26cacc6d024a31626c9c31d037535ee18380f898130c8c6044d798dce0aca2b5c56b058135c623e813f02251d6621387590e4935b601e80b100d91c7620183cd06d21c4c38e4d6b83960e4a6b4c0c702c104c60988112839b09ac12981cd0479358e1ea850499bf12dc689852e9957021c1fd4bdf8cc610fc29b4b2b8226006c050481f8c66184a3a4c74907890bbe1778c0c90270f741fe48118a8a1592403c65107ae0fea1bcc37106f2009a3fbc30500d6055a3fac07d00f62caa3dec6291ab11ee65ef874683e701dc03d85bf03e6096219ac3350f7230cc3de47b989e21ee219acc3306691f9603e8077003e004c226c89d07f10cd622683350fc7204427887f48f9f0c6c1604335866a0b3c3f187cf0fcd1f8e19a82cf09e213b43f24335866a1fdc27887e28ff7)))) (q (q (ReplayFast.packedGroup 6 0x3692409c5b31025078e2df81e28263032c0984ceb8c5a197c17e8cea86b304841ac4f1983163db2760c3a1005e01726b7c0411add302e60588ca851f0a3c13f80a09c8700fc0364bfb863e2fea6e3c5651d620de26a0c31f0cb533ae263863e975f02fc7064a8384de394a521cdc70bd5289e2a28d40940b01ac08684bf02ad27fe15682ab0a8a0e0c1bc8ec1144127965218a2709522a0a4b8cc8d18da047c64f413b8c2e16dc09d832103de3d642b382ff060a181c3078bd11dd236a47aa413b851a16dc09d843f1906198c14c86759a9e2c7c2f5420180ee01f41fe413b8b6e04ec6ee85650a922fac33a413b827622fc2db8eb11f220a5c1b9820108b6059c27483d5050a006c7c547bb821e0b92221ca211eb508060138f6700f201dc04a8f4682773e442db8eb10276159430686070c1e15243dd8443004e072c03c807d04021eaa3ddc13b1eae16dc2b285491bba16dc6a88675969a0fda09dcf910b6e3ac41b9813b0c1a183c45f8443134a009c03c84e8888703ac7a1816701ba13a408583d50a19103608482e4827716dc7588f5704820a5c2b3840d00f201dc03e83fb02762094504809d0a16026c198807d00f2110c17c867519ba33446798ceb19520c4c26e87ba8ceb0be404d8331099619d44f2444383aa25c2219c9ff09da2812206cf910b6e3ac41b980270ace3d5c1208f190ca6103422d816709d20f8c1ea8d4f1f1910360618baf081a132c5178509086608746688cf319d632a4204819509ba058435c819f07a2165c75b8cf4886703ac069816f1e5d10365d780eb081a05ec10f821d1c8510361fd8433088610325d7c3e31cf2106c5d74f199f2216dc7588373004e03ac45f845b02ce3c642744f918b6e0dec7674f578b6e151c2b38f571f1f0f5c1428f8d80fa3e2e14c80a09f1318c41058eb89b8b087c1098dc49f0f183c30082e29e5f3cbc0aa4f6b9b7e19f2753c4a3091a28d2282c505014125c675388211ed525864b0897083c7152c0f185669f0b025c0dd4f83830e060c066873a9ecf013407c4e5b8866396a775c2ad1b15384e7b38a1c9aa718cc77541f59c26354a0f2c1f503c93de61908187030603bc7bc4f81845a09224f0c4ff1efe05bc29949df93be123425189e09eff13fc5f94f7d897613fc2994f7b8b92169a720c62f1c813de603c80269eef194c0c34e619cc208ea4d2c07d134904ee09d8b7509cd3dd619388ea9db7180c76d4f4382ce3d0a40fc453103d3dce79e83909ee309a413785a69edf09a411d4e09806a38225c7c0d3022126c60c18b8f030d26961aa80269347268c4d284a31361268e24f89a29edb03140804f6b930613bc4b94e7b9cf602124b3c11305c925864b384a912c1079619081e4922324442744f69883a0e4a7aecf5d11c13d9e4ee832713393d966c581809eaf151c2db8bb90b56071c7ab4f6385de0a9439e4e9f87b20fda39ec73d05bd25864aa895b093e25820f2c1e51de23a7a7b0c26b0af93a7e07782c293f33a7c4fc470389e229222ccc7030b313b861a98ef09d4f3a9c48d49a38952268a45fcee1117d3d7e17280d781ae184a7aecb21045a27727adc6331c813d662b3860f05813d5e2d585cd04753d562b3860f0a92152c16388ab81de009a454c8ab093e22a2778c2a70552009a510c2ab1441390e085815094430ab401348499092210c2568a209093129c24f8848929304bc4a449239c86248c7788a869ea718cc22b82ad0c25389e6c5818494133d544f9cf531c4d27b604783fa93cb043416f498981e60b224b8c98912e112764f289ed13f2127450449e593e6128c24f89e49eab299c553849d15f93d4e251849f14913d463168f4a9e9f033c06886129e9b02640dd4f4b855a0b827a4c1ab01413d1e0dd817e9c5b151c2da8e2c9e8b03340c14f4388b613926a9c61d157528ce0d7810d05f2354a428c49b10b9122e428848b094a123c5194f41894612bc42a49f180363c9a4efc9df092e27c279fc3e50cb53cf6317857c90a329c442f84991455122e428848b10d53cee30f8abe9e7318844cd4f379826060279ac5810b1624e2799c3f503093cc61a98394921725042c6890a962f160c58b4f2f8442054a796c6310af93cae78882c09e5313145e447d5896e1f52793c01301f234ca792c43900d613141e24f2393321c8a790c6291e3d10c621885369e3f197c2618d5e9e3b197c26187d4852710e41494441888210c40504f1b892629aa78cc3eb03093c5e31786131c1f153c7074f1580d60892789c48d156129de2788a768f731ee42af42dd853e0b72788c1df03da009a6c1c6331b053c3e2dc83fe9e1b115460b4f0b95ce13c45484f098e1a1a12783c17107f13c160f682c69d53162c42e4ba98c422ea2431c4a7091a218a575c7bd15d51b4e27d86d309f12b2656484ef15091d4e14f8752917f3aa454448b5917e13bc45a4f038116061a76ecedd15f53c062788a929dff13c45504efd89e2246a3dec30d0f793bee06f81d5058d12f625e86409df30c1c3204e45861e1902459c4ed09e222ca16ec1d705b909360eb8e45049929d62788a74912713b44494a7989e229e253ac4ed14e9397e2178e5e9def10742854ef58302060c02280f89de702642864ef1895628aa777c30117f93bb60f785689dd711543094ee981ee07d41634d358c7a34d431584cc9dcf) (q (ReplayFast.packedGroup 6 0x35161a8836a81af035406b4c9380e6097c6f14acb805a017e056805e924704fc2e3436188320d82397c0730e5d21262708d508953248c4248acb095e12a442b4c61894e12b453f4bdd9446289c2c08e12944f285c4eb8327132d288e4c98a11064e274a23dc47b08ea184a407ccb318c2049c649480d9a1a264a401ca2117b91ffe3198484820b048c08247fd9c6e01723fdc0491fe51f262e48fa28f0f1e1c32e87c91abe18f428e830f08ee13323fcc4f115d11fc605d8e428fdb0c9c75a47e78aba288a3f1c97313760c9c4fd47dd937a25e419389fc8f931e1c21f87c88fb716bc7b847c98c562dd23c9c0b901411e1e0a285af0cba0a646a24753802e00941be43e1809a0f8216cc6210ea50b3e0d78f28828b0b3c0a284ef09da0b620a2c145059e13bc3c94145828a1f241674145859e05142c8807d00ee13bc19685bd20161f6a226c0f31a650b3e04d809500ee01e4167878703063f141918d7b05390b3e3c3814500fa01dc6bd844d059e0fec100843906ea1e4c278880f0b162032167cd7b059e026c04a85c1199e06e414e444d80f201f42738077003e004c355844c8f0f1e1c64187fa8f0f05143c388030b2216143ee8e4b0ffd1f5e2de8a2682ff01dc03c817e8f2705143f8858b0fd90b3e16787928f5734346b08d0a8f2701dc03c87e302fd0b6664187e6859f0b3c16c87d705b20b3c0a2858b0b221eac3c987868f571eac80887dc8f5716f480c4787828a200c2c587fc85b30b6404a8c83203a06ea16cc09505b206ec64182cf028a1eac04a82d9064206ec30c809d013601f403b801f0b7a0fec1988e7b1a550b663c385b905b20b3c0a287ab8f56162c3ebc8030f9313bc3f84787866a374c30c807d0f0d1eae3fe879389de1fb23c3cdc5068d0b667d08334859f01f403b801b0f56333c29182cf05b23c9a167c145199e06d4167819d1ad61f5c3e487b30f0e1fe407e87929af7320c6674d6b8136333c0da833100f201f427486110c06006c167811305da0b8a3f1c077003e006c009801d1ef203e2115c5b91d09051681287e30026007c00e801b1af635ac04e839904564094330862b028a406a6bdd025013a007c3148ef907221ef40a2901b0c7a3be4812809500261ef4314809d003e0e440a281bb00ee01e40bf801b1af5406e3298da8828b13046af86410ca605146994ef98f7a409480d8ef900ee132404a81bb003e004c00e8f789df318a477c501b8c52406c2648e44828b01dc03c81450305406e812809500ee006c00980790376406a812c09d003e209461083911e420e62811c5b50fe934662e08d188b333e0411685990db5408611688d6a03f1e342d4501d863a27c280dc0f902fd0cb62de832d20330dd410050178c1e15a280ac5bd1b711f2e33287caa027026c198501189de1f6a39cd00f0e71352604e809b00fa01ec6a4500f93320f32806c07d00ee402e21c83faa013027404d85d90d4a17725d9c5bd17652d365f58b4d07f52f960f389888b7716ec5f2428f87aa1404271427f8b8209fc147844107aa0fea803c64f097614da802c4bf179924ce2c0888292633cd449885851265400e06281990201400673b857c9fff106421085a49ffb06d42994cdf99be02827fdc6871ae118960c78e028a7714ec3124ff9832e3db2760c0ad1d8129465488a5115cd3fd62518ff49fef28fc5288a228ceb193c32a86749feb12a453f4ff38c2e19b27f8ca230b1628a27f7c6170c2a3f9a66fc50319bd3fb62c2887c9fd72a04256885a90e7127c25388729fd3127c25388749fcf2a445518a998afe2a62768c1ad1da1281617c8a049fcb185c7f285850b162a2a7f2c6171fc72a3c2c08a96975f193c32a8bae97932a0c2f54baf888a2f545e44865894e2192223c5cf175d06de3278447036e14da7f0c2a1045a0c627efc4770d410d861b084df1cf13f767a780269fb707ac2df85668887110c0134a8388422a0a7ecc6470cb53afe062818b1d7d3d1e2a68f469faf16f42b64fd585da2d027e9c43f07ed3f462e48b829f9f195c0c041ff84c607fa7e6c0a500bd3f2e208839691af342c19388d684f709ec2ec4d959b2a04bc0918c9e9f9303240804fc7819205827e2c31d03053f0e0e7823a9f830cdc1e54fbf8762382a7dec02900b90c5e15183169bdf09746f7468f8dae1a3a7ddc3230b6a39623d0c0af0f413ee606981129f6f00fc07c4fb5816e06ea6ffc41706b60e626f7cdef1bfd3ece06581149af303946bc4fb1880610a27d7c651102112f631584bc96870c1c0f78fad058219643298b430acd3eb6302860f0c7a19442b34fab9de2009c07682c29f5307bc2a282c10cb2159a7d3c6110c0a12127d2c4f902c236fc39c4fa38a9a15f26e9c31b1ba53e8618d81ef1ba53e7e2628bbc9aef0bac6bb4dd385d62d02501ca0309e227d205fc079017e374a71ec0531c793e7601580c7015605847b5805c9f3706642368f6c9f330ec44734f97818e06240b041d1847e08ec0e885a49f2b14540c7840a8d3b00ac34e4f9388ca0da27c6c5a31c45380670087069f1733241668cdc9ef7187c6bf4e018df60a8418b446f889e11ba0d1c0ab0346380402e4ecd8a8e16c47664f5b8c1e18041724f59854219ca3acc02d0eb13d5e0e782429e33047478c4f478b5e3dea797c08f16fd262619089889dd30c847744da58cce) (ReplayFast.packedGroup 6 0x3f0e2d285ab04ea3f0a837c375186139160ea8e6a8a9713043158e44838b152c0e28566a0db008c60687671fa92c76571822d1389297e1c780a093b7276c2c689ac949b29345848a5f163941ae03c80a0a0d3193c2974ffda02a0df2562cac509de2a026a9c61f1ff9215e6a98442892b125442b50678c8e184c832c45b08b2009a831c5c112e141862a390559b8621127b5cf971ed641526d0c2711b420b82428c48d10a1417e22d80dc9c3f01ec70f505d88da3f2282dc4f5146934fe7b48d3e9fbb00fc7ee505988a61212469c8dd0afe234a82bcb1b164615fc5885055805602ac094805aa0a703042254c0d85da3032828c6050c1e15f2827c1d511f1413611b81d2a0970f747d1433b82ba0cea115c5c90455380620a844a8677380419d4dc38ba62e0a401c09b1442200a369c07109ba102436941e983ba07a401348038c66370c4014f759eea23ca736c9b70b0a26d218bc327062d242e736890aa09313c457d4ee38c1e0ab47715045818a26fa12fc26304be32fa80ec0d502313ff631089789fdf06248224aaf83de2aba763c1891d8d07ee13181fa820b062c08249e18c1a27825d5c5bd17552b2e1d68aca9a8317e46a04d7b818235ea264c6671ff90bf617e84c8960f0c3c5834fe582924072692c41d1a49310e0608c4297cb0c145f24fd38b723f4a7ddc6451f753f467f28fee9f7b02947de4fcd80523f327cdc1391f6906de26281b69f1b106c7c64f5f82423e6a0fac63503e93a162dc8e8498ab0f0c62a45e78b62179a13dc5af1fa1041e322841f0c8e354413d808480071084083826f028a1e4c0014df38c8e37cc0424f5586423d521acc0c506b13b6e1568f5e93c3116476d49b18c9a26c240fc65313c11d0600a8740892f191c40f448b892e122a742c65d1d091c063808f6c9c171a8470583fa973f16942d5841f173d411e6b48de71bd1411605381a49f9306447e450438a6e19441fb4345867e0d1432d4d418c02183c3038d40a08316f421c903f86ea0fda746c6631d1940f60ba83faa0730c9c81c47a98c2e1ea281dc4490d971b2c1e245bb864616ea81cc2a3178940de3338c030e5d40d621c83f6a0670bcc3974e69841639a210ac6290a8a36e410a8eb8a063131c18786429d23198c7484bc9979214da817cb1b164617145904d7b882a35ea39ec73d0221141628283df01413d062a3813b143f0dd46d148458b56169413a85da892f211424b8f40908b211424d84a7143d2116421848d108940b6026837ca05715147575029817a06ea6f7ccaf192a048c6314b41997e0c4c66042f185e22d020e1c1c31bdd409e151875a8d1f00d41b4868f0105405e812860d17813fae6d9857c9f3b16342c58a66939b26ec27889cc939726e427889ca9e6f2a8c2788af89df72bec2788aa49d9f062c0d24ec982561d7a763c1291f3939ee30782ad05560de46d14e6b86ea3f5a72ac04d1cc60df2712c021004a2ecc1be4e1581ee03bc7074dc7809a0d5a6d7c32713dd13e6204851509f136b609587a11b5e1d7a34ec0c70d3930ee2048c3a9b2b08b476340d181a239526bbc5650bce15247354d4196ae0e52558c66315612c5e30c8ef11cf6184a586c41d04da0282530c5ab07d60962525ca4b14c22c342c7858916012c365308b171619321e2d98dac962f15645308b1698b3009411d824104ea372a62ac1490fe12fbe1828988976f16e45e84ab18c8a2fba2e6cdc71d622e941bc8ece8993132431686408b9717342e5431f863e3bc41634aafa02e363a538c31b1ba6012c6bb4a69894629f2250c31f03ce3f5224ac4950942129c2568a6890e721cc7f544a1892a1284557497188720ffa250c495094229c243bcc9d1916047c635486b89ea2afa42bc85710ee217c244886a90c725c44318c87025a3162431c1270242315242bcab110c6215a558c49f1c491cbe333831d176d097612e872e901f3654407429b85360ac2488c6191a8121e648884e48e9b1da438583388e873cdc0a8459b8e8624bc190859b0c5e2ac481386311316186c30286370ec21cc476480f310f22a2407e8e148e87166c2de862f0c62262c14f861b1562409c2cd86370ec61b9c73882b08b3718c44c5862f15622ba42cd892f204e3a74463828d0e85166e3178ab1204e18c44c58d0d15d222fc3178ab1204e1d8c2cd87438b162bea2cdc74d0e5a0c843178ab11512113c57486050b3611a477d87428b372ba41b28367149216e421d8d5507ee369c57b83c7118e166c11689cc8e871d0c2af8af70b720f747e85027891a2a22812c3dd0da927b62e089ec9b67183c30082e08b33171429f859883ff16fc0f58db881270b340498db303fd407601f8b3c800b101405484dd02c21ae435b819f0d160f340028082988709bc2f2829c966b02bc59a4a4f863635da525ca4b1886293c53150198baa176c20d85aaa0230f5c7d1500b87361a8202fc02f0742017a7f9c411028a02827e2c26f163d34760c78d1c9c1b0304706457b9a961a0403041fb859a07ea2bac5750af6184a26fc50f09be13845e04fa38b662e0a794c6830db21caa1e5c123031600041e54f27880e099c6f14e0d84de383277cc0ab025e017271ec13d1be9371600c806c87a70f4c2254d7b8bca112a2d1c54d0b4615f26b5c3ad015a101471e4399883e0e626b0c40306a20f3a692c4771a49))) (q (q (ReplayFast.packedGroup 6 0x51473d85b706ea392c50f8e6b087618042e683f7081a0f1411082170f7637fa206c3750b6e10ec2f383f7028a173420689a7899e354423b8f42881b287c3008e6b05f2084c206486798da32340948cb290cb05142b6837317650a3e31a813b000507262a48d3e800707247468a0d1d160b3c14784451a2205144258ddb04de16e4331800290b73dec4328a6a8937219c536849b10b50a3e0e4828f1d1a283474582cf088a198c6888145109616e413789a700070bb4152832120da2d443d8821300062b424d3ca0b090e160455d8885127a269c54d4867894e12344334e8b896e282a506ce8b141a16245294e33890e282a506c28f1d162c124f3ca0d0b12279a53bc58f1c6513b62768a7690e321c424f88589d1b3a345748f011d1b16041478af10b020a3c7464ea795e23a362788a9a925724ac27889149d170a3c2c0858f14b5383e2788a249a230a5c0e441d183a216a216bc2d705c92cae7b38fb707892b862d785c90bd5083e31882e105c6083c5954449886e11240504a7f9e3629fa568c5350a5e0cc474982de85af0a9416b811301960b0a555c087014128fe64e812318d5282e0a286631d19212e33185b91d150a3e0e4828f0b9f0e3c68844fd93f613c4505428f83920a5c147884b0b9e082c3188ae0851f072414b884b147e0a3c4258ea715a10a3e42584fd15a20abc555828f0b1e269c51a44fd83920a5c27e4ddb91020a3c5494d11828a3a1a570c2a505da242a568ca2d0b1e2a4a555c8810b1e214a51fc9ef0b1e2842485c8d905c1173e486858f126d13f648582f9041618c42068145064a13f40328e0f0afa173c198490b841618c40a288a520a2107c743484b85ea072227ec20b044a07542f642f5850a0a640a28a368393072417a858b09f91d6e2788aec85eb18d43ad81c90b1e0bd23adc6350eb607244858f3505da0a942c585811572212c4418d110ec61cb424d8a4b147e05141908c0d16a241b479580df01ee2a5c0ef84ef089e2b44234906515c1242e0e4858b0eb6160455c884b1106126c4d38a96909707242c5875b0b022a5c3ad81c90b1616044ea81c90b02162c3ad8ab91e76156c1778f348ab7113c2468dcd0ab61d8a3adc75b147e07242c78635028a212a3adca3f0392162c2c7875b14622aac434890b094e29ba485c58b10d2426448f8f3b14de039431b8db11afa1d8c2ae85f11bb51d6e485875b039242642c589428eb707242c588511eb1156e37382a111f2156c3ad49a7889e039430f8dcd0ec61cb44d34f598b162a946e687630e5a1b9c3b0861f0b16113c7ac89a701ca20f24d3d09b1b61242e51f81c90b1e18d45558ff1213212344858a3f155637343b186e70ec207242c786350c3e3fc422789a71eb323e42ad8f58a1432bb42788a96a13f13b4568509d9f3a245a84dc55d08d13e76278892c947f07242c58efa946712dc51941c9961e28fc31a85911f3a0e240e4504f835e05627f5c2f9028a10345ab80269ef7126c24688589e0f18c4136826f1fd51036156840c8393072451f8b0e95c30d9421c83d91e0e13a251fc585160907260e48b0e90973e7418e81b505e6199c51f834c83932a4c42581c8947f0cac14a8a37870e0282425d099051f129c49b8ab701ca3dec4e941c98b2228fc0a28ae105e61cbc1368295014207241c3884a839328fc179872f04da051414a80a12132082c2c881c9146e27841474ae19102164451f86351f3a2aae17c81af041618c40a28383098a01ac0ad80f1144223644524a3f9e022b942c28ae1147e0e247808a7f1e022b942c28ae1213224a4555861f147e155c6e687630dce413c43890791389413e10582f900d6089482789c4a0bf059c82f50998c620bbc19082a5028a303483682ed1faa082c3b3838d12cd0bd61c48f9c8393082c318831d035a0bd403582250512426430686070bf215440e4804701e2061a84cc2830416426484d45ed8bda0ce284dc6310afa0e1c2ec4edb9db6259a84cc631041615f414185d1028a0a540504a3f947e164457250979e22374a522ca4509e228a2757c0d11d5d425622a8f16a1270c2c2644ebf823a3afa523ca4709e228aa848c70314cd3df627f905892b736dc397495592aa13c44ad470392c63e744d78a53145a3df4381508f86462dc27bec663211e2434310907910a606bc2778a3d21223df451a5091891a3dec74e80df181222c283cc4a720f1423e33184ef147a191c2dc87b0906b25542538834a06f36740c044c9836a30cc81b84c89f3b294c7ce8a649b5f255427789588ba717442e980a0933f0c9c4cf894e928f00b44a3499f864e36bc4cf4b838ba2105c5c14327935e0c9c4b141cf839e09022f4c5e920711d5613e875497d318845f44e8f9d1e3022846ca4109da28e2845c11902ad3cb61918f2ca11308944d6c0b900d902ce5c780b2934f269c4d644d9852a1362746c5b9087e2f265e48e8ca10f0f6c816508589e229124d1c9a31359420e1938800934f269c2c589aa9e5b170404782588d1b3dc405a829c846316d432d40818066091c0e080810d1a08c2455c0f7115536163318d84841b08347965081818239da83fc0cb0225035e06b8112a0fb181431e507b8cce06e41a6507981ca35fa3e5c5b90f9541de091811d164d41d60f78e1aa0e7052c6044f8b9f16327a838cc870c1a2ed2773c04d1dcd) (ReplayFast.packedGroup 6 0x159c48084f11209159e2b18835000618d438181e11b7620840ea88af0b7a159c29c8ba908c2240e5128585145122be001863502761c0a41ac00312a9158e0f085630b1216440f08ad1214117b64b584f11309158e2c4858f151613c453b40d19afe18dc06f876303021bec068446383de2fba159cacf09ea2ada0f0c8af03fe0acc0f08a2c856707844848591154907860f088af03de24e20f0c959121a17b424688af0ac62564001854509de118c4818835053e0acc373870703c2267c19c41e18a8a05144ef89e30b7a078427f8980906b121c41a8daf12ae13fc5bc8c3107c62ef2481c63512c2279424e88a92042268a2f6c959121a22bc2b189591206000c4a785bd1b7207544cf85ec92b3256448485911285256625185911212256445749819b723d0c60148c595e6281c4c388c50f5627224acc9591207240c41049598006266a492c4f1130d240e0ea90148ac7158c4578545090e27cc3338d5d036a185c2de8c3107e226c440145639272242445785450c2e24944ac8c310ac613bc4818647100613c4762495983aa185c00188211862158c27789590c8e200c4aa492592121644001893903aa22bc30b898109de249432384f1135624b24c0c617104213bc4c0864709e2261c4d5c5bd100524e680a88ae92132b4445748d98b1e164458748cf8c162eda459c99314222c2c46789d30f5708b43d548af916622bc46c49078c420a7c69d48d994a616441468b0e916b11845d448b3800618d4381858f0b22264c5858a93119e274c58784a3045a0a5c3d58a10915f000c43ac6350b1e4242432c6350e05213e4ea8589135521362a481e08e5b16242c288ae8be33bac17445d9909a213a285c0990539110e45988b4844315141a98eb883eb21cc2c2810c82b316f443240fb81f6161448340fb9212162449c40d182ba3f82001c00302b2179c07d80d106ea17c2068c0fb0b22000c0ac8e1b03de0344725890c82b303ec001815905da0a940f78fa91cd617c20acc0d101f61614221893c81f7000c285822112860346068800301f616142c885d90e5a386c2f381d510ea07d40ac8a0490eb000c43a872d8bb203ec2c8858501a2000c2218a9b0236126c0fa80e520f236c40ea8e6b135117662ec80fb0b221614068800311b2179c3968a0586ea2892396c5470e5a179a46cc5d901f616142218a9a8bb303ec2ec88d90006179c2a38fdb06ea386c2a385910b0a13bc51c9025190e09d462648d9800621d62a385e701a21cb61a98e4b1f11176607d85910b0a000c221888514b613c457881f186ea3c92084c0eb20bd03ee068822100063cec07d8e1b03aa0424552815981ca129c6d84109800603ec2f3822102b2042454b858906ea28a2084c00301f616c40688221028a07c42ec8487091a128c51888690b9a0be40358109209d176607d80030bce08842ec858906ea29922ecc1f101f6056400185e71c3607542d880d104423cec0a2888305f236c406f81af0bb238ac08485cc8bb308845228a5683e3000c07d85e702b217642c4822106ea42120acc0030bce386c0f885b11d6219141108617028a18c4105835314423fac44640fb81f6088455240fb888603ec06882211e76000c07284a7163205647228db082b316241108a6481f7088422180d100061cb407d8a970b12217451440fb84423cec55f888d1632123422782f90b12299403584c51b9a1d8439881af08e603ec0ac486d8cb2173242ecdff2081200e3338d168e5b08845528221209118766ff83f68bb3088485044438442000c0a28ebd182a3f120f0c3531861034600182210bb2078406884430be316442c28a5a8ac307bc7ea40d1800608840f080d10bb215842c484430a1624222b0c9390a170bb415281ef16a1034606885910b0a078400182210bb2296c221c4b70ac103460f0800301a208842ec81451632162422184870a16129c51485618c6605142de85330b9a043c7be450b90ba213c277886d0b7a13fc7a185cc8887088400185d901a22c6430e844303aa223431b8db10ec6039437388f91cd9110e00180d10442176458c85890886142c2538e6b1451142e30e8aa50c6e1d8c39680e51afa17c423483651fad110e735884e83c3000c11085d9088607bc0f0909d0b0a24aa0f0c003044217640f085851d4d0786110800301a2043422181e103aa28342ec81450b7a3b8c2e6810f214218742568db101be0394542905f14f112b643a84f110b9110e5068e6b000504367f48a85095a2172068c10d05f218cc0018617028a23640f881e1088628cc0358a05097e05640688d3d070a0e0451088030a16125c5c585610789110e00188d903c207c408682210bb2185c0a28a0d097607242218c30948b162458c44439b0e0d4c2214a0d8442000c2ec8a0d0b0a16447078a40941b42842c48a4491b3000c2de80030ace0be40868f870c0e185c1a288d88bb3185c2a28ebd071a041c1c78f53141a16c413785d8980707c40f08026941b05143ffcdb91d6207c4013453386ea41042f38d5088af0d346018532851f30547004221800616dc110828f088a36140a285cd0046198c6a78d110732111433185b7096e115c506810f0ffe140c5214d11853228da5e8c32117a12b4631a813a84430a3c0018635044129b64558c0c941b185c32285471ea5124e1cc85ea881b2a242498a728443)) (q (ReplayFast.packedGroup 6 0x38c3b18ba90df6150c2a086710cd61adc36281d9138a2c747f08315032605820fec1090c4203b42c580e1093618dc3b0873103fa2a4a131c4f308dd07f606884c50c42162c21c8389177a13cc2378ab681c30b14084862101da16142c582f501a218dc3b082d909fe1fac48988590fd22a3414f88211b7600dc07081fd071229aa0fec6f101fa2f1416881bf04c607f4366866f0a82114433944ff81da162c084888101da04242c58907126d0b664988a8b120e21ea162c2c5021203b42c58a930b161fe2162c49b01a20b6424382c5021203b42c588b685b3126c06882d901da04242c5888101a2162c0a284ff0c4218dc3b086f101a2284429e854987122ada29ed03913a513fe17f83830a7d126e076810903e90b6626282c5860a06bc0798bcc83eb16142c58b048213034472580d103ea01ac0768585058a24040a2849b06ea39ac2de8c31090e20d40ea85cd0a72183c2a482d90e9211740858a81021213b20fac90101a20bd40768585058a07d424dce6b03aa208449542c581a2392c06881f101a2051482085bd0b9a0b144848d50858b24040688e6b03aa03b42c2849b104224f2076c2f5000603b4162849f930e13c44b743718aae0e24459849f1fc503b606882f5058a03b427f87f705ea156c1b880d1058a03b427f86210c6e1c0c3b0819d071214f42788be913ed0dc61b881ad01a20bd416280ed09fe1c0c3fbc3890aad1c0e06882f5058a03b42ad84ff0c4218dc3b1876107121b9c29e84f1122e2a3c7598e7f01be302445c453d95e62b94542892d155a14f414f8ea48ab703b4162837105ea03440a283050a7e0e0c27fc8b309e23f8a076c0d106e20b1417a814501da121c68783750b7a30c42e6860d0c1e03ac0858e29021203740b68d7681db03b406882c505ea39ac0ea8aa510423e721bccfab00423caa162c2f501a2000c1628379115e25bc27f838912ed13fe00182f5058a13fc1bc899111d23ce42ad894a89ff0b140688371098a0bd400180ed115e01ac1828bfd07121c0a162c0d106e20bd4162837908720e247cf8fe309de13fa162c37906e20b1400182f51e72034421c8f9f09e62a9417a87f71073123455f47f785ea18dc3b0873108de2af455a891f0a7a20e21bcc37103e20342162c0d106e2131400180f3035e0c840c08c130fed03b60688371028a07bc1bc8305058a0b04076886c89ff13fc56e437185ea0dc45524839853e22d46be437181a220e41b8838905ea170a41ec2ff099120e617a885100063ce41b889031072221c43e88690a7a113c6868763204e20f2481c2f50006266c17a885100063ce455f8d0d0ec21cc422788c581fa11ca1b8c8c505ea240c08680d100060dc473581d5120a20e44108830920b0bd400184f1130e241c49648c585ea240c08680d1000625bc48089171c8a20821b8c2f501a2000c0a2837106f23ba41e285bf09e22312481c0d11c9603440a28903120a19442e685331213059c7bf490581a2240c30b843906ea30c42de8bab0faa181c6f8490390ba03421bcc60f054e0aa41bc8eec86e32f646c78aaf01ee0dc2480c0d111eb07bc73548ef956a160455c48ed926621f21b8c3711de1232626288c891c7392c06848c98cce283a45bc0d10712216a149c66703720a4a428c85114de129c43448b395ca160457648af800626442c089948c3f187c3108976915b0a7c4a548a99936049c6334897800625bc2c589688aaf343c2c5855685eb0a3417a48718b02289a3d5c4dd1ed5106e20d89b28aaf155c53f441b92d22a3445b8dcf13e90f160a2887085eb1eac2db82f501a20f1422286631b0a290c20d904090e307bc7aa43c58f560bd406881450876287c71a8ba50b6e10ec735837510e2225c10f83c4912f10ec2db903f0c6a269a438cbad097e18723d5c2f501a21eac43882cf112d1eae17a82971122000c459858111aa2c5450b87ab13ad21ce43985810e59225e44b85811526129c44048979536129c44248918006264c2c0899690e3213c2c08a93093e2ba2427ca9b093e2bc241acea312291cb663088708e0703cc154908a881b0e2420684f11e2514fe2b181ed03be14fa2ecc08b1c710bd617a80d08acf262c27889728ac70c845a882c901ee3bc229fc32111563bc416141e1870622aa068c1e11212034431a8a4b03de05142de849d9fae0dec7aa40fb8c3e18844ba40d181f6034424e858514c912760f08a5a81f707842c8858916320346146849d0ac6034424381e10c6a38cc38188351206129c2ec909301f616143968a5d204227aa07dca55115a40844f440d18ac6000c0f080d1127e03ec44888e311da1eac14b88f481a3158c24e81e1109e240c0f087030c4220d406885671d6611842c28ba90a7e2972068c1e10e0618840da831d112e161439680d114b9225e52a80d11159213e2b188ae906b213c2c289a88e07000c4ae858512bd159e52a88ad13521eac4f44563893a07842c885890ac6121c2518a0b152d158e2b1858903c2000c49f80fb112e23bc47287ab052e23da2b1c5890b2212740f085630c42159c42788d116261eac50a81b5063a03422b3c5630c6a0a5c09d85890b1e07844648aff139e1eac4f345638b1216442c781e1000618d44c6813b132912760f080030c6a158c2b388a912c2268c4f29021093a0a5c4818e4d093e161452045678ac6) (ReplayFast.packedGroup 6 0x22a64548cdc91eb16cc1ff488b8afe222a476c58b11d922d63a280d08e871d0c45a463f8cbe18fa43eccf9074e31c23a2c6450e8920f67098767a05e33823a1c5910b1e21f2397cc110a69170e322861306b615dc62785ac8ac70bfc4cf450b812e084219ac09f0a150c6e26684d50c5635ca161cef118b20b0a17fca270b06288a161c60f11ca3bc207dc2c305de0b0c084806b107a0b0c08484bf01f604220fac1f50b850ace159874285af154c47242d18476169a161c2ff05860b44527895a85a30bfc161829502120b440ef82d70e5e30cc455832b0ac50b5e17f895b05850b46161831b05fe3f544ad42c385fe0b5c527810906360b0c168833503da3bc41bf84d885af0a5c07781090ece0bdc16882ff120a0b5c2678495028a000c84b88f5065624023e5c5090f9523d617f82d701de0bdc15d81e703be242447a849c9213081c7b148f5847623d2480c36f1cbe37fc1bf8aab07f123d647a86011201215e6a48856920b04243b380ef028a0e0484b41cb8aa616a40e585da91cb0f6c36a48358b8a2c123e7c4f115dd1f2e1758cf28ecf0b440848283066a1d9c14a856386fe0282159c5630ad615fc159456b95aa13d455d456395e215fc574432d95b62a8a184cecb0c6d0b4614b82d085d72bf456f84f515810b4608482ff0f9e0b4430c831b0592182c302860f054e374c19a8fdd070635641758309099e1254068849c8613042417f87cf05a2186418d82c90c16181430782a71ba60cd41c08fdc85d7042417f87cf05a2186418d82c90c16181430782a71ba60cd47ee838305060a2411d890085a3042417f8dd3066a0a0c2b1838311c907c6622806d007e0b22084c2ff021207c410f8dd283e30a5c08482eb066a14fc0f8830908c624120f8c3350a7e0064196810985d60bfc08481f10e5e0cac41a41f182120bbc0f882f70ad507c63e581091f4204241758633054a29c430c835703e20b42480c5b30b4d0b4608482eb1ba60b4417b8a4a82130bfc084872f04da0bac41acc33052a028428184411b49042617582ff0212182c77789010ad7135434b4109866a0bfc08481e5063607bc2b5434d8cda238a084c297066a042418d82ff058603dc07782eb0c3214fc84a89011495042619a834d05760aa430282ff05d60c6c14182951ab204240d680a11ac63d921a6c29705fe2d44302831b066a26246ac8109a12212a426a883502120d32482c38d14952376466858d11b9240e4ed89d0920318ac6ac41f180ee01f404a809d03e123d610982e0859b327466d82cd198d23963e78225054e0842084c1091dc11a5e254869691c70d341d783a3075231d241bc6450a9a0c0e7209095004d0bae175830301e603dc196c29500d90c0e17f82eb0636087c164430182aa35b2175c32d05ee0bac196866106020c0c4ad84cc865b0bac265866706021342175c837052e0bac17f84c911c60dcc19681e491c70c6c17582ff021219b2175caaf05d6199c51788e5069a0a5c47148e585d6199c14b86511175238e47190991495238e4328a4691771a8420883fd116f021c225483d81e63b42175c83d0602122c14b88b7069a424452582eb05ad22de14b8834869b0d341cf83a718f90c060d680f306010b5e10582d6916b222c2c6887e910f1a841fc486d8b663f0a435c07d07b60382434ccc9024e3252404c5b31b96154c13a85aa8b4f40642d3427584ea08ea2d4c5a70b5201f4194434d9a0a0eb463b430186020c6c404834c848f32dc6408247197d0c26180831b0d6235640a48605061120de18186b08ad716f41b9856a84a3094476c48358822414a16bc31b054a18c417082a50c620b5a405ca3d20b62922404c2c309fe05423fcca5914c91d0e3a18afa8fef377c46847e9845a22ea3a4c4210a191d0e4358adc8e0741f4161449da05e1272366caf309e22a72362c629060e18f235bcf2d04d23d5a34ec445175919ce03d807704b119be1b29062891b2a4c2468ab68cd73ab453a8ac28c9b025404d829c8c97026481d45ed89c237822e6cda7134a27b224ec5d519e907ce0f985bf093909ae13582108ab702bc75f45578b6e34a22a8c61917a107262a281c88a9309ac7834543864241b224dc01d093515064268bb2841b1544106453d887e3c3a27fc2db2039066e326864b0336096227cc1951f490d6601583588937005c712446f831e13e2230c12d0d3911460c78b34800b065400241e583ca158a059cfb30165090e121825888373cb4121c27d04850de621f85b919062f22028c08b00a10bd630c8dc71e0a0d5a16cc36f06ee2c5a0c9c06b03250b46152863105da082c1728619021e3c3478842c59dfe2bda0fec7f9152507c622583f8821307b402682c881f701ac079819281db25ec4b240e380c6100c4b640e1860a3bc41bc40d181a2038c07081f103f9038606880ed0b0a038c0708003028a07f4162810912d6239441b80e5094e13bc4be8e6b0b7a07542e68db1121203ea162c0d111ea038a0fec0ed0b0a038400185ed0213238c071c00301da162c4c980e1821203b42c58a9301c20424076858b01a212342a4849a81c30b14084862101da16142c580d1000607f4070806b01c6244c5458dbb0c6e037c1c487630ed21bec385819314063a3c20d4193863a0c2c0d6874281c7188427784f1125220244058ae3104236ec31b803708c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0e29a8b970a6d022630c83210112079c17582c70c22182c30286b701120c841758d330b6a2e0c3aa408985d6022419082c901c20c1418380fb0c320d340688e13065e424434882c306de0b1c18f82f486df1864164832101120bac1a680fb01c20c1c0688e13065e1a4416190911a660c14154836f09a23b840248f031c4e14ac6298b7886df0dfc245836e86ff0aa43028321071a0df47738049171e3df4713434d81120bac190854d0bb6073c782837c863f18bc0f684d106990bae04480f70cd90b0e1f883ef1a56061a0e7c2a9054e183c1908d3304ea0f741bf408986420b240708305060e18640e781e705860b1c84886110c16181435b8321058e182c30c85b5011234ac604408986420b1c3058d3311c61344480838d030e022418f42c3839e079c0708305060e03ec30c82b901ee0b0c068832f2122051470986911c2a11641ed84111d5e08140e98e231e790b0e15c81e70c3219142a685b520460adc4558b5706b615dc2d242b78a9a081482641cf86420b240708305060e03ec30c82b701a20b0c0e7832f2122384c348874308c60e2c43e41cf858603ec15b80d101c20c141838619065e424470988e30e861164175847d0c5e11d452681cf12050e2e294852707e6061a161c0fb056e03440708305060e186415c80f701de0cbc84881f11c261a443a1846308b221f423a8f16856f0c840708305060e03ec30c9091071634cc19782c303be07b415b883708b2236470942c386420b1c699805105850e2e07086450592186415c838b08aa209c1ae835b0835115615c854d0c8a03ec30c862f0c26115423d82051a7222aa23dcc431e790e2e07082b9060e42442a68645060a18641ed41cf8d22073c46e822d0715118e2528a910b1a2a8a22cc4d1091621f220dc5731f450f6e471847b09a10e2e64b811f18c90dfe19082c30092389a1b7ccfd075a31c2164c0e1060e03ec334861921220c843a280d112290b066288fcb0bd50aee3508fd281c30c8407040f38aaa03ca13ccf71053909064d283fa8413176c01341f181a220920e5c54d1b8631342d541359cde0ff2079c329039601ec2d440e181f6090430c80e11562034419780f3176e17fc6b98e13043e1a42079c2410c32038446782c081c303cc12080fb065e038406885d5026a1c6c41e4135848209e429f801d002601dc7bc81350f4a025407080fb01a20cbc07981f105762d0c2b187e5041214a445442bb9c260cbc3b3427981f60384068824104f21c6c709832f01e61d9a13cc24104f2197c381824104f2197c35480f31f9624a41a98c0f07f205dc29a427981e603842ea80fb01a20cbc41e40e18482191407085b31cb1038612080e11a7214fa104c7850f0215fc3bf40e1848205440708b5103de03cc52540e1848208245f280e0841303cc3078d490a7e006413c824101e6183c6a4853f054e00640a8820884f3079c161420984d6422428581f082a30dbc2d983db206903ce1bf80f308362fec5a88fa917fa1d0407d832f0482155c30c815106ba0e0c6f9848b09a215d47c5845882a3153c0798b510c320d742e140f381f60cbc120855708361844154820908c62f9407987a5035e14fc0c08c1302a20554035909112123164494835301a2384c6c584e30a3a293448188dd045a33541cf8cd684130dfc154841b022a09042ab8209059207bc1c1909109a21d0c10f88628413006400f82a908360454153860f0482155c15d835307060e2c776909109a242243a1827904122e84404880e8b4321442c5885a8aaf197c362445981a2267220dc38d06ff051429f42ff952624142c58a98851f027c199424181f6168417f8241051e3a14120836f051e0bfc1208dcb01a216e421d841a84830bfc14682ff051e372c1a98025048203ec068832f0aae11648488e131e160dfc1c68aa70b061f3a1bfca2f099633e41bf8cd888b31cfc6b985e30635106e74f8a7a86ff0d9c3f442ff851e03ec6e587d7109a0bfc1b7856312550bfe1478dcb0fae03ec17f841b1176213419783810fee0f6422c84e306fe14323fbc2b30a12340220dc84d03fa00946e5841b18b203ec19789330ff221ac1b38cd50b0616343fb8b12926703ec1978ce085ff0a3c6e587d7117603ec1478dcb01a2384c3eb884d05fe267c25e892906ba0dfc496850d09c524b6159850919ed24ae1978ce1117721ac2788edd05891fa654f87e91371106e0f3841a8faf0e0c147838d0fae372c06888bb2122245679b858d1e1522ee362892906a6194445d83f68bc718145fe42eb9922315c1d08c8e851f03ec1978929010a113429f8353122a0a3c2dc87b10bc60fda147c0fb01a20d741a9832f0baa0e0c1c6828f07ee19443628e1305d5168629f844d889a36a2175c5a105d524a603e835b0a7d24562d982011e5e239629f87498aa6176e62c88e48b431d24271459d812e02642ed41cb8baa0ca42d0859d0136072a489c26f053924465ee8cdc90db3fdc7fa8a5090d72a9471d8aa08ad715ac578480984364142175c4cb145e14241758cfe81eb17246c240e190da21ac69c80f501c2077c404490990da21ac2a680f503be09d2482cfe3154521b60f68d1484d709ac11240f58c8a0b2416080f50c221814307886c84eb16cc36a82750b4921b630c886b10d9240629589108e831d0408a47678baa1d9a0fac1f520ad) (q (ReplayFast.packedGroup 6 0x2f0207dc2050b4902ce2ac858f10ca162c1b882eb011e1564068858f10ca02cc1ee8813076227b2059c2f1071a15642c78865071218d40c980510b160bac1888323099e187c0598c9f213a074c256907901f50bc6175808f048a156431a819301a219142c78865023601ac17883dd102627b41de832c85e3156431a819301a21914028858f10ca01ac08d82eb011e09142c58145071a0e2430f86370ec61b9c84e82f107a20a4c196c32d07150bc60ea82f087a33c541e289ed085e42021e2c3d70ea90e362c0858b0ab2427c45942eb8ab2163c432858b06e215640c980d10b660144175854d117e0f74643868d18860fea1c5c6691a310bc617882b0856f05240a68c088527053c839419380a204361448297021a199c0da81930b1e162c2ac88651e7210e43ea8da50b4213cc1498917123e18dc22787610e620ada149c10d0b1e156443281930cce06d43ea85a10b160b92086c289052e064c2c5810d0326162c84e858b0ab20a4c49288968527162c74e8dbb1172039441541938b1e15640c9829310c9064e14b85810b1e162c2ac88650326343c1c4875b1fc5064e185858b0ab2163c43281ad0326037c24f8dbb21390e062d9809f07ae07442d983d7082a0fda0c9d00503250dfe20e8da4839f16cc0e740bb817601b21b7c0cd1ecd0d8e7068e4713d90d3600b8242865b2d3c3948b6a864316e43328d56817702ec6c0431f8bfe38fa078c0f11e050c5e2d983dd190e174c42243079026362a182c0cb1de909fe45084f1113d077e0478c3304fd07760ee81de85eb08ac50b408d811a0ddc40942f1854222b2177c67d00c10bb6028893c85d716042c58931115e3a7446841ef800607ba172c8df1d3a266a15bc91f11d211c441842a5898a1a7210bc5b1042d083e156820e847319147e14237832a1b4a10bc09f20c10826449889484030c747ec41f39b3a17c207ac5af01e907860cc870083bf08dc53040fb94de03f44b740ef8bce0342028c1df00a203bc15280fb0c5e0bb4105890a83bf014417780ef00a218c415281e10416259c00d854281ef17cc81c40ef81de0c1c07b862b0d52014407d8321089a14fc15286191d0619245ab40f781de0c1c5a180fb064201442508e97181a0bc407b81df058e11340f9853f1d06175432882f5117624b20f6c37d0401043e22083fa81df03ec30c832101de014417682a505de30347ea863301ee077c08781ed089a29b41c084d5042e1a5c5ab41ed8b720c847ea82a505da03ec21f8663042617ac37b82e0821f0c84028856104723f9c08784f115f22b9c2bf8aee821f08e4087832100a23f540ea84a10ac23f9c0ef82a501de186410482b6821f0144176810f01df0c8411c80fb00a2128417682ef181a15847ea80f701de07540ef81ed05ca16e4175844d0a7e29ec17ad06507b213a4271817116ea0fea175c5b9181a03bc1908fd505de0a941768551042617fc4b342e596460b942bf8b1a85cb274458188cd0b322c2215bc32d09de2b4c4e088c10b322b5a087c10f056d0aa63998472842f085c154806c85b3107436542c9812a01b2163c62d0cbe18f215fce2f0de50af625b85308573386c06842a98ee20b82104c49706c62de2087c213021d07b61548208821f07b40ef8645054a03ec30c863310ae0b941708553021e404c78842b7854a2d42104c32904110aa68098d4902263e1a153c5d3185d08e60018050840b108442241f3864203ec22688e483df26442c2898c83cf0c5c0f38d0a83c30bb402841d3939213c44db41a189da2b12070ca791591014602880e103de37ac30785b71dd20f12070c0fb03c201440d080e1060e074c70941e181c2068407d832f00a216e42a882230d21074e06886450b5e15420d0c0fb01c20c1c0e980d11c26014418281e115fa06841468f5c83c303ec070830703a603444fc41a193ba223c4ce81a10df2342a0e9c1d3051a01420e9c0510b5e1914070830701f60c143d8901b03c2074c254849508760a140f88a7a83a703ec0708307060a0784028832f1c2616bc32287b12036074c53d843b050a0e6c2ca85df09ae0f740f98cfd19f6100c1e8870d0e4210a4056822318e107ce21d85af07ba0fec26780870a0907c61ee8cab0a09074e0708051060e07840e990911622160c58d41e181f60784511887101f601447a3827b04e2168c2cd84f10fc507860708051060a074c43981e101c2014407d81d31d9618dc3b4870b0b020ce450b41e7844e057480b41e181c203ec18289930e5a220450889d903422ba20e9c0fb060a16bc32287b12036054613d83d71d0d014607d80e1060e074c02881ef03e605420e9d07500a1073e6b183dd10890146070830700a207d2044c0970b3a0742028c08900a20514145827d146d0146070821d00a1054606889dd143a26747ae88d680a3038410c80e1060e01440f8808902a20c841638e15131e074c0f0415181f6414460a891280a3022407d80e102a20c84699805103ce0b1c19786110c0a16d45c181e70a9a3cb404782d90432168c5bf405180a208740704051811205442a68321058e0aa415385db1a66073c013806700a1054607082bd05720afc2a68089060e03ec30c85b30e8a1fd4334843902a222ac10281d304720adc14e85b3010e356c1fd83dd1cc1022607083070112292a108c09f0421022607082230111) (ReplayFast.packedGroup 6 0x7446ea83fe803b3834210853480370bcc02886450096007400d807d02263e1c13a41ff9a7207fc1eb84d883ff18cc17986a90cce0a2414a829703fe18442fe860f055608e42d882831ede16b466f85d3149507fe1798289052e18cc14a82e1040e09c40508a1304161aa41c28a4a839716c42f381ff109a300c075818707d6072a009c013059103fe06280fe8703061c0c180cd1f6d045623e811486ff0fec1fb808b06f90d0e00180b2865331a463784dd18b50bde21b837085d70dd409d42179426085c6264085865e02120afc1d702bd0b4618e82ad8cce2e9a149c1d705421ee212cc62b0c810826201872a840708d412c41ab9e9a39220d1c397072a02646e241698c5a18fa083cd6d1f6e050c7a240679f6a3dda025c04b00ce000c1798297020e05a2033c00305e6019c025861704ba0bdc0d184d10991068e17b84d31d860a5c17b82f307021f2c24e854704f5019e105804b00ce000c0b4c3d905ee0bcc24a84cf052e3b3424e40678096000c17b848b09a2082c103820305e604ec24e85470b620a24168404b809606ac819832b1a260dfc26c404b8356012c033816905e60bdc24a84cf117e309c3188383041603c4510829320cd05a614b82f700060bcc24a84cf04121272025c1ab05ee0e6c17981a30c62082c0788289044a012c0b441a383560bdc1cd82f3066e0b2c14482ad092a133c636816903460d0c83f8cb30796327a0d1c31d05be3ee4098830482d312542678c6d066e32340158169068632cc433843b034505a666482cb05be33747dc8ca902d233443a58f6e855b0a5c14482f705e6084c24a84cf197a000c78588d303ae0ada12ec60305d506ae179825d0cce0ab40d5833f07a2115a156c1b504b906ae17981ab05ee10ca12ec2f705e6134c761831d08360a5c525856f0c62082c078834304ba35b41948ea1055a3edc0c3425d85e632cc21d8cc918da02ac1448f6f09b23344200825c8877062c0c48c9f1f7232a220dc41b08670a5c525441b85e606aa1e5c3cb1c6104d6145813485eb18cc17a43ff883214d21fecdff1f963cc41fb43db8cbe3a0a1ecce4b10b90f4617b84d0820f185c08343c58c8a16c4401438d88920dc2083c63113fe082c2a28ebd020e3b6a1c5c5b71d623e44426802687033af420f84d886ef3504798856486e70dcc1bd8a2086e316bc2e585ea865b2bd454f41f18b6607c2194d07f030d0c1e10586b305be3d4474c42f5855a1eea176cafd09e22a9a149c60d1eb63ee443c420994f60f741448293052e0bc410481cf0c06114c0789064839f16cc0e782ed04f50bc61bb808b10250a4e3a482f106fa0a5c14942f18e920c742d983dd002e022c13a881307f6183419081510d562ed20e7c5b3039e0bb65e0816701e50b96323820b05ca3ee443c862d0c2a0bae30686111db50b961058ea105be1bdc82842b7928215fc49d42638e66098a149c813070222dc6aa40479d720094023827f8d42382c1fe427b976a321c8128ef31c3d09ae112813f05bd08c62d98bb507ba03ea104c3890411012e02581f68457231c27888bc841318c42a680f104e9081677e892e83db10f41be41c78c8a08c20d5c20b0c6239a47a58112803f004c00f81ec81e30084155820312cd02ce078828d016503c605980f108760baa078c0b301a2156407886630b02282c57084871122235474e82ec81e303c431a855903561254254838910e506ae2ac858f10ca064c31a855901a202cc142805101e20c440d584cf038e3d1c13d829907ae395a0e3c32f122106ae0c980d10b6618d42ac8145071207c40d58bdd1d961d3431b41ab8b02064c219415186fa40b478140f181e218d4504806b01e202cc2c0814502a20e244274151890e071a078c0b301a216cc0a881ab028a0a1407841dd8b6605ec7c783fa81e33d241eb80f082a3156443a80b301a216cc035828502a207741c481450b0207c40d041dd828a071e06885b3038e0e1c74341c7850a192c6ff80f082a3064c31a80b301a2156425f8d530c6e1da438581510ca608ac2c08bdd06720bd20a8c0b301a212fc6a986370ec61bec36e828500a205142c0815102962e740c3815d00fe071c2a68f470b92321c113824b04fe2e6c10441c7810e05142d9861d07d603c20a8c4bf00d605442d985d90ab2071c1ee85090ad62b1465a851919dd071e02881c7044a09ac684855512fd03c62e581d0816703c405980d10ab20adc69c832c81e30bac07881dd0ab216841c4858b0c6a156447684a7120903c62ac80b3056e03c20a9c0a715b103c62ac887503ba121c059819301a206bc29b865301e21e945de820500d6054c19482931b16060a149c5b30d19054e075903702a5077614982e5011e0c8c02880b30a22064c06885b30c8a18d469c81dd0622309c68c82f11a56201c3aa42f1811e0c8c60481831f0632cc0668fb7171e32f46368947193d0776172808f064602cc0688559035e03c46048183019a0ca40ee82b7887221d20eec3230b66369c0ee85cc85270b94047832300a202cc06885591a720dc46048183019a0a4c7b383068527023c19182450b66191408d84c505260adc178852716c22d6459f43718a520cb61e289ec85e316cc1fd83ff210e061a0e3c1f7038e1d72172c0510b160b944a142eb8ab221d2102c5b307ba14041fd808701424154306832902ce))) (q (q (ReplayFast.packedGroup 6 0x1640ac815b192a062c5cb81051991056e02c80e10002022406a811302ce2e5c0ad41678112000406a84ff1982044c0708caf026e33240c680c11292331a0acc0e100020224307860517ee2fe408d80d71bdd038604b8099012a394a000c0c1198e11ac0708cc302b2059c6318ec10cf61a046e486c108ee120c6648c9500023f246608ca31ff2065c64481a1035b05ac65741a18a36102a0b3c15901c2330c0608cc7014602c405b8c81195e11dc2418cc9192a146c0b3868b0d823b3a0b3c0c11c12331a0acc159016e32bc23b84831992049464a415998c611dc2418868820b146c0d08c6301da385a070c1c501c20224243815918c604140978869025a32bc16d83c919110566044809500860d4c5108d90820b03840448c63020a325416d8d90820b056465780ed0002352c3408e1680030564657818b08d603b40608cc70146041438f82cb00020cbc19b816682b3025c0d8833081c3026404b809502b233040d680e0838b11dc66441ad831a02d464080ed0182331c01484771992146c77c81a18d021b0420541678a3604bc7398ef8811303c404a8099012e02240acce53195d022605c8c630052022466480ed1df219f434380fb8146020a044c08901e302d46404089813203c45cb847701da030466380a3017a02e46318089026a333407d8dff198a3ec42ef8d2c826b101c0ff40fb818201fc0788bf717f215cc09a83f8811332bc39287230cfe1a1c07d8088826b23d41b040f18182331c66580f10a2e02f465740f181e2332a07dccaf0052016407680fb1f7903c60608cc7080a03b407887250e4619fc34380b5017a02e46408caf18c635c40148fbd191203ee77c811b1bde03ce4a88cc881e303b40608cc70146109a076c0c1198e0eb4070c0b918c5023609b907e811335c4644404787c6331200bc9cd011a011c00b808911ae08b4162408981c213f2023c5b3011a091402388bf07ba07f42a380879426393c13a4047917e005c070808d139a13f40f386fd0dd239fc0288204802f159c0d08efb117e333c0468245008e16cc3a483dd026a02242a687ff04ea005c076808707f607b440940eda09616cc1644089917e011c09a83dd011a09143a485b3199e0564076862d05f6022407982f105fa12f4078802681e70f7404682450e9216cc1bf8d310896105483840ed826a16cc070866901da03cc1788a4a81db0f742d98c87046203ec42285fb09ce105481e8744808f023412282c5139a08b402388bb0baa3a9c2c2857f0b320bb40fe81d50c5a0bec7d68da119a5011e0468245117e038407680470ee22d6a023c2fb0c5a333c028820b038a3a0c0b386b3060e36cc328826b160e011a0d0ce9701db000c17640e181c206b40768ccf034106b607681d3000606b20e9c0e1011a091407680d102b30f7409a821702b106b6076819303f906862dc86650c12068406840ed80a2081407682ed01c2191c30b831d0cc2136a076c1fd01da038418e864717ea0bb20d0c3210fb609ec72d81f081db06842d985b903a606b4366857f01d9074e0e9857f0f7a26d427889c6835b0a8404681d705363e020d0c08d03ae16cc4e5832d021b3e0465c86de81db03b42788aea81db1ef454a40e181da16cc2dc85bd01c219ac0688a7b0f7a15fc0d040ed80a203b40d68a7b0456068480a810c845706b453d82970b0a03820e5c59501a106b618e81ac81db0c740768a7b035b1984186831f1ab103b602880ed021b19ac001810c81db18d40ea8051121e0c740a280d100063d042f380ed01c20dd441085910b0a12a484681ad039507ae0c282271cc90236046822b03d60bb2172c8cb0dca37ec15083231e5a089c18c8c0b02ba06745b841eb8006078c05981fc839f392c09d416785f60bf425e82e4811b0234115413582ce116c5e0408d917e0f2c667808d026a05460f589ec826b333c2178754811b023c2e08ccf011a18540a881cf16ea04d404785c103c60c8c32383e309c6180c3088c41069a0d5a0e7c1e31b4e27b470e835507aa07a4796828b1cad05466678d630ea902362da8e2d011a2e0c046854d199e0a2c18b408d811a333c14581510c1a0f748388317082a27b20a8c4e307be1d52046c5b50646023c1ee881313da03ec209860d039e0234724855302a10d8e13783628797185432e83cb079e16ec32388be879f110c2dc8fd887970c8c115437b9cfa075415c4373909a300c2a041c58b7a18b430a86471022392c2a2837b06e6184c83381c513c10f16314862f09a10e0e19186170b7e0e0c32d42e794420b9a1c1c6071fb507ae1ea875483c738b404783230b7e07ac0f1824286770cec06f87c111950cee0478323181206140ce833a867f185c1e2432b81561daa179ce130166288a164c7f50ba50af61a88c3b1e12020a06ec60d0c1e037215bc2b712690ab62ca83ce8513051426c4271883a1432103c41d09b107fe2f0842883a3135c28441b9870a1362025c0c709ba13e200dc2f300a2191400d832b0372051402586a9052e367c26c8503071e07445258d130579074600d8645067e0ab20dcc01b06560a240dc807d052e07fc2d981d083ff027403e807b16b906e600d84d903fe06e4144832b0cce16cc00e81d083ff006c0dc86670656110429b85350976106426f401b8cce0bcc14a828903fe006c83d81b90cb20a0c0a284d9003a) (ReplayFast.packedGroup 6 0x50a019c017000205846648033192a3f9401a8511001e318c5988cc70a52059a019c161199200d400b8511001e032c09b8dbd199600cc6318b31198e14a4657818f15b105860b08c95035600cc63141ab806a003c0d0c3a502b5058601a80170a22003c0d0846b08da332c0b0816b02cd058620e80351946064406480830d0a040c5b28160834300d461a80170a22003c6a586c11f923b3c0d68ca282cf32bc5638ece82b73ef4052873682b3096c05040e387d6038c6624147815e003c0148b2c82232e1c7e44033819600fc0998032820b052472140fb8292035a026c04d0cda01e406683530b7a05c43ff8b4c81e711ac2368391083a332a061c5131996107428340b19f923252051c0a31fda21fa051c581111502061a88368808304cc2e340139f92328a007c001023602c4657801318c6028c6648869025a32241e48081001e06ec6ba84a8801f01445fc80b1195e003c66380a30026318c4348cc9025a322408d80cb02f22fdc0b58523199614b46518041190200a40528f6719860af479f8cc48103003c6638439016232bc0098c63014621a4664812d19120f240658041190202940078cc7023600045bb816b19823d8c65184111cae32fc040873b196d028e0588caf001e331c29480411902004c6318029014a046c5fb8bf9018605ac0bc8ca301e6330c11980a3073630da051c0411902004c6318029014a003c66380011a62112c665840f014503ce0288529077a39540a3831b0b7a2fd40d540c3816232bc0098c631912047c64a800f198e010408d8001076e38f418e80c301a60612009c041001e331c0588caf0236000400983c318aa351c078c015018714a418d81ab1a62112c18e840f030a362c5c084cc802702c4657800f198e030c664811b000203c46448121192a03cc009806d002a00640888d23082215245d040f3801e0ee466340f1801e331c061811b08721fc2061c00f198e046c0618c8907721fc2061c00f198e046c06f80b1195e33240908c950002364c7cd8041030a2e3c6ba83b9095101060078cc7023601043b78c628083003c66383f3016232bc0bb8c8917ee2fe408f812d192a33241a38e3c801f003c0588caf023601046b683b50776330c6648177191204842328c9502da030c7cd864301e2045c0018aa681e3190c211838909062fcc29786630a660bfa06ac26f1999030e00780b1195e046c0208d6d0776332403b81b50d6206e424a4041801e02c4657804102ee322202fc25f1ad50106631804119860e8405680b1195e046c08f812d192a332423e8e931f72008c651805f167237fc1cc8ccb198a333426e8dd71e4604d202fc11b016232bc631811f192a04b4664847d022e01046618e9300be003c03b8001070e37b4107405f9f72328c5fb811717f209741d086a1164a331420e8ccb09d6137451e4041801e02c4657811b17ee2fe41a981771912047c0968c95199211f41d98b97022e3ee412e8eb70d4238446658ca309d6333466284dd00060eb42f08a3b1ae62992007c041192a003c66180b1195e017c66488690242318c6448095876a050a02fc00f1986010402f8c9500aa320405480b1195e046c5fb8bf901ae318c08f8c8918923304061902902d605e428f852b1946196c66580c90129030e0588caf0696010464a8bf70236003c661805f01ae318c08f8c891892330402a8c8101522fe40b58d17194603245cb8ccb012b10140028b53198a32fc2cf826904aa08fa02fc0b1195e367c16f4041816232bc02081311912320408d8fb91946044c061800f198602541d983b500be332204ac8e70d42332c0028cc48083003c661811b000201040888db5002a322423e8cc9025a37dc6314041816232bc08d8145000601046f68b770d52140c211847d083e0e146648ccd1ca20ea42f08a62808305140078cc30082322417a80b1195e046c39e8353012a0b9c664804300bf04b46314041801e330c08d805107c1003e1cf8c81001e318c02f80d50cf9003e640800f008200fc65b8c890aba00d407d86c70e260dac078836c801f046c000806d190200d4054821f196e15740078ccd0bc204d439287130e320db42c984a707763322007c0b1195e051408d800100da320410f8cb701e61574028803508462fdc5fc8a8301f61b1c389836b1a8a0db41a7800f198a07640ed824701ca0eec7038c8916d22caa07dc6891c1103e62038405199a2a0c66540f3816232bc2ae80351c121a24363871302d60dac1b68c8901e3003c07281da81ab1a1c70440b1800202c463180d5192a049408e8cc91fca322206ac0b118c6046c00080d5191204ac6648e99002a2cf2076c26901c3094c11d40d78782010c10f908881ab02c4631811b019601447db40b1833a046c02c8129025e37bc0798c8881470af4662403380a203e2000c0f10002332c0708caf0182331c28b840501da028c21387230d0e020c0198029196e087c631409581aa3a6a044c47d199100060008cc30182331c05c8c6302b22cc4078400180022e5c6644001820a318c0008353012900060608cc701ae038465780890002056c3d086bd0d0e041463180b101f632020adc18d0316330427f8c94812b02c464080890c0a184404a8bf717f200cc0188cb71912033c6b740d781c232bc00080890c1e18145fb8bf90236049406b8c94820b038465780c1198e)) (q (ReplayFast.packedGroup 6 0x13cc1db86a101061a9c34381a1017e051c65740bf876e105c05f852907ce392464080a518c605341438df483430d6c20b83b71a9a2fac3508d21028e32bc29487c91c91062e1db83b902233324662800b1912318c015800f0222331c1d58513080a03520adc417198904466648c6300163224015800f07ce0f8c64081a11985035e05288da801b00340058c890062003c06b80330222056c6314111801a035c02183b517d60fa4336821f1b71035e06b800d001e002c6448031198e33240888c63008601fc1a983b5113904461d5815a81af331c054800b191200c400780d711b6318a06bc00d198e002c644800f0d32035c657813f192a062c28c8e02801b331c0058c890062003c6618b311c12318c344869f001a0e7466481ab08ce03a2006ccc71986003c5988c630016322403f800d19920eec08888868357002c64480c5018e32542bc8ca2801b3824344869f015211943af800d0d1d05f60058c89006205a6007815a822302a40058c890062042e23b8ccb01061cd435340b187661a82041c00b1912003c235847d20063252023c3b308d6002c644800f00663f7c23e8ccb192a06647b686a71a961a1c3408fbd18c61a640b44033873600cc7ef8cc907c60ea4663403387361a842358beb06aa01f40058c89001e00046658033194604441f183e907d6010c6638c8100da00c4054808306fa1a243ff8dd1021602c2019c39b0d4211ac5f5841706aa01f41f183e907d6331c64080a9080a05cc64a804701a6010c019417380de002c644800f000203140cc8c2b04b641aa0b4cd71195d0446631839b0d4211ac0058c890056003c65183e307d6331c0238c8101523254088808282c7002c6448031001e3254062818b02c211ac0b1869f01d2380c288848919920f0c26586ad1f96059e32e8c9882c7002c64486891ae105860058c891e323fec353409580163224063800f19921d7c04a4147801632241f381339ae2320207dc0011baa103c0058c890d6a0b5472b826d168102561f18cc2809b13746b4401d80861444663837d0ab2007402684250e4a1c6410f82b90b2501360a28001198e1784026401d80860df42de8cc7003a29942f08ccd043e3ff470d85d4803b051433185eb14161a6400e4013998e00040098353012a010c1da806d06fa1a8475b8bb91096333460280d10bc22c8a04ac01306a61444663800b1912003c631802b015a02541c88401075a1ff401440d592da017204accc718c602b40058c890056144400780010736017434181450db200a42008407009b03540504029828a000421685e11f8a3332009c04d1986144466380290a3e14ac66584050026318c1dd814d09a232640d140299986002c6448467198e32bc057804d0016322466180390a22003c04a8ccb080a063c0148c630776380c6408d6d027e3afc64a4095809a330c2888cc7001e107404a8c9501d6318c0718cc51fbe130c262885f000611e2075c3bb027e2c92071cec11c6e082204accc7195e02bc0058c89198600e475f404d801632246618cc71992013464a80c5012a32bc0c58dac812b06bc0268c95198633240058c8908ca003c00088550ef211b43218ccb10be149406885e706e23aa442c404d99860134044ccc900163224232800f035e045c0b4800310bd01366618cc719920e740058c8908ca00e4298841d0a6e194c0c0850f09ae138438e8cc4808b0e8c6644041805e3be201ac00f07360ed463180ad01c500a62888013801e3ca4760400b801e00a46618035198e004c6408177195e05c46518189002e144405781a50d7e19fc7608c630d861b6435e8dbf0d7605f45fb8bf9176e0104664853120860e742138407199a286c7c68cc1197e002c189859502c6135c6a84041801e00a46618035198e004c6408177195e05c46518189002e144405781a50d7e19fc7608c6300023f9201ac0291986004c6408177195e05c4651818902fa005c288800f17ee2fe401a8c63005e02ac0d286bf0cfe01741d2863b199100d60098c8102e2328c0be8045002e000462a8cc9077201b40998c95019214445fb8bf907ce0fcc662852119961374236840909f100a60098c8107e2004c6408177008a01dc00b800106a600a463180fb076a14dc298806d0ca23da407580338ffe19b2014c013190205dc65781711946062400b8511001e331c05781a50d7e19fc70b83ad198d004e00b807f0066330c0098c63006a32bc0208ca300f203340148cc7028e0e6c16183ab0ca20d4c664902d03ca3d9c25d8e0a805301046518173006a32bc0098c630066330c00b8bf717f200a466483ef0a4d00a601480a517ee2fe41f780830a421a2c66586c11f29010601a8caf0026318c01480a5002e14440078ac71fdd00d60098c63005200cc6618017001e05ac6518035192a04c42358f7f0082056c023ccc718c60eac0444041835e02940298511001e148c1f18ccb198a08dc26e825b0ef610445d04035801e064401a85230a52332c664905d0d4e36fc7e384dd008d00d66318cc70052003c1d6815a802700cc6618013012a32ba009c013002e00cc66180fb00fe067429b865303060ed40264013802e00cc661803501f63324288800f077e01040a18c95195e3b3c35f8dd106a601340798012806b02a40538cc7195e06bc2e34033802e00cc05480a5014e331c6318caf0872) (ReplayFast.packedGroup 6 0x3e5c63186b50b8e374409f8c95008b3c64018c46b1f7d004e003818f001e145400981a5014e03c2009c6bd0d0e0fc400581331911001e0ce8009198a002c6448ccb002633240038403198e01140188c6300563be433d8dc90102330c1d888e706a632540798f18810306746658013001233140038403198e0114664800b191200c4631802b1df219f43678465010100c60ce8ccb0026002466280070806331c0228cc9001632241dc80311986119404a84831432209c35980231456000c08c4095801632246648465033a003c64a8155018a35b44df8c80808b3324005839b075e318c01883a3198500c604a85c6800f004c6648ccb033a001c1d78c630062331c00680bf190100c60098cc9000e0ebc631839b19960674005803101f2330a018c01319920e8c003c031199a036c660818d002633246658009198a01d40058c890002001c631802b0156042c0b440078062333406d8cc11996000407d8007008a042e70f825e800f004c6648ccb033a002c644800702220034640810b198611940a3411180aa3254664800b19123e641dc8cc308ca1f6207dc0af014e331c64080771c1901160188ccd01b633040098cc9031a002466280750e2e1aec6f18713001e1dac3d08511198e35ec1df8111198500c606d8cc1031a004c6648ccb033a002466280750016322413380451986056c6408031014e00340b180fb02d3014c0b44163801632240ad8c81014e011466180db1982099c0c680131992332c0048cc500ea0e6c0b18c6300a6378c1ac88e71929058e1cd815b1902003400580451986004c665819d01f3000402180f900d9056e0228cc300263324665819d02c605f463180bf02b505f61d5815a82c7036c6608267031a004c6648009198a01d40058c8902c6318c029802b015605a66cb8ef882c70114661801319960674005810a82b70fc4663410b876a239c1804045802633240058c8908ca042c0038045028f002466283510016322401c800f06d21c5414880e8808b004c022410b802633241d18009198a01d40098cc901b633040c682670082318c0058c8908ca0d9408580af014e331c64083f30772087c65b856d0fcd04460048cc506a2002c644846500720da2085c009198a01d40c6826706a2002c64484650072378c38983688083014c1d280ab1b2e010206dc00b1996036c0ce817f035103ee63185c701f33e640aa40f187e2320206dcccb001a32040008077161902fe664800b07360e746b68cc3012b239c0aa40138026332a044c3f102c63202023c99903a2375a019c145000217846a18ccc8027000400a8477002611dc138401588ee107428e83b7089630440b384ca8013002400a8c81001a0edc0198fdf199500ce0238caf002a320400680090066020c3538687028d00560238caf0112332c0c783e7198e0054044c047195e00240058c891fbe11dc044839b0776328c6318ec709ae362200ac047195e02bc0078ccb002a145c0d2408988ee17b200ac0151986002400786bf0d7619fc04a8ec118c60eec3504047808e32041f380888163135c73c40898002003c03e8009198e022405884171bfe02fc64a80151986318c760867f01b3331c63180ad00a600046f68cc1032e03e472b8c93197d02fe09e81170a920282058c04719020024000803d029a2cf2044c0151986002400780950cf63b04631814d011102560048dc908ee020c6654089808e320400483bb1ad9011e023800908ee332c04480a9017e331a044c0470016322400a8cc30072042c0044047a01600040058009002a01fc644800d008e318c661803902d1011e6a3814d078603c2019c009078e1a8405f818a802b00241f58c81008e02c2004c015190203640048ca30066332c0ca800b1912031c00a8c811992003c232875f0d361a8c6e486e11ebe32541f38cc7073a144c6d684b1195e11ac0448a888067005464083eb19860fb45fb8bf9006632bc6f88525002d00ce0058c891992002465180c7001e1d7c34f81891b5a03ec66340098066331c664801519020fac661800b1912119401c8009192a05b4657851b0ab500260048095199500260198cc7002a3204664816d195e002406cc3eb198500260578513001e063c0d286bf0d3e1aec03e83c7001632240008ec9000e00240ad815908a100ce00a83e719010056664800b1912003c00a8caf03560034665803319460f8c6618465012a411464a409589c23672019c015195e003407d869f012900561e380150222332c6318cc90066328c00685231c0900ce052800b191211840be803319850056664800b1912003c5fb835b0362330c232800d0772347c0d081ad08d6325400a8ca31bd21db47e440159b160d6c20b8d4d17d61a8403e8021002a036c06c8485106e21220d8c3e3001906b609c8cc900163224007800117ee2fe45f5806d188a010c65b80511dae1acc66184a908ca210c4178859073a075c66383e510520c8c69541ab801632240188cc9001e029c0c7851515b106860058c8919922fe45fb800107c6330c23283e506b6105c6a68beb0d4201fc00784530342332c82c81ab089614440d68625195d06b640f8d2a8223318c05281108357332c0058c891992330c232853d0d4a3774254886d1d2a02cc5158a87074a14546318139195d068626b800b1912003c24184e1192a328c0c89046817f)))) (q (q (ReplayFast.packedGroup 6 0x34015839b1b310006006839b0016322400e8c630056001c6578009198a01d40078001076e0ecc6638cc3015a3b04071814506a2366c33d86830aba1c3436c8cb71ac2375c09a859509ae33341288229083e19dc6658cc109ee017a006c01d18c6004c66183a70052332c00a800b19120074631802b001e00342bd8082801b003c00580131912330c6648465003a0024662802919960d44631802b000e32bc1b4870f0dae1c343418c3b1f7a00346514029802a004c661801d18c6002c644800f090611dc0ab8031199100560038caf002a331c01980291996148c5ba40338026330c00e83a718c500a60058c89003a318c015800f00c2002466284090026330c1a88007195e003c33d870d079a135c40581af10a500560048cc50026330c00e8c63001e0e8476080e30cf619f4288870d008e375c82d8cca802700746318353002a11ac7df8391198e100420e8ccb005233241d58513002500a61a9801508d60e4420e8ccb1f7e331c75b801d18c6001c6578009198a003c5fb8bf9005204f47dc811704ba328c27584dd075a211a014c46b1f7e331c20e8ccb192a066400e8c63015a333404f8053000e32bc0048cc500ea002c644800f005219ec33f8dc91e4e03fc66082cb188d00a600e8c63015a002c644802b001e016a00ac01d18c60024662800b191200040148cc708223efc0198c9507e232040528039075e332400a8ccb0812066404181730d4e328c6df804c8073002c64480c5028a0074631800f1f7a19ec6e481011ff2066466081a9199500ce6938fbf082205141a9801d18c6011404082591c1a3dcc2a680d114cd00a60058c89003a318c0158009198a003c20180ad075a017451a86830db200cc64a88e708fa00a46658513199100ce007801d18c60eb40058c89005602b402e867b1b9219fc2118145000e32bc7b681991996107406c401d8066331c01e8cc9075200e41da8353001233140198cc70806007401c83b5007a33241a98007195e0004021806d027232540798a35006600240208ccb08fe3bdc33684e90b7a0a02020c039076a00f46648353000e32bc000804300da04e464a80f3001233140198cc70806002c644800f0a263d7c0f086af09ba1b6465184270152003201cc03d199200cc6638009198a002c644800f198600e41a8839d08ca0da438e870f0e2a135c38686d11ac2165406884b50966144423580c2807b00cc0038caf00120eec0a68699006b35b41fc4033800e32bc1dc80330a52053418d86ac80670ee40038caf17ee2fe40198fbf1a4e010c2e3862f027219b41f781c90afa3ac40a283031f4e111c3554033801632246648cc308ca002466283510072001c657800f006604e464a80c501d21a8c36b83a306d100ce0058c891992330c23283b9001e0e8c42140278066332a009c00b1912003c01580ad01a900360b68c80800f004c0068c81004e001c663851709e6067401a805500a632546318d6d027e332429883a90fbd00d60038013198e145c0578009198a10240c78075001e1dac009800d190201dc0038cc70a2e02bc0048cc50812063c007800104b62c7c666803d0bbe00d4215403d84b6004c0068c81007a330c0008bf717f2099c1308cc1197e094c1fa8345053900f60098007198e145c0048cc50812063c007839f015e109c01ac7270d820692013c0070026331c28b80af00123314204800b1912003c1cd8027198600e41a880e3084e318c39283bb0e263e4c6644027802600346408007198e145c01a401380820edc020804b000e063c0048cc5001632240078095002632040538d711c061a2434284f51ba2347478c8053192a318c208808301d5004e03c804100960024662801319860d440058c890072001c204818f00ea00045fb8bf90822022423e8083192a1a9c6a58055018a266427d86710156318c013803d050a0f4a04ac07900820024662801319860d440058c89000e102404a8c8100123314204800117ee2fe40448083201e1a9a04ac3511ae23c241e6408988220fcc0ba85270cb6112c32e84ca80f30024662801319860d44003800b1912328c26e8f970d72067c61d40418096002466280131986001c204818f00ea002c6448cc90082318c03c8ca30112135c05f8d9d012902fe0048cc500ea004c66180070812063c02580410772318a044c009198a01d40098cc3000e10240c7804b1992010463183b91992002c6448009198a001c0098cc300f2328c03a8409031e012c0208c6306a20254044873908dd0226279800917ee2fe42358c130822209c1cb835d182e138c7754079818e13747648de71f2d012e12d80011fe500c623283a51085009e0de8009198a087c65b81c1197e094c156823c8027004c64a803102c203c2009c01318c6009c65180790096014c0048cc5000e10240c78075001e000428a841102b20caa040c3af00973324022c47d1f7d009e631800b1912002466287ab000d004e0048cc5000e10240058c890b8e04fc66485150062004c0258ca28027010c009839b17ee2fe403c80d308220d4c7df8d4d004e12046b7849a8027004c6648081194601e402280891246318a044c009198a001c0058c89001e0004029802b0156017433d8d1d04b636aa022c00b1912003c64a808918c600ac055805d0cf637240224081802633240038009198a002c64484dd1d8e) (q (ReplayFast.packedGroup 6 0x2f41058d8313e2297a00fc0330712007c00b864f0a6e11dc29a401f8c2e195400f822e818717e42fa85fd0c2a19541368f7104de0b84709902f187102fe59f8123179500ce01986170c2a07d2057cb0b0b8a2c3a054caff106a2c02053cdd50b49029620f8b54806700cc14c81450ce9020e32b86550ce61932020c28d0b6a02742fc8f710106010405380a50516082c05440a58bfa17e42da8f710bea195c30c82e901963bd414580a4814f02742fc8f710c2e17d42fe864f0c2a06cc5d08b830152029c17440a98c2e17d42fe864f0c2a086417180a7a0fe337c525404181060a342da809d0bf23dc430b86570c9e185430c8c0903662e845c185a704a6061405282190082028a052c5f50bfa0ba40f985051f71020e14685b5013a17e47b885fd0cae06bc041818704a63a042d340838bea17f432782f905c60b8409b8431210214da025c2f31831003e06f800e808f012c0238661010618540528201004d02962778a2c8097012c4b1801713de011c8188c2110a628d44cf85e9135d020e028890d014e1704458808313de02944b1899f1d6902963288e83008d020e0528083014f16f452940838bbe029c0418a5a814f1ef402340a5852e2992023ca67008e034203ec6a1173e15346a0404780fa294c5338047016501f6023807d14ce01444b182b903aa0c9c400890c80fb005c19f89ee80f701ec03e86d480231b240084075a01a007a039c60120dd006e19e8339049e06340a9401180360042037cc990ca236e202ec4b9002d003e00786791d1d00f614d8248804f01bc56f803d1802280402e8a3d004e2b3c2998016807b01bc56f805d007a28f2037c05d147a01bc567837501dd01be00b805d147a03442c5858115ba03d456a405d80ba2b7c0379031002d0176028892700ba164400180d10b12163c56e89830b5e2b545678e71104101be0378adf00a221bc4938a7d120e000c4c1406f90de01bc5548051124e29f4227805d002e0f6c4c1829f0c4e03f4038cd79055101be6108edf1599017602e886f095e12ac24c8adf159a3084554405d890e29a456f830f0a96190c55484911599009e013834315bd009e01380511d2e0a344e1892713061fb44614027804e2b7c2c58adc804f2b7401380171e4215fc56a402795ba163451e402382820edc23e802700460b4c30a84d0804f0edc23e8eb68037006c00187c700e6009c46b805d003601c403980510f2a359c0ea80b31c361eb202ec0d10035009e028879f00ea017400d80270326006c0388073014a206c0688585102a1f0c0378e1a814b01c403988190f8e01bc80a4075852e009a02ec0030035009e00d8003004e0abc3d1801b014a1f4c02e86fd00e90296059801a80eb1e5c71087b480df07546b3401b9046006c00b402780a21e5a00dc6150cbe006c7dd8d1900ea01bc03986471a36023c5af80af16cd006e00d80510f3e40c40528c210cbe009a052c79f014e039405287c6814f01bc03987730eea1bfc71040278f9a1ddc3f087b71c421bf437a90391d061e9a00dc0170cce006c60084c3098e0424053831d036a009c054878f0f121dcc07280a50f1502a603a80731f7602a43238d1b0d261a54057ce671b1902a630a8d18814f30042618109098e02bc3cc82450cce0c740da8027015239642d98ba70fde029c3f540af9802130c084879f1802131c2618109048a199c057831d036a009c0548e590b662e9c3c180a70ef902be122806f00e6039412680e5014a30042618109098e0c740da802701520b443df40a980e6346c5b186928037006c00b87f309de077c402401b8f22006c40e806f00e601443cd80a90db6092a054c0711bf63f843e240a780de01cc3a8401b8f22005c0378073067e205c028801b0f360b743d740a59776388204ec07b00fa026c04e901e81472dec5be865a812b1a8441383f881130e541cb80250421020e2bf858314c90206041858b010222ba041c08303de03f455940838b0216140f7808181fa23ba005c07900a2002c07282fe80f3028c441887b00ef162c58d40618646071a02fc05106210176374837a80b7163442940438a8a010a02ac5b50405014e0c88fc6809b1744808404b808a011e0018a66808b0f6c00b40438c5208842b440418006002c0208b1b01ca028a020c0031fcd00f62618016803b005c009c04117be3a4421f803d0b6e198c0098c211cea353c210801d0bb9004e21f80410cc604ec17581cf0faa004a020c6630082010c10e821f02ca1ea40bd82eb0a79010e21f85b7007a198c73a804320122f52021c5b70086130c3318c211bf2326416040438082198c300821d0c7901060218deb0c0e198c2db8be11d7630842948045098e045c73a8ed5007a05e40b780dd00820e2a022c3db00870bac7694041813602742ee403d807a185c331843f03ba1d1201ec547143e3a443c38f408073185c8154033887e005a018c663002d00a602888e8804f35b41c0401d8a8a2e4c2b240158a22005a009c5b71b460d7c249400f8646023c0f58f2c801b009400c81f6801724c415b4009a0721f446e74007812e09bc8004001801e0074631800d0736002c644802b000e330c1d88cc7015a017434186d90012331420180011992109c2148513004d001e006839b0016322400e8c630056003c177800b191200046648465003a318c0048cc506a2) (ReplayFast.packedGroup 6 0x1040ea802f0026266c73e86ef0ed200b47448024805b008c0098aa5005a0342020ce6b00a5008e00183430046288c0258017005e01044c98a11059e2c3c19c87090b0a028a017c051005e014404b8943005a0d0c00640978686005c009800c80f7153403d8097046a0a9a035c06b002d02b616b81e8815701e400b40a789c6009a052c0030611028e16580a50166177c3108765014618da052c6210eca18dc0528635091a0e240fa40a5859602ca051c0a3091a0e2458240a38146004c206884e81472c6455283891071028681280268137339c67184dd194902468168f670a8e017a041cc5d09ba31ca027c04f1c3a17041204081804e191c03140619e422aea002c00500c101e600285d680ef001411c406b800a2eda031c0051a31017e0028f4e80a70ae4025c0b30046011c508804b09462a4a025ca230e9a2032020c9931102241c5494023800a0c740118016807733ac00b40338b0e011a017c1cb127d00b62c880259d9a011a011c6671169007e2c68046801f003c172401586ce011a006c051126d001e2bf8076800b185c32a8619003e0014016802f1d6e005413f8007044a095c0064007800a185400f8025002a011c016841f1c322d141d18b4f09a2195400385e504fe03040178b371d6e0d3c628856f0bee08740a5830b00462ccc5938913165200ec12980c503862cea00ac01f005a001420f86a104de195401980150bca09fc129878c8067088c6118005003e00b4111841f1c32012c023402f804a086c10c8b3e805b00cc2fc85f50afa19542fc801f000a1a842d280250436084c5aa8b3304fe0344012801f000a1a845a386170c2a1fec0e68b45167615742cb8b08804b001400f86550d4209fc3fd8f2f000a007c32a86a104fe1fec1fb88270c2e18640068005003e3f2c7df8047004a0e9c00f80050c2a011c1d7802d099614a428e802f02362f4c61f843f031e3f04041402f800a011c00f861509161344016c3a718790096017802d17d9005610d8005003e17e42fa8655104e1a842088fcb004a15f413785e51ede1e32005c39f008d001e1d3839f169500160a2806b000a001c111800b003e185432a861900822cbc00a8fb91652049483b8b4f019a05c402984ce802b001c111821900820014597806b0016007c2fc85f50cae193c30a86191f9e060c7318015016a2ca40928b4f099e0edc29a8b391a8615f2020c06b000a001c005821d04320e6c00f86570c3201045df8bc300f200545c4812717b6018c77a81830042017c05683b717ad017e01681bf0c2a2db433d8dc103f62f3c1a0805f059609940768bc680c7007c30a84cf0c32195403140798cae2dcc0c0811f1f722e22020c06b000a001c005801f0cae048c094804103023ee45b7404180d60014003800b025e048c055821d04320e6c00f86150caa186400a8ba3171a133c0168b6d0a221a04360804100c703340b880539ece25c2020cb91015617d42fe86570c2a186477a8183170a00840c481a7066e017c16582e904ca09b40708b94802b195c30c8fb90609002e30a888f0432185c2fc85f50caa000c0688757052e0a5403c82c90af9001e30a806b000a007c00a8041001602e410d800100a62c6c048800680a7007c0358005002a010400586170bf2193c32a800301a2045c7b88b990f26031c040404180d6185c3278615111e01e4068828505320e3200ac0050c2a01ac5e5839b003e010459f800b0156223c03180030d02045c3608b99002a3b3a020c09b070e1e4a005cbcb0cae193c32a8b3f017e04a483f80a2800b02f4020800501a2001c1c380bd008201ac30a800501a2001c200809f07362c6c04880010426086c5f38b3f00160a5c22481bb184614443ac400b803e185c32b864f0c2a19540058fd1014605dc0b5813116c22ec45cc8fcd0cf6040c2778052812315c420f8c2c800f17e42fa84d91d0e028473b8007018500162fc86551ee218540358041017a007c30b86570c9e02840638b8301a6029c0058c291846028c0bb816b02622d845d88b99019200141eb8c1e808302f403585f90c9e185432a834900be40a40488f7100822e82048c09101360e1c5d040918c2a035458d806b043214441a4805f0596088c10e839b01b2037406d8091166e15c40528b551d0e34b206dcbe30ae2036c5f84091815a2b2c33d86831b821b6404840dd97fe15c462580db84de397206cc6170c2a11140fa4091884e100404884071d0e34b46ec8c0681ab01ac30a83490006017a020c0c717060a742d382730081029e04c809f0bf2195470680a681a717e432a8ffe818f026417b406b803e01ac06380170132027c21a84c5146e0b6483440c7818e17e432a8017036e13145d780d30eaa09e406840d3802e13145d781b7018e1d542fc85f50bfa185432a829d16b6244c13c8e77000e40bc4528e131871031e26c8283018e344c46440c786160a5c00f83870c2e17ec6ff841d09c60acc61440bf817e2e6200fc01f00660e3c144404b873e307200fc0330b9e00cc1c4804b0066193404d829d017234bc041801f008e031c3ab9007002d031e61183ad167d026e2fc85f5018d020e32685f90bea03047068f610539012e00f804b04fa0cca025c04b00660874041838f0ea9012e00f86170c2a012a00fc0330bf217d400f809b018f027c003401f806617f432b8619003e))) (q (q (ReplayFast.packedGroup 6 0x400c802d0982087c63580dd19ca3cc41a980071d5500461098001800600440b38e970072000c0028001005a0064011813f00223a5c0b384c118a20e5c678828f0ae20b344cb4023805e0892008c03f03f208940018005005a006409f8c9d0292322c0628cbb006e0534658806500d200ec674803f037e015c011856f00de024c3368cdb19ca2d6c2ae8351048a0042011c003000a051400c8069005a13046288d411e6200ac678856919ca0a7401185b500f900fe000821b005d00ee0018019005a130435040398006006401684c1011100be0018c6b003200b4260803b01ba0224672862900de19b477280490ca209fa016c0030d6633b40168f3101b23392016c0030a960062015c0030032027c2a583968047008c00a886a8033000c002802b003201440168c6b1ada068c3548d370ca6041c033402d80320354676402b80061acc00cc02b0006339401c80dd18d635b460d80191bca0254315863c805700e40178c8b0d3231ac015869918d600b469280d7190a0fac0b680528073000c00b865f0e5e000c35480e2805f000c61280511cc600bc314863d0ca2197c26684750072339406e8c6b1bca022c05d40399ece39540678038805f01446088beb005e0e5404c810518d603740538ce506de03a2017ce63072500b6017802d0d420104658802f008a00fc43b80f30096147c0b5805381d2009a025c02d005e011401f887701e6046c266402d800a000c01f804510ee01440208cb10d5205dc08d8f4d1cc605ac315802f01e631ac6128d3501ba11dc23a865119ca00b41fd80910161011600180450d52005a022c041196200fc635811b0262045c645812d19da000c017811b058e1332020c03f18d604bc0948a3f19da322c23e808c805f000c08d871b028a00bc0028f851e9a394a017c003097a014401f8c6b023632c40948a3f005e322c7dc8e830196194c77a403f80060134020804501d6322c01f811b13590116001804500ba000c025804d8e36005a025c0030236011426682c7022d011602880411962046c67681250256327464580cb1f6d0106002811b1f6a000c1638003016e046c020865f0d521c6c08b8e4300da32746458019024233b407083948083001408d8fb4805f016408d812f025228fc6768c8b01960452010c0450005007617d800280270a8414f894c801f22042bf888c8017003c005801301ba03c462f40139a061374656400b81be002c041400f801e037c0058c78801f31fc06e8d06800f000c3148c9904423eba001c003000b03b400b400380a200bc00380030a8e00142d9805309de034c04340038006003c0eb8005015d003e00280030146001c2d9804b003a23e42bf86e5018e37ec318854d0416014c27780d30daa09d403b822700420aac0688315064a37f47408112800b001c00985b3013a191402880a30096007405581e3000a000c334800f03aa23e42bf86e5018e37ec318854d009a01ec5d0908f1812057402f8b9b044e02b2007c08f064616cc007805513f613bc03c400780a2028c009804b003a010403f80ab064617040f1808f0542000c00b807506c6025c0ea80070485025e3dc866f003d01fe02080510146012c057822d005e0a8403f80f5007901fe02080c71b2a15fc3a780030dd223e40ea8e6b006501e6069810e8097004c052401d80a60324051801d012e030c05480af11ae3ad427782270182000c0698a12803b02a406180a30676032200dc2270a9a0282009c01700a6014401780130006198c00e801b0dd61c1403c807f087e012c0eb815f0abe02ca03cc4ef017e01e400980030cc602bc21f829302be02ce0208ae1018d006e0098003003623e40eb807f015d006e05980130006007403f804b03ae006c15887470bdd006e371870b0026000c28881d7056a0394073801a8167014405c80bd054227ec00e80170026198c00184ef017e01e421f80b303ae23e43dc86eb00821c14570815f018d0076029801d01930144017401d803a005c03fc07909de02fa00ec0f7015e00740018017002a0d9407784450192039415a86eb04ee093c03f8f0e81ef0d940ea8fd70006075c05740ef86ca004c15280ee81370afc81c40478136011c19440f583aa075c80a800281e732746768127024a31ac0a18cb081e331ec26e8c7e81d303a467440ef802a000a076c283186611046d28c33040d029e06880a681d7327408e8cb081d333bc26e8ca681c7134432f80e189a20f1431e40478742011a06fc3ad008d03761d3804681b7129402340d98746011a06ac3af008d009e273802681a70f7401340d188a6009a05fc647004d02d62088b48815702fc4a180ab0c8e02d205fc0bf002d001e1068006817f034402380b5017e10e40a840d183c6163400140b5804e13bc05a40cd8c4e03da001c00316210326001888e818f000c58d40c38006384a060c0031eb902fe001879c817b000c4d040b9800623f205ac003123102ce00188a6815f000c47040a980062872052c0031645028e00189dc812f000c4ce405380062a9a025c003114501060018b20805f000c4a2402d89ca009a012cf43004d008e05780a88007005c0168023005e000c02081d50096253441084a3004a0342025c04b0046000c02081d5005e23e4377876900a618dc0528d530b220e2402340538046034401684a30049012e06880230006) (ReplayFast.packedGroup 5 0x1c48f80331576007c000891c801300844754003802e014400980030092005448d40038006004c02888f10026000c0288899004200a4004800b123d00261518039122e13bc227809b00120334113893f0a720282001c051001a000c00989370afe005c030893c801b000c009801f0019000e0288003002e01cc03340038042004c00e80170092001c44d88eb0046000c49f4023a04223ca001c5b100060dda00ec0170026007402480070066009c01d401d802601444a1401589de0202009c00b002a004c010897280270054011801d002a00840098c0b1299004e00a80170056123c010819d0f660124032801f132616f41b98003002613bc4cb8d79004a188c131402b802a00844bc40238042266a00ec015004200ba00ac29f002a0104005804301fa189c227848f00e100566b286e5002a007424780db002e11740038067005614ec300906f156d005600a801d9aca1b943788017000e29cc00cd039137500566b286e70e0e1bb438882cb002e001c00a8469089e01a419c4015802e35941b2845f0032015400a801d002e001c55b8fd7137a0754841401d8dca1cc407e862708e5006600b80491aca1b94398804b008a180430d88c5002e001c55d8c310a762ada005c007002d000600c8000800b01b4022801700ce147c2948005004600b400e800a805b00040118017000a01b40a78529008a019c01a4023802e01b4026804500ce1a8200ec16d07f10016000801700da14a40228067008e00b4002875300c6023c027819a800b00140b78045002e011c0338e1d1b1a01ac036804d00462e4a002c001008a005c0238067003a01b4028814f1caa0134029800502f609fa029c6591e65001602f818507d60012023c54520de0004036802d002e0134013c5bd00072134001401180220002005c00b004d000600b807700f2017402b800100aa012405a872e8003015c29480010a3e014c02e805500f605b43508047004d01ee02b852900ba0154443405380ae0154029805d034601e602b805d00a60154071407780ae01740298055009203847984075954a15fc549405780ae005a037cf75006d01b6022804b0092005a002c0050109000e10a800280d300143ee40679e3e000a032cf1d00050186790800280bf3964001405d8d52000a02cc6a50005015e321800280ab130c0014053898e000a026c4b90005012e6af80028093197c00140458c52000a021c00513f9010600289fa807f0014420403b800a23da01cc00511f500de00288fe805f00144a9402d8c72000a015c00318420182011c005066900660018219043a010a008c30f0005001e61080028003000c02680030022)) (q (ReplayFast.packedGroup 3 0xc402a83788003004402880010006002400b8049070620cc41680211076002c0ea8e1b1112408441f400ba10620fa004c001007d000e00b80030002014441988611102002441f882d0542003c0eb810d110a00f444484ef0035002602483230b82016c18f806680072234000c0510042002400180e5154a002c006801700260184000801f1525004e00180e512e60a7c37986e7056207545528a9b006639ac03a400d800600240728973001629cc00c804080130024010806e8013002c004891b091e2482004c009059636dc006801700aa046c00482cb0016045c65080fd124100360068009006e17a4479400d802e) (ReplayFast.packedGroup 1 0x30002005c004800500b2005c0038e91172e0aea004c0070b720ff2001c0170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25990 : (runProg 6 (evenMask 217) (s25990,get4 s25990 0) p25990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h88 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s25990 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4636,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5631 u63 63) u127 127),Z943,Z943⟩,⟨Z1977,Z6432,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z268 u14 14),(R (R Z4893 u63 63) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 Z1212 88),(R Z5769 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u99 Z2230 99),(R Z6961 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3355⟩,⟨⟨Z515,(R Z5353 u106 106),Z515,Z515⟩,⟨Z1432,Z5854,Z1432,Z1432⟩,⟨Z2429,Z7795,Z2429,Z2429⟩,Z3609⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5485,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u99 Z1793 99),Z6152,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u52 Z2668 52),Z4032⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4720 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5665 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z6548 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5228 u93 93),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z7261,Z2255,Z2255⟩,Z3417⟩,⟨⟨Z550,(R (R Z5389 u63 63) u127 127),Z550,Z550⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5871 u63 63) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2488,Z3689⟩,⟨⟨Z777,(R Z5519 u93 93),Z777,Z777⟩,⟨Z1831,Z6216,Z1831,Z1831⟩,Z2758,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4837 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),Z5688,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z2071 102),Z6656,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5290,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1336,(R (R Z5816 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2278,(R Z7588 u28 28),Z2278,Z2278⟩,Z3472⟩,⟨⟨Z582,Z5415,Z582,Z582⟩,⟨(R u88 Z1637 88),(R Z5992 u28 28),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u57 Z2524 57),Z3763⟩,⟨⟨(R u1 Z817 1),(R Z5564 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,(R u126 (R u102 Z2818 102) 126),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4867 u63 63) u106 106) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5704 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2143 46),(R Z6783 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3303 126)⟩,⟨⟨Z443,(R (R Z5312 u63 63) u127 127),Z443,Z443⟩,⟨Z1389,Z5838,Z1389,Z1389⟩,⟨Z2336,(R Z7740 u28 28),Z2336,Z2336⟩,Z3531⟩,⟨⟨(R Z621 u14 14),Z5452,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),(R Z6062 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596,Z3858⟩,⟨⟨(R u84 Z894 84),Z5589,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1923,Z6348,Z1923,Z1923⟩,(R u52 Z2884 52),(R Z4555 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),Z5636,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u78 Z290 78),(R (R Z4900 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2243,(R Z7097 u28 28),Z2243,Z2243⟩,Z3375⟩,⟨⟨Z522,Z5360,Z522,Z522⟩,⟨Z1436,Z5858,Z1436,Z1436⟩,(R (R Z2450 u79 79) u127 127),Z3616⟩,⟨⟨(R u7 Z707 7),Z5492,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1799 99),Z6174,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u52 Z2674 52),Z4191⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4774 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5669 u106 106),Z1025,Z1025⟩,⟨(R Z2053 u38 38),(R Z6558 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z338 7),(R Z5248 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5795 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,(R Z7358 u28 28),Z2259,Z2259⟩,Z3425⟩,⟨⟨Z557,Z5397,Z557,Z557⟩,⟨Z1574,Z5962,Z1574,Z1574⟩,Z2498,Z3694⟩,⟨⟨Z783,(R Z5527 u93 93),Z783,Z783⟩,⟨(R u52 Z1835 52),Z6232,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2769,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5692 u63 63) u127 127),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2075,Z6680,Z2075,Z2075⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z398 1),Z5298,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,Z5820,Z1340,Z1340⟩,⟨Z2288,(R Z7593 u28 28),Z2288,Z2288⟩,Z3495⟩,⟨⟨Z587,(R Z5427 u93 93),Z587,Z587⟩,⟨(R u88 Z1649 88),Z6008,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z2541 121),Z3795⟩,⟨⟨(R u65 Z845 65),(R Z5569 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z6304,Z1885,Z1885⟩,Z2852,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4873,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5754 u106 106),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2160 u58 58),(R Z6842 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z462 u14 14),Z5324,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R (R Z5842 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2346 u110 110),(R Z7754 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3566⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5467 u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1734 u38 38),Z6084,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2610 u116 116),Z3864⟩,⟨⟨(R u84 Z902 84),Z5593,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1956 102),(R Z6364 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u88 Z2924 88),(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u67 67),(R (R Z5642 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6476,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),Z5196,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 Z1223 88),(R Z5777 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2247,Z7140,Z2247,Z2247⟩,Z3382⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5375 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1443,(R (R Z5862 u63 63) u127 127),Z1443,Z1443⟩,Z2454,Z3633⟩,⟨⟨(R u7 Z716 7),Z5496,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6182,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u52 Z2683 52),Z4247⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4796,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5677,Z1044,Z1044⟩,⟨(R u102 Z2058 102),Z6580,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5257 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5801 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2264,(R Z7448 u28 28),Z2264,Z2264⟩,Z3441⟩,⟨⟨Z573,Z5403,Z573,Z573⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5972,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R Z2502 u110 110),Z3716⟩,⟨⟨(R u78 Z798 78),(R (R Z5544 u93 93) u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u99 Z1845 99),(R Z6254 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u126 Z2803 126),Z4364⟩⟩,⟨⟨⟨Z87,Z4847,Z87,Z87⟩,⟨(R u88 Z1103 88),Z5696,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u57 Z2097 57),Z6700,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z422 65),Z5304,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5829,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2292 u106 106),(R Z7648 u28 28),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3503⟩,⟨⟨Z593,Z5439,Z593,Z593⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3809⟩,⟨⟨(R u65 Z856 65),(R Z5575 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),Z6316,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z2863,Z4444⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5759 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6852,Z2212,Z2212⟩,Z3323⟩,⟨⟨(R u78 Z477 78),(R Z5337 u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1424,(R (R Z5846 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7762 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3572⟩,⟨⟨(R u78 Z683 78),(R Z5471 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1741,Z6104,Z1741,Z1741⟩,(R u52 Z2620 52),Z3881⟩,⟨⟨(R u84 Z906 84),(R Z5608 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1963 102),Z6398,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2947 57),(R Z4580 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4691 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5647,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u71 Z2018 71),(R Z6534 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z322 71),Z5205,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5781 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2251,Z7235,Z2251,Z2251⟩,Z3388⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5380 u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5867 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u46 Z2469 46),Z3661⟩,⟨⟨(R u7 Z723 7),(R (R Z5505 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6194 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R Z2741 u54 54) u61 61),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,Z5682,Z1062,Z1062⟩,⟨(R u102 Z2067 102),Z6598,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3116⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5274 u106 106),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1317,Z5808,Z1317,Z1317⟩,⟨Z2274,(R Z7522 u28 28),Z2274,Z2274⟩,Z3449⟩,⟨⟨Z577,Z5409,Z577,Z577⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5980,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2507,Z3752⟩,⟨⟨Z803,(R (R Z5549 u93 93) u106 106),Z803,Z803⟩,⟨(R u99 Z1851 99),Z6276,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u126 (R u102 Z2812 102) 126),(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4862 u106 106),Z141,Z141⟩,⟨Z1127,Z5700,Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z430 65),Z5308,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R (R Z5834 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u46 Z2299 46),Z7656,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3524⟩,⟨⟨Z597,Z5446,Z597,Z597⟩,⟨(R u65 Z1695 65),Z6032,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2560,Z3833⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5583 u63 63) u93 93) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1902 102),Z6332,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2875 u127 127),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4888 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5765 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z6860,Z2222,Z2222⟩,Z3341⟩,⟨⟨(R Z490 u106 106),Z5348,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1428 84),Z5850,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2423,Z7772,Z2423,Z2423⟩,Z3589⟩,⟨⟨(R u78 Z690 78),(R (R Z5480 u63 63) u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1754,Z6124,Z1754,Z1754⟩,(R u99 Z2658 99),(R Z4012 u106 106)⟩,⟨⟨Z917,(R Z5615 u106 106),Z917,Z917⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6412 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2951 121),(R (R Z4620 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4640,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5632,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6436,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4895,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5770 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u99 Z2233 99),(R Z6992 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3359⟩,⟨⟨Z517,Z5355,Z517,Z517⟩,⟨Z1433,Z5855,Z1433,Z1433⟩,⟨Z2432,Z7803,Z2432,Z2432⟩,Z3613⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5487 u63 63) u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u99 Z1794 99),Z6168,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u52 Z2669 52),Z4035⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4731 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5666 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,(R u57 Z3032 57)⟩,⟨⟨Z334,(R Z5233 u93 93),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5786 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z7322 u28 28),Z2256,Z2256⟩,Z3420⟩,⟨⟨Z551,Z5390,Z551,Z551⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5872 u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2489,Z3690⟩,⟨⟨(R Z779 u14 14),(R (R Z5522 u93 93) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u52 Z1832 52),Z6218,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2761,Z4319⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4839 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),Z5689,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z2072 102),Z6660,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3123 u116 116)⟩,⟨⟨Z387,(R (R Z5291 u63 63) u127 127),Z387,Z387⟩,⟨Z1337,Z5817,Z1337,Z1337⟩,⟨Z2285,(R Z7589 u28 28),Z2285,Z2285⟩,Z3475⟩,⟨⟨Z583,(R (R Z5416 u63 63) u127 127),Z583,Z583⟩,⟨(R u88 Z1640 88),Z5996,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u57 Z2525 57),Z3776⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1862,Z6298,Z1862,Z1862⟩,Z2825,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4869,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z5705,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2149 46),(R Z6808 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3304 126)⟩,⟨⟨Z450,Z5315,Z450,Z450⟩,⟨Z1390,Z5839,Z1390,Z1390⟩,⟨(R Z2342 u110 110),(R Z7742 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3534⟩,⟨⟨(R Z623 u14 14),(R (R Z5453 u63 63) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1704 65),(R Z6064 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z3859⟩,⟨⟨Z897,Z5590,Z897,Z897⟩,⟨(R u102 Z1951 102),Z6350,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2912,(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R (R Z5637 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R Z6456 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4901,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u88 (R u84 Z1220 84) 88),(R Z5774 u106 106),(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2244,(R Z7132 u28 28),Z2244,Z2244⟩,Z3376⟩,⟨⟨Z523,Z5361,Z523,Z523⟩,⟨(R u84 Z1437 84),(R (R Z5859 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2451 u79 79) u127 127),Z3619⟩,⟨⟨(R u7 Z710 7),(R (R Z5493 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1803 99),Z6176,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u52 Z2677 52),(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4781,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5670 u106 106),Z1027,Z1027⟩,⟨(R Z2054 u38 38),(R Z6560 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z339 7),Z5251,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5796,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R Z7359 u28 28),Z2260,Z2260⟩,Z3427⟩,⟨⟨Z559,Z5398,Z559,Z559⟩,⟨Z1584,Z5964,Z1584,Z1584⟩,Z2499,Z3696⟩,⟨⟨(R u78 Z795 78),(R Z5529 u93 93),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1836,Z6236,Z1836,Z1836⟩,Z2770,Z4344⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5693,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2081,Z6686,Z2081,Z2081⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z415 65),Z5299,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5821,Z1341,Z1341⟩,⟨(R Z2289 u106 106),(R Z7594 u28 28),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3498⟩,⟨⟨Z588,(R Z5428 u93 93),Z588,Z588⟩,⟨(R u88 Z1652 88),Z6010,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u121 Z2542 121),Z3801⟩,⟨⟨(R u65 Z847 65),(R Z5570 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z6310 u28 28),Z1888,Z1888⟩,Z2854,Z4424⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4874,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5755 u106 106),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2189,(R Z6843 u28 28),Z2189,Z2189⟩,Z3317⟩,⟨⟨(R u78 Z467 78),(R (R Z5326 u63 63) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1421,Z5843,Z1421,Z1421⟩,⟨Z2347,(R Z7755 u28 28),Z2347,Z2347⟩,Z3568⟩,⟨⟨(R u78 Z679 78),(R Z5468 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1735 u38 38),Z6086,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2611,Z3866⟩,⟨⟨(R u84 Z903 84),Z5595,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1957 102),Z6368,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2925 u116 116),(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4672 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5643,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u71 Z2012 71),Z6480,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z317 7),Z5200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1224 88),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2248,(R Z7192 u28 28),Z2248,Z2248⟩,Z3384⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5376 u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1461,Z5863,Z1461,Z1461⟩,Z2459,Z3635⟩,⟨⟨(R u7 Z719 7),(R (R Z5498 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6184,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u52 (R Z2692 u20 20) 52),Z4248⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4798 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5678,Z1049,Z1049⟩,⟨(R u102 Z2059 102),Z6584,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z362 71),(R Z5269 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5802,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2266,(R Z7449 u28 28),Z2266,Z2266⟩,Z3443⟩,⟨⟨Z574,Z5405,Z574,Z574⟩,⟨(R (R Z1604 u79 79) u127 127),Z5974,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R Z2503 u110 110),Z3718⟩,⟨⟨(R u78 Z799 78),(R (R Z5545 u93 93) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u99 Z1846 99),(R Z6256 u28 28),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u126 (R u102 Z2806 102) 126),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4848 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z5697 u63 63) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u121 Z2121 121),Z6708,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z424 65),Z5305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5830,Z1370,Z1370⟩,⟨Z2293,(R Z7651 u28 28),Z2293,Z2293⟩,Z3505⟩,⟨⟨Z594,(R (R Z5442 u63 63) u127 127),Z594,Z594⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6020,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨Z859,(R (R (R Z5576 u63 63) u93 93) u127 127),Z859,Z859⟩,⟨Z1897,Z6318,Z1897,Z1897⟩,Z2864,Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u35 35),Z6857,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3325⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1425 84),Z5847,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,(R Z7763 u28 28),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u102 Z1744 102),Z6110,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u99 Z2651 99),Z3983⟩,⟨⟨Z908,(R Z5610 u106 106),Z908,Z908⟩,⟨(R u102 Z1966 102),Z6400,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4707 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5649 u63 63) u127 127),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u71 Z2019 71),(R Z6536 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3018⟩,⟨⟨(R u71 Z325 71),(R (R Z5207 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 Z1228 88),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2252,(R Z7248 u28 28),Z2252,Z2252⟩,Z3412⟩,⟨⟨Z546,(R (R (R Z5381 u63 63) u106 106) u127 127),Z546,Z546⟩,⟨(R u126 Z1539 126),(R (R Z5868 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2472,Z3663⟩,⟨⟨(R u7 Z725 7),(R (R Z5507 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z6196 u28 28),Z1818,Z1818⟩,(R (R Z2744 u54 54) u61 61),Z4307⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4812 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),Z5685,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2068 102),Z6600,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z367 71),(R Z5275 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R (R Z5810 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2275,(R Z7526 u28 28),Z2275,Z2275⟩,Z3469⟩,⟨⟨Z578,Z5410,Z578,Z578⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5982,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R Z809 u79 79),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 Z1853 99),Z6284,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u126 Z2813 126),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4863 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5701 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6769 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5309 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5835,Z1379,Z1379⟩,⟨(R u46 Z2304 46),(R Z7736 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3527⟩,⟨⟨Z598,Z5447,Z598,Z598⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6040,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u52 Z2564 52),Z3835⟩,⟨⟨(R Z888 u20 20),(R Z5584 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1903 102),Z6334,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2876 u127 127),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4889,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5766 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2223 99),Z6869,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3351⟩,⟨⟨Z493,Z5349,Z493,Z493⟩,⟨(R u84 Z1429 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2425 u63 63),Z7783,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩,⟨⟨(R u78 Z692 78),Z5481,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u102 Z1757 102),(R Z6130 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u99 Z2659 99),Z4020⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6416,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2952 121),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4643,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z5633,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),Z6440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z270 u38 38),(R (R Z4897 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5771 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2238,(R Z6996 u28 28),Z2238,Z2238⟩,Z3372⟩,⟨⟨Z518,Z5356,Z518,Z518⟩,⟨(R u84 Z1434 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2438,Z7808,Z2438,Z2438⟩,Z3614⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5489,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u99 Z1796 99),Z6170,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u52 Z2671 52),Z4040⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4732 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5667 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2051 u38 38),(R Z6552 u28 28),(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),Z5243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2257,(R Z7354 u28 28),Z2257,Z2257⟩,Z3422⟩,⟨⟨Z553,Z5394,Z553,Z553⟩,⟨Z1553,Z5956,Z1553,Z1553⟩,Z2490,Z3691⟩,⟨⟨(R Z780 u14 14),(R Z5525 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,Z6220,Z1833,Z1833⟩,Z2766,Z4324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5690,Z1076,Z1076⟩,⟨Z2073,Z6664,Z2073,Z2073⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5295,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5818,Z1338,Z1338⟩,⟨Z2286,(R Z7591 u28 28),Z2286,Z2286⟩,Z3488⟩,⟨⟨Z584,(R (R Z5417 u63 63) u127 127),Z584,Z584⟩,⟨(R u88 Z1641 88),Z5998,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5566 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u116 116),Z6300,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2826,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4870,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1148 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6820,Z2151,Z2151⟩,(R u126 Z3305 126)⟩,⟨⟨Z456,Z5322,Z456,Z456⟩,⟨Z1391,Z5840,Z1391,Z1391⟩,⟨(R Z2344 u110 110),(R Z7743 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3563⟩,⟨⟨Z625,(R Z5465 u106 106),Z625,Z625⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,(R Z2607 u116 116),Z3860⟩,⟨⟨Z899,Z5591,Z899,Z899⟩,⟨(R u102 Z1953 102),Z6356,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u88 Z2914 88),(R Z4560 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4652,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z5638,Z958,Z958⟩,⟨(R u7 Z1997 7),Z6460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u102 Z292 102),(R (R Z4902 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R Z5775 u106 106),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2245,(R Z7133 u28 28),Z2245,Z2245⟩,Z3378⟩,⟨⟨Z529,(R (R Z5362 u63 63) u127 127),Z529,Z529⟩,⟨(R u84 Z1438 84),Z5860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2452 u79 79) u127 127),Z3620⟩,⟨⟨(R u7 Z713 7),Z5494,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1805 99),Z6178,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u52 Z2678 52),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4783 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1032,Z1032⟩,⟨Z2055,(R Z6566 u28 28),Z2055,Z2055⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z341 7),Z5253,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5799,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z7372,Z2261,Z2261⟩,Z3428⟩,⟨⟨Z561,Z5400,Z561,Z561⟩,⟨(R (R Z1600 u79 79) u93 93),Z5968,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2500,Z3708⟩,⟨⟨(R u78 Z796 78),(R Z5530 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u52 Z1837 52),Z6240,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2771,Z4347⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4844,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5694,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z418 65),Z5301,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5822 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R Z7596 u28 28),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3500⟩,⟨⟨Z590,(R (R (R Z5430 u63 63) u93 93) u127 127),Z590,Z590⟩,⟨Z1655,Z6012,Z1655,Z1655⟩,(R u121 Z2544 121),Z3803⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),(R Z6312 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2855,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4880,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5756 u106 106),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,Z3318⟩,⟨⟨Z469,(R Z5328 u93 93),Z469,Z469⟩,⟨(R u84 Z1422 84),Z5844,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7759 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3569⟩,⟨⟨(R u78 Z680 78),(R Z5469 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1738 u38 38),Z6100,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R Z2612 u116 116),Z3868⟩,⟨⟨(R u84 Z904 84),Z5596,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1960 102),Z6370,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u57 Z2941 57),(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),Z5644,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2013 71),Z6484,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z318 71),Z5201,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5779 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2249,(R Z7217 u28 28),Z2249,Z2249⟩,Z3385⟩,⟨⟨(R Z543 u67 67),(R Z5377 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5865 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2461,Z3637⟩,⟨⟨(R u7 Z720 7),Z5500,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6186,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2719,Z4255⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5679 u63 63) u127 127),Z1053,Z1053⟩,⟨Z2061,Z6588,Z2061,Z2061⟩,Z3071⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5270 u106 106),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5804,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2268,(R Z7450 u28 28),Z2268,Z2268⟩,Z3445⟩,⟨⟨Z575,Z5406,Z575,Z575⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5976,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R Z2504 u110 110),Z3729⟩,⟨⟨(R u78 Z800 78),(R (R Z5546 u93 93) u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 Z1848 99),Z6260,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u126 Z2807 126),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4859 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1106 88),Z5698,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u121 Z2123 121),(R Z6738 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5306 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5831 u63 63) u127 127),Z1372,Z1372⟩,⟨(R Z2294 u106 106),Z7652,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3517⟩,⟨⟨Z595,(R Z5444 u106 106),Z595,Z595⟩,⟨(R u65 Z1692 65),Z6026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2551 121),Z3824⟩,⟨⟨Z864,(R Z5578 u93 93),Z864,Z864⟩,⟨(R u102 Z1899 102),Z6328,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2872 u127 127),Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5762 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2217 99),Z6858,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3326⟩,⟨⟨Z480,Z5340,Z480,Z480⟩,⟨Z1426,Z5848,Z1426,Z1426⟩,⟨Z2402,(R Z7765 u28 28),Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u78 Z686 78),Z5476,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z1750 102),Z6112,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u99 Z2655 99),(R Z3995 u93 93)⟩,⟨⟨Z910,(R Z5611 u106 106),Z910,Z910⟩,⟨(R u102 Z1969 102),Z6404,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2949 121),(R Z4584 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5652 u63 63) u127 127),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6538 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5221 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 Z1232 88),(R Z5783 u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2253,(R Z7252 u28 28),Z2253,Z2253⟩,Z3413⟩,⟨⟨Z547,Z5384,Z547,Z547⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5869,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2485,Z3665⟩,⟨⟨Z758,(R (R Z5508 u63 63) u127 127),Z758,Z758⟩,⟨Z1829,Z6200,Z1829,Z1829⟩,Z2746,Z4308⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4823 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R (R Z5686 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u102 Z2069 102),Z6614,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1326,Z5811,Z1326,Z1326⟩,⟨Z2276,(R Z7527 u28 28),Z2276,Z2276⟩,Z3470⟩,⟨⟨Z579,(R (R Z5411 u63 63) u127 127),Z579,Z579⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5984,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨Z811,(R (R (R Z5558 u63 63) u93 93) u127 127),Z811,Z811⟩,⟨Z1855,Z6292,Z1855,Z1855⟩,(R u126 (R u102 Z2815 102) 126),(R Z4396 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4865 u106 106),Z163,Z163⟩,⟨(R u7 Z1141 7),Z5702,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2137 46),Z6771,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u126 Z3301 126)⟩,⟨⟨Z436,Z5310,Z436,Z436⟩,⟨Z1384,(R (R Z5836 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2310,(R Z7737 u28 28),Z2310,Z2310⟩,Z3528⟩,⟨⟨Z599,Z5449,Z599,Z599⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6044,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u52 Z2576 52),Z3841⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1905 102),Z6336,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2877 u127 127),Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4891,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u84 Z1209 84) 88),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u99 Z2224 99),Z6874,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3352⟩,⟨⟨Z503,Z5350,Z503,Z503⟩,⟨Z1430,(R (R Z5852 u63 63) u127 127),Z1430,Z1430⟩,⟨(R Z2427 u63 63),Z7787,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3593⟩,⟨⟨(R u78 Z695 78),Z5483,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1762 u106 106),(R Z6132 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2661 u116 116),Z4027⟩,⟨⟨(R Z940 u20 20),(R (R Z5624 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6428,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2953 121),Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4648 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z948 84),Z5635,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),Z6446,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4898,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u88 Z1217 88),(R Z5772 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2242,(R Z7043 u28 28),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z519,Z5358,Z519,Z519⟩,⟨(R u84 Z1435 84),Z5857,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2449 u79 79),Z7809,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3615⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5491,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u99 Z1797 99),Z6172,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u52 Z2672 52),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4770 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1023,(R Z5668 u106 106),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R Z6554 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z336 7),Z5245,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,(R Z7357 u28 28),Z2258,Z2258⟩,Z3424⟩,⟨⟨Z555,(R (R Z5396 u63 63) u127 127),Z555,Z555⟩,⟨Z1554,Z5958,Z1554,Z1554⟩,Z2497,Z3692⟩,⟨⟨(R Z782 u14 14),(R Z5526 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u52 Z1834 52),Z6224,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2767,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5691,Z1082,Z1082⟩,⟨Z2074,Z6672,Z2074,Z2074⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5297 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5819,Z1339,Z1339⟩,⟨Z2287,(R Z7592 u28 28),Z2287,Z2287⟩,Z3491⟩,⟨⟨Z585,(R Z5423 u93 93),Z585,Z585⟩,⟨(R u88 Z1646 88),Z6006,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u121 Z2538 121),Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5567 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,(R Z2850 u63 63),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4871,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1149 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2154 46),(R Z6839 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z460,Z5323,Z460,Z460⟩,⟨Z1392,Z5841,Z1392,Z1392⟩,⟨(R Z2345 u110 110),(R Z7745 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3564⟩,⟨⟨(R u78 Z632 78),(R Z5466 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1726,Z6080,Z1726,Z1726⟩,(R Z2608 u116 116),Z3861⟩,⟨⟨(R u84 Z901 84),Z5592,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1954 102),(R Z6362 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u88 Z2920 88),(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4664,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,Z5639,Z961,Z961⟩,⟨(R u71 Z2007 71),Z6472,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4903 u63 63) u127 127),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u88 Z1222 88),(R Z5776 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2246,Z7137,Z2246,Z2246⟩,Z3380⟩,⟨⟨Z535,(R Z5374 u106 106),Z535,Z535⟩,⟨(R u84 Z1440 84),(R (R Z5861 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2453 u79 79) u127 127),Z3632⟩,⟨⟨(R u7 Z714 7),Z5495,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1808 99),Z6180,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u52 Z2680 52),(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4789 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5673,Z1038,Z1038⟩,⟨(R u102 Z2057 102),(R Z6568 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z343 7),Z5255,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,Z5800,Z1288,Z1288⟩,⟨Z2262,(R Z7413 u28 28),Z2262,Z2262⟩,Z3430⟩,⟨⟨Z564,(R (R Z5402 u63 63) u127 127),Z564,Z564⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5970,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R Z2501 u110 110),Z3713⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u52 Z1838 52),Z6248,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u126 Z2800 126),Z4363⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4846,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5695,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6692,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5302 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R Z5827 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2291 u106 106),(R Z7643 u28 28),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3501⟩,⟨⟨Z591,Z5431,Z591,Z591⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,(R u121 Z2547 121),Z3805⟩,⟨⟨(R u65 Z854 65),(R Z5572 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),Z6314,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2858,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4882 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5758 u106 106),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2210 u35 35),(R Z6845 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3319⟩,⟨⟨(R u78 Z472 78),(R Z5335 u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,Z5845,Z1423,Z1423⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7760 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3570⟩,⟨⟨(R u78 Z681 78),(R Z5470 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u102 Z1739 102),Z6102,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2613,Z3875⟩,⟨⟨(R u84 Z905 84),(R (R Z5597 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1962 102),Z6380,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z2946 57),(R Z4575 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4687,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R (R Z5646 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6492,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z321 71),Z5203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5780 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2250,Z7229,Z2250,Z2250⟩,Z3386⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5379 u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5866,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2463,Z3641⟩,⟨⟨(R u7 Z722 7),(R (R Z5502 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6188,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2735,Z4263⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,Z5681,Z1056,Z1056⟩,⟨Z2062,Z6592,Z2062,Z2062⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z5271 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1316,(R (R Z5806 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2273,(R Z7491 u28 28),Z2273,Z2273⟩,Z3446⟩,⟨⟨Z576,(R (R Z5407 u63 63) u127 127),Z576,Z576⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,(R Z2506 u110 110),Z3732⟩,⟨⟨Z802,(R (R Z5548 u93 93) u106 106),Z802,Z802⟩,⟨(R u99 Z1849 99),Z6272,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u126 Z2809 126),(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4861 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1114 88),Z5699,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2125 121),Z6739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z428 65),Z5307,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5833,Z1373,Z1373⟩,⟨Z2295,Z7655,Z2295,Z2295⟩,Z3519⟩,⟨⟨Z596,Z5445,Z596,Z596⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2556,Z3830⟩,⟨⟨Z882,(R (R (R Z5580 u63 63) u93 93) u127 127),Z882,Z882⟩,⟨(R u102 Z1900 102),Z6330,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2873 u127 127),(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4887,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5763 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2220 99),Z6859,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3339⟩,⟨⟨(R u78 Z483 78),Z5347,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1427,(R (R Z5849 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2405,(R Z7767 u28 28),Z2405,Z2405⟩,Z3579⟩,⟨⟨(R u78 Z689 78),Z5478,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1751 102),Z6116,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u99 Z2656 99),(R Z4011 u106 106)⟩,⟨⟨Z915,(R Z5614 u106 106),Z915,Z915⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6410 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2950 121),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5663 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6546 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5225 u93 93) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5784 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z7253 u28 28),Z2254,Z2254⟩,Z3415⟩,⟨⟨Z548,Z5387,Z548,Z548⟩,⟨(R u126 Z1544 126),(R (R Z5870 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2487,Z3670⟩,⟨⟨Z765,(R Z5509 u93 93),Z765,Z765⟩,⟨(R u52 Z1830 52),Z6212,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2755,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u93 93),Z5687,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z2070 102),Z6618,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3120⟩,⟨⟨(R u71 Z369 71),Z5285,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1328,(R (R Z5815 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2277,(R Z7568 u28 28),Z2277,Z2277⟩,Z3471⟩,⟨⟨Z581,(R (R Z5414 u63 63) u127 127),Z581,Z581⟩,⟨(R u88 Z1634 88),(R Z5990 u28 28),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u57 Z2518 57),Z3757⟩,⟨⟨(R u1 Z814 1),(R Z5562 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z6294,Z1857,Z1857⟩,(R u126 Z2816 126),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4866 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),Z5703,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2141 46),Z6774,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3302 126)⟩,⟨⟨Z440,(R (R Z5311 u63 63) u127 127),Z440,Z440⟩,⟨Z1388,(R (R Z5837 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2332,(R Z7738 u28 28),Z2332,Z2332⟩,Z3530⟩,⟨⟨(R Z620 u14 14),Z5451,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6056,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨(R u84 Z892 84),(R Z5588 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,Z6340,Z1911,Z1911⟩,Z2878,Z4485⟩⟩,⟨⟨⟨Z247,Z4892,Z247,Z247⟩,⟨(R u88 Z1210 88),(R Z5768 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u99 Z2226 99),Z6875,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3353⟩,⟨⟨Z514,(R (R Z5351 u63 63) u127 127),Z514,Z514⟩,⟨(R u84 Z1431 84),Z5853,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2428,Z7791,Z2428,Z2428⟩,Z3594⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5484,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u99 Z1792 99),Z6148,(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R u52 Z2667 52),Z4028⟩,⟨⟨(R Z942 u20 20),Z5627,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6430,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2954 121),Z4632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25990 ok25990)
