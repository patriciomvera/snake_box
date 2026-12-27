import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 57349) (lf 57349)) (node (lf 1342104577880981538) (lf 1135024766928781398) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16443482325) (lf 9298185957018279116896) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 8707854071681992327180) (lf 2040055) (lf 2040055))) (node (node (lf 7379454313395251101828) (lf 864776899690758172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93091568025198314593337380) (lf 1134993977180651550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 98416625942554) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445881521099734106334) (lf 8191246171619522560036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261038683667218440) (lf 1135014319756378152) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738221977645) (lf 8486276978811053899804) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778560549) (lf 1071965570347876403) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 999907975236288582) (lf 3211535) (lf 3211535))) (node (node (lf 1297089473536049180) (lf 1116994971498381370) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8486466157489704943750) (lf 1080987067146305576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324271) (lf 8707754990291166740488) (lf 69826438324271) (lf 69826438324271)) (lf 3244363))) (node (node (node (lf 1138823) (lf 13422952587) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 1035953267949748324) (lf 11611185293) (lf 11611185293)) (node (lf 16711868629) (lf 806229004821676040) (lf 16711868629) (lf 16711868629)) (node (lf 8523833451) (lf 84666959233050) (lf 8523833451) (lf 8523833451))) (node (node (lf 7527046286980775231620) (lf 774706006654812190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466519) (lf 864793392700719162) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 98417297195044) (lf 53332690001951) (lf 53332690001951)) (node (lf 14167680482238421467232) (lf 9445795905419894161444) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 120407194837147) (lf 1116999921515298860) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 1117002669220626460) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 999920075568562268) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211553) (lf 1062971565098647632) (lf 3211553) (lf 3211553))) (node (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925327) (lf 9298023798844391161900) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 9445795890026731372552) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 711652313336627224) (lf 4630618117) (lf 4630618117)) (node (lf 12953444521) (lf 136355549110392) (lf 12953444521) (lf 12953444521)) (node (lf 16711950489) (lf 1071931485487259656) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492573) (lf 8117459189826991996954) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 1117015862554853472) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 120952453562419) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224686273) (lf 130849266335804) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6241624093) (lf 1135014320159031342) (lf 6241624093) (lf 6241624093)) (node (lf 17114325151) (lf 1080956280149180446) (lf 17114325151) (lf 17114325151)) (node (lf 909419) (lf 693629113432489992) (lf 909419) (lf 909419)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 125357748936804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663631) (lf 1080989266572247086) (lf 663631) (lf 663631)) (node (lf 2056419) (lf 8117306059743079727116) (lf 2056419) (lf 2056419)) (lf 3178861))) (node (node (node (lf 13355786375) (lf 131951597019160) (lf 13355786375) (lf 13355786375)) (node (lf 864786797510852752) (lf 837755302262030364) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14967087323) (lf 76973800554508) (lf 14967087323) (lf 14967087323)) (node (lf 1153060609606975708) (lf 891802890870947876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2080579607) (lf 109964250382376) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 6346436651858344083484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 122057803939908) (lf 17248821469) (lf 17248821469)) (node (lf 3318163) (lf 1153030364848504900) (lf 3318163) (lf 3318163))) (node (node (lf 104464276209814) (lf 1116999922052169780) (lf 104464276209814) (lf 104464276209814)) (node (lf 1459221260487139394) (lf 900814494748737576) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057873125) (lf 891787497708158984) (lf 132507057873125) (lf 132507057873125)) (lf 3408193)) (node (node (lf 2751782921) (lf 1035944475614822484) (lf 2751782921) (lf 2751782921)) (node (lf 6107603027) (lf 1144046259633373248) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 999876089398984716) (lf 7852433461) (lf 7852433461)) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 86871083409438) (lf 155655) (lf 155655)) (node (lf 1342130966965370914) (lf 1026943873429831776) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12618104422856248672278) (lf 1135039062526099552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 8781650055176219508748) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 963877533110681628) (lf 1155211) (lf 1155211)) (node (lf 16443154597) (lf 131952670801960) (lf 16443154597) (lf 16443154597)) (node (lf 139103322218709) (lf 135800021450778) (lf 139103322218709) (lf 139103322218709)) (node (lf 9408965512754617893054) (lf 990882084149657636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253513) (lf 878304193461829676) (lf 1253513) (lf 1253513)) (node (lf 68723839311917) (lf 9297942725255005323292) (lf 68723839311917) (lf 68723839311917)) (node (lf 134156258156770) (lf 135804450734160) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326223) (lf 8191345269503022563398) (lf 3326223) (lf 3326223))) (node (node (lf 303139) (lf 1144016569262653498) (lf 303139) (lf 303139)) (node (lf 876623) (lf 9371981909726180720680) (lf 876623) (lf 876623)) (node (lf 13503584176538449985582) (lf 999873890375827464) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178833))) (node (node (node (lf 1204363) (lf 125353990381668) (lf 1204363) (lf 1204363)) (node (lf 129753983254668) (lf 1117018061242564708) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101255833) (lf 135798813392904) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 999883785980313626) (lf 16980599019) (lf 16980599019))) (node (node (lf 148439304617990) (lf 864777999202385950) (lf 148439304617990) (lf 148439304617990)) (node (lf 1368215) (lf 1116994971833925690) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 1112510065246175268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002337) (lf 122052099473468) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8043492070650799079562) (lf 864786795295408174) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341883) (lf 9371909845535072895004) (lf 8523341883) (lf 8523341883)) (node (lf 1108012517094375590) (lf 5682227753418909384712) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195173) (lf 1153051255569743952) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 1116999922857476160) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925339) (lf 9371909854331165917228) (lf 1925339) (lf 1925339)) (node (lf 17248952559) (lf 693631312992616460) (lf 17248952559) (lf 17248952559)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 16174817455) (lf 139654083993726) (lf 16174817455) (lf 16174817455)) (node (lf 1117015867253129368) (lf 1112473779751305228) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658419804) (lf 990876586591518746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147990681) (lf 1135014319085289502) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 1117018061578109028) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 130849266171955) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956119745) (lf 1071977664975962172) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 121506572230797) (lf 109963243511860) (lf 121506572230797) (lf 121506572230797)) (node (lf 8657575997) (lf 8412490003615593103390) (lf 8657575997) (lf 8657575997)) (node (lf 15906726115) (lf 8117261021547782684680) (lf 15906726115) (lf 15906726115)) (lf 3359031)) (node (node (lf 6912598055) (lf 16107765955) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 1080969475765305396) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 9445471633052583362572) (lf 1859763) (lf 1859763)) (lf 3309933))) (node (node (node (lf 1122313) (lf 1134990678310223896) (lf 1122313) (lf 1122313)) (node (lf 1080969475363504272) (lf 1026906486611935260) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14967070931) (lf 990868891822161932) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 1062939679261163556) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 963877533915988008) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287898) (lf 8486258964412544385052) (lf 137451504287898) (lf 137451504287898)) (node (lf 7181492323) (lf 135805658841156) (lf 7181492323) (lf 7181492323)) (node (lf 3383707) (lf 130849266335812) (lf 3383707) (lf 3383707))) (node (node (lf 999903581552459926) (lf 1144021519816441908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 900815594260381736) (lf 1630279) (lf 1630279)) (node (lf 132507057823949) (lf 1062924286098374664) (lf 132507057823949) (lf 132507057823949)) (lf 3178821)) (node (node (lf 10920724715757726105608) (lf 1135023667417153620) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8043744303020015894674) (lf 1035953272043389028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 891789697402585100) (lf 16712114357) (lf 16712114357)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 94567664803884) (lf 548883) (lf 548883)) (node (lf 7315234853) (lf 131956428505155) (lf 7315234853) (lf 7315234853)) (node (lf 14430134471) (lf 9298194966416557129828) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 9445804899425009385484) (lf 16712114361) (lf 16712114361))) (node (node (lf 147337511018500) (lf 131951865454620) (lf 147337511018500) (lf 147337511018500)) (node (lf 93696104730989123072213014) (lf 1026915282704957484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 1062934182441615386) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841345) (lf 1153011673150914596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 32437673631771) (lf 109964250415148) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 900822190524940316) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260004) (lf 129750358917200) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490073) (lf 8781650087062056714310) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 954870336271843392) (lf 1351717) (lf 1351717)) (node (lf 1486246157188972610) (lf 7084360466799689891884) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773485287) (lf 8191345235418162102280) (lf 140203773485287) (lf 140203773485287)) (lf 3293521))) (node (node (node (lf 1597587) (lf 16107724944) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1144039659006836836) (lf 7449600047) (lf 7449600047)) (node (lf 15101239497) (lf 98415418146824) (lf 15101239497) (lf 15101239497)) (node (lf 17114816699) (lf 891797393312874522) (lf 17114816699) (lf 17114816699))) (node (node (lf 9731932296) (lf 963857191004717086) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 126457260146790) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 12013043772) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358969537) (lf 108857020432444) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1946378253) (lf 1008913530592428078) (lf 1946378253) (lf 1946378253)) (node (lf 12953575611) (lf 1080989265364287516) (lf 12953575611) (lf 12953575611)) (node (lf 6913040425) (lf 7305541231908302716936) (lf 6913040425) (lf 6913040425)) (node (lf 3457321) (lf 9445732885811436437596) (lf 3457321) (lf 3457321))) (node (node (lf 125905424130181) (lf 1144021520621748288) (lf 125905424130181) (lf 125905424130181)) (node (lf 15906611405) (lf 9150611975841031946284) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 8191048000041778364428) (lf 2023669) (lf 2023669)) (lf 3277149))) (node (node (node (lf 1105927) (lf 963853892469833752) (lf 1105927) (lf 1105927)) (node (lf 16174653609) (lf 1144050654123114616) (lf 16174653609) (lf 16174653609)) (node (lf 6241869907) (lf 98415686418444) (lf 6241869907) (lf 6241869907)) (node (lf 141304224768221) (lf 1153006175592775706) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14295670941) (lf 878296496611885096) (lf 14295670941) (lf 14295670941)) (node (lf 12953526425) (lf 1117019161089736806) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 108863664209988) (lf 8657838175) (lf 8657838175)) (node (lf 9482770506747171569856) (lf 1153043558988234812) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 253979) (lf 1008905281906409524) (lf 253979) (lf 253979)) (node (lf 17248559289) (lf 1026930676807270430) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 9445426594857286320136) (lf 1941613) (lf 1941613)) (lf 3522871)) (node (node (lf 15503532199) (lf 138551888470140) (lf 15503532199) (lf 15503532199)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 990868890009960460) (lf 8121131109) (lf 8121131109)) (lf 3342703))) (node (node (node (lf 110510650499207) (lf 878288799225069596) (lf 110510650499207) (lf 110510650499207)) (node (lf 483379) (lf 1134992877669023772) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 1112511163147206668) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 90165322743844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 6420241642551826022428) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 108863664291910) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 1071977664975962180) (lf 3326217) (lf 3326217))) (node (node (lf 4362330137) (lf 1008908580441292858) (lf 4362330137) (lf 4362330137)) (node (lf 98531217821735768159698950) (lf 954873083440300072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 74772159954952) (lf 139104127590573) (lf 139104127590573)) (lf 3293509)) (node (node (lf 11342749833) (lf 1026938375871692886) (lf 11342749833) (lf 11342749833)) (node (lf 12544308438262509879364) (lf 1117019164847833190) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547861) (lf 8781541968785162420236) (lf 16443547861) (lf 16443547861)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 102264246198330) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1135030260728823904) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631495) (lf 1117024664419237990) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 738675006653104154) (lf 8523849851) (lf 8523849851))) (node (node (lf 112711552868493) (lf 1135014318951071772) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515671) (lf 864790094165835828) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 98417297031204) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590881) (lf 9445723847825856102436) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10404369013426501156891) (lf 1035935128222482476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95509714816837451367415836) (lf 9371783744745506291740) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913024071) (lf 130849870561360) (lf 6913024071) (lf 6913024071)) (node (lf 3277083) (lf 999920069864292432) (lf 3277083) (lf 3277083))) (node (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925325) (lf 900822191598682156) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 8707863076682223829000) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3490133))) (node (node (node (lf 872488965) (lf 138551552508028) (lf 872488965) (lf 872488965)) (node (lf 11745468585) (lf 1135033559263707238) (lf 11745468585) (lf 11745468585)) (node (lf 14295834777) (lf 990866692798906376) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 1062934181703090202) (lf 2072701) (lf 2072701))) (node (node (lf 10109185075051814371347) (lf 1026907585788018718) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8120639541) (lf 139651399680126) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 5369200691) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224751857) (lf 1153030364848504892) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 51129237069837) (lf 131953073414190) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 9150620974244193681436) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939)) (node (lf 3260715) (lf 9445804944504986124382) (lf 3260715) (lf 3260715))) (node (node (lf 6641602578041397330052) (lf 117661167542358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 1026930677881012270) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 738667308729532428) (lf 2007219) (lf 2007219)) (lf 3277151))) (node (node (node (lf 319495) (lf 1026904287253135384) (lf 319495) (lf 319495)) (node (lf 12953395345) (lf 711654512695427100) (lf 12953395345) (lf 12953395345)) (node (lf 6376087579) (lf 891811141905858572) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 8707863086577828479002) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954862087250788484) (lf 837761898996252712) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1531963) (lf 6862900449926877265948) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 7986610244) (lf 8657838161) (lf 8657838161)) (node (lf 3162371) (lf 990900775847247940) (lf 3162371) (lf 3162371))) (node (node (lf 778271) (lf 1035926879670681652) (lf 778271) (lf 778271)) (node (lf 581699) (lf 1080989265498505246) (lf 581699) (lf 581699)) (node (lf 1639370194860933164) (lf 738665111048454152) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3309885)) (node (node (lf 15503581351) (lf 1008922877850550356) (lf 15503581351) (lf 15503581351)) (node (lf 22549241934) (lf 131954818678848) (lf 22549241934) (lf 22549241934)) (node (lf 8389566549) (lf 1152998479011217420) (lf 8389566549) (lf 8389566549)) (lf 3506547))) (node (node (node (lf 110512261177481) (lf 878297595318222876) (lf 110512261177481) (lf 110512261177481)) (node (lf 1532083) (lf 1008893187614048286) (lf 1532083) (lf 1532083)) (node (lf 51133398294557) (lf 1153057303689166860) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304358887647) (lf 1071946878650187812) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 131954482937896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 900814493943431196) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520101) (lf 1112511167039520838) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260685) (lf 1153043558988234820) (lf 3260685) (lf 3260685))) (node (node (lf 6509797401) (lf 1035930178205564986) (lf 6509797401) (lf 6509797401)) (node (lf 8486466157489772093634) (lf 131954818482216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368015970476) (lf 1071931485487398920) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227975)) (node (node (lf 3959808045) (lf 131955758227542) (lf 3959808045) (lf 3959808045)) (node (lf 1745107) (lf 1135043458961997944) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 1062926485121794060) (lf 991351) (lf 991351)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 107212585435160) (lf 155653) (lf 155653)) (node (lf 1342130966160048162) (lf 1144031962425442390) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1761367) (lf 1080990369439334496) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 8781641047976964751372) (lf 2089207) (lf 2089207))) (node (node (lf 7379454317793297612932) (lf 878307490923020316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716799950966136882) (lf 109962438246440) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441861148) (lf 98416626008090) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106302) (lf 8707755005684329529380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893321) (lf 1144006673658003496) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 9150359765465805717532) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162274341) (lf 1153030368271532102) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244303) (lf 1062958370958999622) (lf 3244303) (lf 3244303))) (node (node (lf 1297089473536049176) (lf 1116999922454822970) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 13490512009) (lf 1080989266169593896) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 8781541966586139164680) (lf 69826438291503) (lf 69826438291503)) (lf 3260747))) (node (node (node (lf 1204359) (lf 13423370384) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 1035953271707844708) (lf 15906218149) (lf 15906218149)) (node (lf 14430150809) (lf 74770817638408) (lf 14430150809) (lf 14430150809)) (node (lf 8523833403) (lf 891797393312808986) (lf 8523833403) (lf 8523833403))) (node (node (lf 3154370567) (lf 878296495940796446) (lf 3154370567) (lf 3154370567)) (node (lf 1564839) (lf 109963646206010) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 135800692539428) (lf 69825498701855) (lf 69825498701855)) (node (lf 14167680482238421270592) (lf 108856349327420) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 102815008776339) (lf 1135001673426501676) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523358271) (lf 1135017067730141212) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 1071977664975962163) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 1071978764487606352) (lf 3277089) (lf 3277089))) (node (node (lf 125905424130211) (lf 131954281373760) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695883) (lf 131954818514988) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 9445804897225986129928) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 756688309610414104) (lf 4630814725) (lf 4630814725)) (node (lf 11745435793) (lf 136355549569144) (lf 11745435793) (lf 11745435793)) (node (lf 16711753881) (lf 1071931486091722760) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 8707755000186771390490) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161240211) (lf 1116979578335592478) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1135030261064368224) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 120958292295740) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224555201) (lf 140746078945340) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 51131384569869) (lf 878304193998700596) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 6862963501421172195358) (lf 1581121) (lf 1581121)) (node (lf 876643) (lf 693629113969360904) (lf 876643) (lf 876643)) (lf 3473717)) (node (node (lf 8412526040113757855876) (lf 126457260105830) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989319) (lf 7084387492795500675124) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8191093036038052151308) (lf 2056403) (lf 2056403)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 131954482806808) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475363537064) (lf 864776900026302492) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14832853203) (lf 135799081926668) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609606910172) (lf 90165322678308) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838675991) (lf 954855489308098600) (lf 5838675991) (lf 5838675991)) (node (lf 104466155454618) (lf 6862945485923151052828) (lf 104466155454618) (lf 104466155454618)) (node (lf 140752589668572) (lf 135804584968260) (lf 140752589668572) (lf 140752589668572)) (node (lf 3416479) (lf 120952453726276) (lf 3416479) (lf 3416479))) (node (node (lf 122056462254230) (lf 1135006071473012788) (lf 122056462254230) (lf 122056462254230)) (node (lf 1459212463387459588) (lf 8412490009113151242280) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091627) (lf 74772159889416) (lf 139104396091627) (lf 139104396091627)) (lf 3440961)) (node (node (lf 31338833158153) (lf 131955624009812) (lf 31338833158153) (lf 31338833158153)) (node (lf 6107619411) (lf 1117009269243183188) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 1062926485121695756) (lf 16980582645) (lf 16980582645)) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 107212988088350) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 1035951068926492768) (lf 1417261) (lf 1417261)) (node (lf 12618104419007622332438) (lf 1144046261780856928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8658034745) (lf 9445732841830971326476) (lf 8658034745) (lf 8658034745))) (node (node (lf 1269899) (lf 1008913529384468508) (lf 1269899) (lf 1269899)) (node (lf 1098979476296319140) (lf 1116985076229275688) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 990890334647713818) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 999889283538616356) (lf 2105473) (lf 2105473))) (node (node (lf 1515673) (lf 864785695783780396) (lf 1515673) (lf 1515673)) (node (lf 68723839311901) (lf 6862999529118679597084) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820260004) (lf 122057803939920) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391763) (lf 8707854103567829532742) (lf 3391763) (lf 3391763))) (node (node (lf 11208532131) (lf 1144021520219095098) (lf 11208532131) (lf 11208532131)) (node (lf 745539) (lf 1117024660258488360) (lf 745539) (lf 745539)) (node (lf 140203907735783) (lf 1062924286098538504) (lf 140203907735783) (lf 140203907735783)) (lf 3211601))) (node (node (node (lf 1335435) (lf 125357412974692) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1117018065000661092) (lf 1433647) (lf 1433647)) (node (lf 16711868617) (lf 891787497708085256) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 1062934181703024666) (lf 16980599003) (lf 16980599003))) (node (node (lf 148439304618014) (lf 878307491057238046) (lf 148439304618014) (lf 148439304618014)) (node (lf 2023591) (lf 1135009370343440442) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 1112511164757819428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002305) (lf 129749620391996) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 1080987066340999196) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720617126) (lf 6051162634893771505672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227941) (lf 1153052355081388112) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 1135012668542779456) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 1080987067414741036) (lf 1794187) (lf 1794187)) (node (lf 17248952557) (lf 7305604284502109274124) (lf 17248952557) (lf 17248952557)) (lf 3178845))) (node (node (node (lf 1155205) (lf 109961364463640) (lf 1155205) (lf 1155205)) (node (lf 16174669969) (lf 139654084452478) (lf 16174669969) (lf 16174669969)) (node (lf 1117015867118911640) (lf 738667308125552652) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658419772) (lf 999883785980477466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295474329) (lf 1144001176099864606) (lf 14295474329) (lf 14295474329)) (node (lf 12416622745) (lf 1135032460087623780) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 140746078781491) (lf 6510338141) (lf 6510338141)) (node (lf 141303419248833) (lf 1153042459476590652) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14832345229) (lf 109964250480692) (lf 14832345229) (lf 14832345229)) (node (lf 8657575993) (lf 9371720695450234617886) (lf 8657575993) (lf 8657575993)) (node (lf 16846266603) (lf 8191047997842755108872) (lf 16846266603) (lf 16846266603)) (lf 3408183)) (node (node (lf 11342766243) (lf 136352864755832) (lf 11342766243) (lf 11342766243)) (node (lf 778319) (lf 9298023803242437673012) (lf 778319) (lf 778319)) (node (lf 9224480056518695862450) (lf 76970377838604) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 1135014318682636312) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475229286544) (lf 1035913685866692636) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 16846151899) (lf 1112510063635562508) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 1071946878650122276) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893319) (lf 1008898684836642856) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1080956280014962716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 140749501890628) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 140746078945348) (lf 3178761) (lf 3178761))) (node (node (lf 2080612377) (lf 864793392365174842) (lf 2080612377) (lf 2080612377)) (node (lf 12027736550504854511682) (lf 8412499016312405999656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057823917) (lf 1071931485487333384) (lf 132507057823917) (lf 132507057823917)) (lf 3195205)) (node (node (lf 11342766245) (lf 1008923973604081750) (lf 11342766245) (lf 11342766245)) (node (lf 1744981) (lf 131956697792612) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 8117459182130410602508) (lf 16980549861) (lf 16980549861)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 107213927612460) (lf 548899) (lf 548899)) (node (lf 4094009357) (lf 131956429316192) (lf 4094009357) (lf 4094009357)) (node (lf 14967038151) (lf 9371981942711529554020) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 738675005310926874) (lf 17249018041) (lf 17249018041))) (node (node (lf 147337511141389) (lf 131954482839580) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515699) (lf 1116987275252531244) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 1071941381091909658) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808609) (lf 8191345250811324891172) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 50031738724379) (lf 1008900883859898412) (lf 50031738724379) (lf 50031738724379)) (node (lf 95507501207548606221221916) (lf 8264979100320919928860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134156258156708) (lf 135805524607056) (lf 134156258156708) (lf 134156258156708)) (node (lf 3162395) (lf 9445732873716808532038) (lf 3162395) (lf 3162395))) (node (node (lf 29140078370853) (lf 963875882702389312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695949) (lf 900818893063749676) (lf 1695949) (lf 1695949)) (node (lf 140203773485231) (lf 8707854069482969071624) (lf 140203773485231) (lf 140203773485231)) (lf 3342673))) (node (node (node (lf 1597603) (lf 136349106659448) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 1144039662764933220) (lf 16040452263) (lf 16040452263)) (node (lf 16711950549) (lf 135798813491208) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 84667764604954) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 963877533244899358) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 16107765904) (lf 4362543157) (lf 4362543157)) (node (lf 123710025097375) (lf 16576446524) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358904033) (lf 990900775847247932) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4093878299) (lf 1026916381881040942) (lf 4093878299) (lf 4093878299)) (node (lf 12953575599) (lf 9150611967044938924060) (lf 12953575599) (lf 12953575599)) (node (lf 8121016361) (lf 630578719991365640) (lf 8121016361) (lf 8121016361)) (node (lf 3162411) (lf 8781713149551467921500) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499013) (lf 116561655455828) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738445) (lf 9298185928430976794668) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 8707556834106585333772) (lf 2056437) (lf 2056437)) (lf 3342685))) (node (node (node (lf 73735) (lf 963877532842246168) (lf 73735) (lf 73735)) (node (lf 12953428113) (lf 1144050657881211000) (lf 12953428113) (lf 12953428113)) (node (lf 8255152219) (lf 76973800390668) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180253) (lf 8191345245313766752282) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 810733705035399300) (lf 783718703467708456) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711688377) (lf 136355549151352) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 108859637678148) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506746634698944) (lf 1153051255569743932) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6375596059) (lf 1008913530995081268) (lf 6375596059) (lf 6375596059)) (node (lf 140750441922744) (lf 131954818400286) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792478821) (lf 738665109706276872) (lf 68726792478821) (lf 68726792478821)) (lf 3391803)) (node (node (lf 11745419427) (lf 139651399639166) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 8486529196882861523002) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 999876089398919180) (lf 8121131093) (lf 8121131093)) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 756690508633669660) (lf 92919001325703) (lf 92919001325703)) (node (lf 417827) (lf 810734804009386014) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 1112518859728715788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 990882084149559332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546503) (lf 1035920282600914984) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 6641602571436743295004) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 135802974240838) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178765) (lf 1153042459476590660) (lf 3178765) (lf 3178765))) (node (node (lf 6509813785) (lf 1008913531397734458) (lf 6509813785) (lf 6509813785)) (node (lf 127007486189767) (lf 1008916278968844328) (lf 127007486189767) (lf 127007486189767)) (node (lf 9298240007368016167116) (lf 990866690986770440) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342661)) (node (node (lf 101716168319113) (lf 1035945571368353878) (lf 101716168319113) (lf 101716168319113)) (node (lf 1531287651155091538) (lf 136355549610104) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443547829) (lf 9445624755439914237964) (lf 16443547829) (lf 16443547829)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 107214867136570) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 1135030264486920288) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976533143) (lf 806221308240166920) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389615723) (lf 8191093043734633545754) (lf 8389615723) (lf 8389615723))) (node (node (lf 6346382602072256233604) (lf 1144000076588236828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2023609) (lf 109963243552820) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 891802890870874148) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889590849) (lf 8707863092075386617892) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10404369013426366930962) (lf 131952939196460) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899516968988) (lf 9298023790048298139676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7449927751) (lf 135805658841168) (lf 7449927751) (lf 7449927751)) (node (lf 3293467) (lf 1062970465587003472) (lf 3293467) (lf 3293467))) (node (node (lf 88255274378863047984037892) (lf 1026926277485690944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679499) (lf 9150422824656682041388) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 8781650052977196253192) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 139647641542782) (lf 2483101701) (lf 2483101701)) (node (lf 12953444525) (lf 1135033563021803622) (lf 12953444525) (lf 12953444525)) (node (lf 16711852185) (lf 1112510063367127048) (lf 16711852185) (lf 16711852185)) (node (lf 70926889607277) (lf 1071941381092048922) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1237139) (lf 1026927928028200990) (lf 1237139) (lf 1237139)) (node (lf 4362543145) (lf 1135024763506229334) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 12013142076) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224751841) (lf 120952453726268) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 51131384569883) (lf 131954482987054) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325179) (lf 1117024659453181980) (lf 17114325179) (lf 17114325179)) (node (lf 7315742819) (lf 8781280757807751200776) (lf 7315742819) (lf 7315742819)) (lf 3309867)) (node (node (lf 8412526040113757855906) (lf 123158725222496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465223) (lf 1035937877135769646) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 738667309266403340) (lf 2056439) (lf 2056439)) (lf 3318163))) (node (node (node (lf 581639) (lf 1026927927625547800) (lf 581639) (lf 581639)) (node (lf 16174817449) (lf 756690508969213980) (lf 16174817449) (lf 16174817449)) (node (lf 6107586587) (lf 1112497969007476748) (lf 6107586587) (lf 6107586587)) (node (lf 139104664527069) (lf 8781650062872800903194) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 954862087519223940) (lf 864783496760524840) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4094124059) (lf 7895918118056491204636) (lf 4094124059) (lf 4094124059)) (node (lf 15101321437) (lf 16576544836) (lf 15101321437) (lf 15101321437)) (node (lf 3195139) (lf 999907975236206660) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1035935128759353396) (lf 6375596059) (lf 6375596059)) (node (lf 1630403) (lf 1117024659587399710) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517228) (lf 8117306057544056471560) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3326269)) (node (node (lf 15503515783) (lf 1026937272601968724) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566517) (lf 891789696731480076) (lf 8389566517) (lf 8389566517)) (lf 3539315))) (node (node (node (lf 110512261243017) (lf 878300893853155356) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466531) (lf 1026907586123563038) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 738675004706947098) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358887615) (lf 1153011673150816292) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 1116985075893731368) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 7822194192156302082076) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1062958370958917683) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 1071986461069115460) (lf 3293453) (lf 3293453))) (node (node (lf 6510092317) (lf 1035935129162006586) (lf 6510092317) (lf 6510092317)) (node (lf 7896134315035445444742) (lf 1117002670025932840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298226494919463764140) (lf 1152996279988027400) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293511)) (node (node (lf 7181033517) (lf 1117010364661170262) (lf 7181033517) (lf 7181033517)) (node (lf 16443482325) (lf 1144050658216755320) (lf 16443482325) (lf 16443482325)) (node (lf 1040503) (lf 1071933684510752780) (lf 1040503) (lf 1040503)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 85771571781660) (lf 286725) (lf 286725)) (node (lf 1342130966965370924) (lf 1144031966183538774) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 52232641470535) (lf 9298194964217533874272) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023655) (lf 9445723834631716569100) (lf 2023655) (lf 2023655))) (node (node (lf 7379454317793767399558) (lf 109961632899100) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11363716797751741530148) (lf 1026913083681701928) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839492372788973043740) (lf 891811142845382682) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 8781541981979301953572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253527) (lf 1144021519011135528) (lf 1253527) (lf 1253527)) (node (lf 68723839311925) (lf 9297933718055750565916) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 1153057307581481030) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260687) (lf 1071965570347958342) (lf 3260687) (lf 3260687))) (node (node (lf 1297089473536032792) (lf 1135009370007896122) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 13490503816) (lf 1080990365681238056) (lf 13490503816) (lf 13490503816)) (node (lf 13503584176538450182222) (lf 9445624753240890982408) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293515))) (node (node (node (lf 1335431) (lf 123154967126112) (lf 1335431) (lf 1335431)) (node (lf 15906218125) (lf 131956697292900) (lf 15906218125) (lf 15906218125)) (node (lf 15101255881) (lf 98415417982984) (lf 15101255881) (lf 15101255881)) (node (lf 8255266875) (lf 84667764539418) (lf 8255266875) (lf 8255266875))) (node (node (lf 148437157003270) (lf 783713205909569566) (lf 148437157003270) (lf 148437157003270)) (node (lf 1564823) (lf 1008908580776837178) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 990882084149420068) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002361) (lf 5369266236) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 120409073901723) (lf 1135014320024813612) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 8412670146501176623132) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846534) (lf 1062971569863491678) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326241) (lf 1153043558988234832) (lf 3326241) (lf 3326241))) (node (node (lf 99517413499043) (lf 131954483134528) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794243) (lf 1117002670294368300) (lf 1794243) (lf 1794243)) (node (lf 141303419363565) (lf 6051225687487578062860) (lf 141303419363565) (lf 141303419363565)) (lf 3539287))) (node (node (node (lf 9463472261) (lf 878294296514854936) (lf 9463472261) (lf 9463472261)) (node (lf 16174669993) (lf 138554572365948) (lf 16174669993) (lf 16174669993)) (node (lf 1117015867253227672) (lf 1153019920025387016) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889361469) (lf 8781541976481743814682) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12147957907) (lf 1116999920575774750) (lf 12147957907) (lf 12147957907)) (node (lf 8120639513) (lf 1035953268285292644) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 135804450734140) (lf 1843297) (lf 1843297)) (node (lf 141303956250849) (lf 999920069864292412) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10537361549) (lf 864790093830291508) (lf 10537361549) (lf 10537361549)) (node (lf 8657575999) (lf 7895981169550786134046) (lf 8657575999) (lf 8657575999)) (node (lf 1007723) (lf 7305604282303086018568) (lf 1007723) (lf 1007723)) (lf 3506485)) (node (node (lf 3154452519) (lf 126457260564582) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 1080966177230372916) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8707601870102859120652) (lf 2056371) (lf 2056371)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1116976279800709144) (lf 13356032135) (lf 13356032135)) (node (lf 1080959579624636560) (lf 109961632940060) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 16846135515) (lf 990868890009886732) (lf 16846135515) (lf 16846135515)) (node (lf 1139548161054703836) (lf 990882084149493796) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838725143) (lf 954870334661230632) (lf 5838725143) (lf 5838725143)) (node (lf 137451705688242) (lf 900812294920142876) (lf 137451705688242) (lf 137451705688242)) (node (lf 6913040483) (lf 130849266237491) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 122052099571780) (lf 3514795) (lf 3514795))) (node (node (lf 122058542669978) (lf 1135014320561684532) (lf 122058542669978) (lf 122058542669978)) (node (lf 1459221259480481796) (lf 8486276985408123666472) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639781) (lf 990866690986704904) (lf 139104127639781) (lf 139104127639781)) (lf 3522881)) (node (node (lf 2751766537) (lf 1117009265149542484) (lf 2751766537) (lf 2751766537)) (node (lf 14698586323) (lf 131956429357152) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 1071933684510654476) (lf 16712114405) (lf 16712114405)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 92368641548328) (lf 548871) (lf 548871)) (node (lf 4094009381) (lf 1035951072684589152) (lf 4094009381) (lf 4094009381)) (node (lf 12618104422856248573974) (lf 1080990369707769956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8781713105571002810380) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 1155085) (lf 1155085)) (node (lf 466967) (lf 109962706681900) (lf 466967) (lf 466967)) (node (lf 139103322218653) (lf 1062934181702950938) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841401) (lf 1062939679261327396) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12416393353) (lf 878307491996762156) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 7084360458003596869660) (lf 33538661785629) (lf 33538661785629)) (node (lf 129757741858980) (lf 129749620490291) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375385) (lf 8781641079862801956934) (lf 3375385) (lf 3375385))) (node (node (lf 15235063971) (lf 109964048818240) (lf 15235063971) (lf 15235063971)) (node (lf 876611) (lf 900815594528817196) (lf 876611) (lf 876611)) (node (lf 132507192058031) (lf 1071931485487497224) (lf 132507192058031) (lf 132507192058031)) (lf 3244369))) (node (node (node (lf 1597579) (lf 126456924602470) (lf 1597579) (lf 1597579)) (node (lf 385063) (lf 1135032459752079460) (lf 385063) (lf 385063)) (node (lf 14430052505) (lf 891811141637423112) (lf 14430052505) (lf 14430052505)) (node (lf 16980598971) (lf 1071941381091983386) (lf 16980598971) (lf 16980598971))) (node (node (lf 1216014783430770694) (lf 109961767116830) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 2023575) (lf 1135012668878323776) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 1062947929356861476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358969585) (lf 130849266237500) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8043618172539877081226) (lf 109964250431534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 9371954881531346681884) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 630578718649188360) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 8707863122861712195676) (lf 3309861) (lf 3309861))) (node (node (lf 99517145063557) (lf 1135014321366990912) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925259) (lf 9371954890327439704108) (lf 1925259) (lf 1925259)) (node (lf 140753663541484) (lf 693631313797922828) (lf 140753663541484) (lf 140753663541484)) (lf 3195229))) (node (node (node (lf 11074117765) (lf 109964250251288) (lf 11074117765) (lf 11074117765)) (node (lf 12953428137) (lf 1135043454868357240) (lf 12953428137) (lf 12953428137)) (node (lf 1794139) (lf 738667312688955404) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1062934181703188506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147957893) (lf 1144021518340046878) (lf 12147957893) (lf 12147957893)) (node (lf 16711622837) (lf 1144039659342381156) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 140746079264828) (lf 70925010329681) (lf 70925010329681)) (node (lf 9482770506747171700960) (lf 1062971565098647612) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 120956816408716) (lf 954862086377865268) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806492703664705601592) (lf 9371783745845017919518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943843) (lf 8707556831907562078216) (lf 16040943843) (lf 16040943843)) (lf 3424567)) (node (node (lf 11745435815) (lf 136352865214584) (lf 11745435815) (lf 11745435815)) (node (lf 909391) (lf 1080969476167958586) (lf 909391) (lf 909391)) (node (lf 2007157) (lf 891789696731414540) (lf 2007157) (lf 2007157)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 1143997877564981272) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 131951865495580) (lf 1466419) (lf 1466419)) (node (lf 14967070875) (lf 999876089398845452) (lf 14967070875) (lf 14967070875)) (node (lf 70927023726655) (lf 1153011673150750756) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 9150341751067296202780) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772459235) (lf 140754065293380) (lf 15772459235) (lf 15772459235)) (node (lf 3211529) (lf 999920069864292420) (lf 3211529) (lf 3211529))) (node (node (lf 4362330141) (lf 878307492936286266) (lf 4362330141) (lf 4362330141)) (node (lf 12027664488512300269574) (lf 8412553059507934543912) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091565) (lf 1152996279987961864) (lf 139104396091565) (lf 139104396091565)) (lf 3227973)) (node (node (lf 11342766217) (lf 1008923977362178134) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 1117018065336205412) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 8191246158425383026700) (lf 16980549845) (lf 16980549845)) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 95667176431662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315365933) (lf 1117015862219309152) (lf 7315365933) (lf 7315365933)) (node (lf 14967038103) (lf 1117024664285020260) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 738675005847797786) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1206988891270258692) (lf 1116978478823964700) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564857) (lf 1116988374764159022) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 1112519960179884058) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023808577) (lf 8707854084876131860516) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10404224882845128286226) (lf 1026915282369413164) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 95509714830349899919687708) (lf 8412553052910864777244) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1892455) (lf 130849266335795) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 9445795924111591833670) (lf 3195163) (lf 3195163))) (node (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679555) (lf 9297969755648862617644) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 8781641045777941495816) (lf 140203773452463) (lf 140203773452463)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 136352529252472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 131956831969382) (lf 16040583343) (lf 16040583343)) (node (lf 15101239449) (lf 990866690986631176) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 990876586591420442) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812127763) (lf 1008893187278503966) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 136352864796792) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 108856349261875) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358904001) (lf 999907975236206652) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6241361947) (lf 1026927929101942830) (lf 6241361947) (lf 6241361947)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 8120999977) (lf 8117197971152999383048) (lf 8120999977) (lf 8120999977)) (node (lf 3195179) (lf 9445795936206219739228) (lf 3195179) (lf 3195179))) (node (node (lf 125906229502117) (lf 116561655914580) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480269) (lf 9298276000423524368428) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 8781343810401557757964) (lf 2007267) (lf 2007267)) (lf 3162463))) (node (node (node (lf 4764803079) (lf 1008889888743620632) (lf 4764803079) (lf 4764803079)) (node (lf 16174817453) (lf 1144052853146370172) (lf 16174817453) (lf 16174817453)) (node (lf 6241869851) (lf 135799081762828) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 8707854079378573721626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954848893111255172) (lf 810740301231980584) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622825) (lf 138554572406908) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 135802974158916) (lf 6510321745) (lf 6510321745)) (node (lf 9482770504547611443392) (lf 1153052355081388092) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 253975) (lf 1026919680415924276) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 9298167906335885885470) (lf 1597507) (lf 1597507)) (node (lf 68726792429613) (lf 738665110243147784) (lf 68726792429613) (lf 68726792429613)) (lf 3178813)) (node (node (lf 15503515811) (lf 139651400097918) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 9298185936127558189114) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 1062926485121630220) (lf 8121131061) (lf 8121131061)) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 774704907143184412) (lf 110511187370119) (lf 110511187370119)) (node (lf 417811) (lf 837756401773658142) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 1071933684510515212) (lf 1810525) (lf 1810525)) (node (lf 141304358985967) (lf 999889283538518052) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14429708439) (lf 1035935127954047016) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 6862963500321660567580) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 1112510067527876678) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1062971565098647620) (lf 3195149) (lf 3195149))) (node (node (lf 6510092319) (lf 1026922978950807610) (lf 6510092319) (lf 6510092319)) (node (lf 127008023060679) (lf 1026930677478359080) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167084) (lf 999873890375729160) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162439)) (node (node (lf 12416524425) (lf 1035945575126450262) (lf 12416524425) (lf 12416524425)) (node (lf 1531287650685304900) (lf 138554572865660) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443416757) (lf 990868890010124300) (lf 16443416757) (lf 16443416757)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 105562781081664) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 1144037459983581280) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 1112466082901360648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 8707601877799440515098) (lf 8389615707) (lf 8389615707))) (node (node (lf 7526974222789667537028) (lf 1144021518205829148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564851) (lf 1008905282241953844) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 891811143516471332) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 8781650068370359042084) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10404369013426501148690) (lf 131954482970668) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362592315) (lf 1035937875927810076) (lf 4362592315) (lf 4362592315)) (node (lf 7449927719) (lf 140749501890640) (lf 7449927719) (lf 7449927719)) (node (lf 3326235) (lf 1071977664975962192) (lf 3326235) (lf 3326235))) (node (node (lf 88255274414891845003001860) (lf 1026927930309902400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695939) (lf 9297996777246626889772) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 9445732839631948070920) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 139651064135806) (lf 4630585349) (lf 4630585349)) (node (lf 11745468561) (lf 1144040758518464614) (lf 11745468561) (lf 11745468561)) (node (lf 16711950537) (lf 999897532694511624) (lf 16711950537) (lf 16711950537)) (node (lf 70926889607261) (lf 1153006175592677402) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1269907) (lf 1035914785042776094) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 1026943870007279712) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 7986610236) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224751809) (lf 122052099571772) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 4093878285) (lf 1116988374428614702) (lf 4093878285) (lf 4093878285)) (node (lf 12819226783) (lf 1135039057962696732) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 9445363544462503018504) (lf 8255283307) (lf 8255283307)) (lf 3326251)) (node (node (lf 8412490009117514285188) (lf 123158725681248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6376005711) (lf 1117002670428586030) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7305649320498383061004) (lf 2023651) (lf 2023651)) (lf 3342687))) (node (node (node (lf 10134560903) (lf 1035911486507892760) (lf 10134560903) (lf 10134560903)) (node (lf 16174620817) (lf 774704907478728732) (lf 16174620817) (lf 16174620817)) (node (lf 8255135771) (lf 76971183071244) (lf 8255135771) (lf 8255135771)) (node (lf 9445872513900345131228) (lf 8781713113267584204826) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954862087519273092) (lf 878307491728326696) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4228341787) (lf 8264852999531353325596) (lf 4228341787) (lf 4228341787)) (node (lf 141302345490653) (lf 120952453627955) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227907) (lf 1062958370958917700) (lf 3227907) (lf 3227907))) (node (node (lf 122606218076311) (lf 131953476067380) (lf 122606218076311) (lf 122606218076311)) (node (lf 1728707) (lf 1144046257351671838) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8191093033839028895752) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 1026937276360065108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549364817) (lf 9371954901322555981888) (lf 22549364817) (lf 22549364817)) (node (lf 7852564565) (lf 76971183210508) (lf 7852564565) (lf 7852564565)) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 837755301926486044) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466515) (lf 131951999713310) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 806234503587856410) (lf 53332555767837) (lf 53332555767837)) (node (lf 140204578824415) (lf 891802891542118436) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1677910025) (lf 1116999921246863400) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860077) (lf 8264916049926136627228) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 1062958375723958342) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 1153051255569743940) (lf 3326221) (lf 3326221))) (node (node (lf 6510092313) (lf 131953878720570) (lf 6510092313) (lf 6510092313)) (node (lf 8486430125394151096454) (lf 1135017068535447592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007367613317292) (lf 891787498379329544) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443)) (node (node (lf 7181131821) (lf 1117010368419266646) (lf 7181131821) (lf 7181131821)) (node (lf 1810645) (lf 1080987070233313366) (lf 1810645) (lf 1810645)) (node (lf 974951) (lf 1152998479011381260) (lf 974951) (lf 974951)) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 107212853870620) (lf 548869) (lf 548869)) (node (lf 1342130966965354530) (lf 1026943869671735392) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 52232641372183) (lf 1117024664016584800) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 8707863078881247084556) (lf 2023639) (lf 2023639))) (node (node (lf 7379454317793767399556) (lf 109964250284060) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622757) (lf 1035920282936459304) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441811996) (lf 98416626106394) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881518900173848766) (lf 9445624768634053771300) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416393353) (lf 878300894926897196) (lf 12416393353) (lf 12416393353)) (node (lf 35738221912093) (lf 8412499009715336232988) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081079461) (lf 120958292295760) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293455) (lf 1153030364848586822) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1135014320964337722) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 9298194933431208296488) (lf 745551) (lf 745551)) (node (lf 13503516619794991923246) (lf 990866690986868744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342667))) (node (node (node (lf 1597575) (lf 123158389719136) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 131956697751652) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950551) (lf 98415418048520) (lf 16711950551) (lf 16711950551)) (node (lf 17114833147) (lf 990876586591354906) (lf 17114833147) (lf 17114833147))) (node (node (lf 148439304486918) (lf 837756401438113822) (lf 148439304486918) (lf 148439304486918)) (node (lf 2023615) (lf 1026922979286351930) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 990890335318802468) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002353) (lf 120952453627964) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6862900449933387776138) (lf 1144008872681259052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 8265105201110486532124) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720846502) (lf 1071986461069115443) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178789) (lf 1071986461069115472) (lf 3178789) (lf 3178789))) (node (node (lf 125906229436579) (lf 1116998270033264704) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925315) (lf 8265105209906579554348) (lf 1925315) (lf 1925315)) (node (lf 16175194349) (lf 693631312455745548) (lf 16175194349) (lf 16175194349)) (lf 3391835))) (node (node (node (lf 1122437) (lf 864774700667502616) (lf 1122437) (lf 1122437)) (node (lf 12953444497) (lf 138554572824700) (lf 12953444497) (lf 12953444497)) (node (lf 1117010369560772760) (lf 806229005090111500) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 68726792364093) (lf 9445624763136495632410) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147990675) (lf 1134993976845107230) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 131956697333860) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 122057803939900) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956250817) (lf 1062970465587003452) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 14832345243) (lf 878307492533633076) (lf 14832345243) (lf 14832345243)) (node (lf 4362575929) (lf 8264916051025648255006) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 693629114774667272) (lf 16040960235) (lf 16040960235)) (lf 3522869)) (node (node (lf 6912548903) (lf 16107765899) (lf 6912548903) (lf 6912548903)) (node (lf 647239) (lf 9297996781644673400884) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 8781388846397831544844) (lf 1859795) (lf 1859795)) (lf 3260781))) (node (node (node (lf 891803995751907463) (lf 1116999920173121560) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1080969475363537040) (lf 963856091828633628) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14832853147) (lf 990890333708189708) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609204256988) (lf 999889283538452516) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893331) (lf 963862688562855976) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 8412471988117571960860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 130853897093188) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 129749620490308) (lf 3547567) (lf 3547567))) (node (node (lf 122058542669974) (lf 1144013270727770164) (lf 122058542669974) (lf 122058542669974)) (node (lf 11953940565910645915652) (lf 1080958479843557416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 999873890375663624) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 3825541129) (lf 1117009268907638868) (lf 3825541129) (lf 3825541129)) (node (lf 14430134419) (lf 1117015866312949856) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 1152998479011282956) (lf 16712114389) (lf 16712114389)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 107213659177000) (lf 286739) (lf 286739)) (node (lf 3020201997) (lf 131956428857440) (lf 3020201997) (lf 3020201997)) (node (lf 14967038163) (lf 9150621013826612281444) (lf 14967038163) (lf 14967038163)) (node (lf 17249018101) (lf 9445795892225754628108) (lf 17249018101) (lf 17249018101))) (node (node (lf 147336437276676) (lf 1026927927893983260) (lf 147336437276676) (lf 147336437276676)) (node (lf 516119) (lf 1008900884195442732) (lf 516119) (lf 516119)) (node (lf 139103053717661) (lf 1062947928685772826) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841377) (lf 1071946878650286116) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1269787) (lf 109962706640940) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 7084387479601361141788) (lf 68723570810925) (lf 68723570810925)) (node (lf 134155788370084) (lf 129754385449040) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408153) (lf 9445723866517553774662) (lf 3408153) (lf 3408153))) (node (node (lf 1017911383462019235) (lf 109964250579008) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 6862999537914772619308) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 1152996279988125704) (lf 140203907735727) (lf 140203907735727)) (lf 3260753))) (node (node (node (lf 1335443) (lf 16107307147) (lf 1335443) (lf 1335443)) (node (lf 909359) (lf 1135032463510175844) (lf 909359) (lf 909359)) (node (lf 16711868569) (lf 74772159815688) (lf 16711868569) (lf 16711868569)) (node (lf 17114816747) (lf 1153006175592611866) (lf 17114816747) (lf 17114816747))) (node (node (lf 9731940489) (lf 109964250300446) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361316282518) (lf 123158725263456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658223678075989245982) (lf 1071946878650048548) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358969569) (lf 140746078847036) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1286173) (lf 1008901983371526190) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8486529180390187106332) (lf 8523341855) (lf 8523341855)) (node (lf 8121016421) (lf 630578719186059272) (lf 8121016421) (lf 8121016421)) (node (lf 3326245) (lf 8781650099156684619868) (lf 3326245) (lf 3326245))) (node (node (lf 125906229469349) (lf 1144019867797536832) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634058124478226382986) (lf 8486529189186280128556) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 111830139851395718072385586) (lf 8117261023746805940236) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3244381))) (node (node (node (lf 1351813) (lf 954870333587488792) (lf 1351813) (lf 1351813)) (node (lf 11611218065) (lf 1135043458626453624) (lf 11611218065) (lf 11611218065)) (node (lf 6376104027) (lf 76969840893964) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768237) (lf 1071941381092147226) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14295670937) (lf 774711504212951080) (lf 14295670937) (lf 14295670937)) (node (lf 12953526441) (lf 131956831551590) (lf 12953526441) (lf 12953526441)) (node (lf 6510338129) (lf 108856349327411) (lf 6510338129) (lf 6510338129)) (node (lf 9482770506747171700928) (lf 1071978764487606332) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1080969474288910366) (lf 17248559295) (lf 17248559295)) (node (lf 16846282987) (lf 8781343808202534502408) (lf 16846282987) (lf 16846282987)) (lf 3506487)) (node (node (lf 11342766215) (lf 138551888011388) (lf 11342766215) (lf 11342766215)) (node (lf 14966972615) (lf 9298023806540972556346) (lf 14966972615) (lf 14966972615)) (node (lf 8389599349) (lf 76971183144972) (lf 8389599349) (lf 8389599349)) (lf 3309935))) (node (node (node (lf 1188972292462395396) (lf 1144021517937393688) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 434227) (lf 1116978479159509020) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 999897532962947084) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 891802890871013412) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671546515) (lf 1026913083346157608) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 9297915703657241051164) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 108857020432435) (lf 15772475619) (lf 15772475619)) (node (lf 3227913) (lf 1062970465587003460) (lf 3227913) (lf 3227913))) (node (node (lf 6509813789) (lf 109964250529850) (lf 6509813789) (lf 6509813789)) (node (lf 12027736546106338197510) (lf 9297996775047603634216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 891787497708224520) (lf 139104127590605) (lf 139104127590605)) (lf 3260741)) (node (node (lf 12416524453) (lf 1026938372113596502) (lf 12416524453) (lf 12416524453)) (node (lf 64327672045637) (lf 131956832010342) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 8707754992490189996044) (lf 16980549813) (lf 16980549813)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 107214464483380) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 1117015865977405536) (lf 7315234829) (lf 7315234829)) (node (lf 14430036119) (lf 1135039062794535012) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 7305649328194964455450) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 1116999920441557020) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 837768496401563700) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 90163980427300) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023611969) (lf 8781641061171104284708) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10404368998033204142098) (lf 1026927928967725100) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 95509714830349899919622172) (lf 9150422815860589019164) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449927779) (lf 130853897093200) (lf 7449927779) (lf 7449927779)) (node (lf 3244315) (lf 9445804931310846591046) (lf 3244315) (lf 3244315))) (node (node (lf 55528894308389) (lf 1008911878976176192) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794253) (lf 7084387488397454164012) (lf 1794253) (lf 1794253)) (node (lf 140203773255855) (lf 9445723832432693313544) (lf 140203773255855) (lf 140203773255855)) (lf 3391829))) (node (node (node (lf 1089541) (lf 138548129915004) (lf 1089541) (lf 1089541)) (node (lf 130854635823270) (lf 1117019164512288870) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711852233) (lf 990890333439754248) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 999883785980379162) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5570256915) (lf 1008913529518686238) (lf 5570256915) (lf 5570256915)) (node (lf 3825639449) (lf 138551888052348) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 108863664209980) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358772929) (lf 1062958370958917692) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 33537051025421) (lf 1035923581135798318) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114341567) (lf 1080990364875931676) (lf 17114341567) (lf 17114341567)) (node (lf 1925227) (lf 8190984947447971807240) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 8781713150650979549278) (lf 3244331) (lf 3244331))) (node (node (lf 125906229436549) (lf 117661167083606) (lf 125906229436549) (lf 125906229436549)) (node (lf 129757137707148) (lf 900825490267832366) (lf 129757137707148) (lf 129757137707148)) (node (lf 2007251) (lf 9445426597056309575692) (lf 2007251) (lf 2007251)) (lf 3211615))) (node (node (node (lf 188423) (lf 1008913529116033048) (lf 188423) (lf 188423)) (node (lf 16174653585) (lf 1144052856904466556) (lf 16174653585) (lf 16174653585)) (node (lf 6376087635) (lf 98415686483980) (lf 6376087635) (lf 6376087635)) (node (lf 141304224719069) (lf 8781641055673546145818) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954862087519273106) (lf 878300894658461736) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622809) (lf 6420178592157042720796) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 12013142084) (lf 8657838173) (lf 8657838173)) (node (lf 9482761497348356702400) (lf 108857020432452) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 516127) (lf 1026927929504596020) (lf 516127) (lf 516127)) (node (lf 565315) (lf 9371954882630858309662) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 7305649318299359805448) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195197)) (node (node (lf 11745419399) (lf 963886881576763476) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 9298194943326812946490) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566565) (lf 1071933684510588940) (lf 8389566565) (lf 8389566565)) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 878296495806578716) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482931) (lf 109961767157790) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 1071933685114978316) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304358985951) (lf 1062939679261229092) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14429642887) (lf 131952670761000) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 7084324429206577840156) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778806341) (lf 999907980940656710) (lf 6778806341) (lf 6778806341)) (node (lf 3244301) (lf 1071978764487606340) (lf 3244301) (lf 3244301))) (node (node (lf 4362313753) (lf 1026927929907249210) (lf 4362313753) (lf 4362313753)) (node (lf 127007083520135) (lf 1035937876733116456) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855504637150434525356) (lf 1062924286098440200) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211591)) (node (node (lf 828755251310133384) (lf 131955757768790) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832804051) (lf 139654084493438) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040562678857908) (lf 999876089399083020) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 107215269789760) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 1144037463741677664) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150857) (lf 693629112828510216) (lf 14430150857) (lf 14430150857)) (node (lf 8389615675) (lf 8781388854094412939290) (lf 8389615675) (lf 8389615675))) (node (node (lf 7527046280383705464964) (lf 756691608145297438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466535) (lf 1135006071808557108) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 90165322604580) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926620958785) (lf 9445732855025110859812) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 102815008792731) (lf 1116987274916986924) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 131954818383900) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 140754065293392) (lf 6912794663) (lf 6912794663)) (node (lf 3178785) (lf 1153042459476590672) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414894044026257412) (lf 1035933476740448320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794255) (lf 900825490133614636) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 8781713103371979554824) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 2483134469) (lf 2483134469)) (node (lf 16174669997) (lf 1144040762276560998) (lf 16174669997) (lf 16174669997)) (node (lf 15101141145) (lf 1062947927477813256) (lf 15101141145) (lf 15101141145)) (node (lf 70926889558125) (lf 891797393983979546) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1728659) (lf 131951999672350) (lf 1728659) (lf 1728659)) (node (lf 8120705081) (lf 131956428898400) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 16576544828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224686305) (lf 129749620490300) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6241361933) (lf 1116999921649516590) (lf 6241361933) (lf 6241361933)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 893035) (lf 6051225685288554807304) (lf 893035) (lf 893035)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 125357748478052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449747535) (lf 1080987067548958766) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 738667310071709708) (lf 2023603) (lf 2023603)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1035935126880305176) (lf 11208302727) (lf 11208302727)) (node (lf 16174817425) (lf 783712106733486108) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961242) (lf 98415686582284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 90164517371940) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 109962438205480) (lf 1237015) (lf 1237015)) (node (lf 8254873627) (lf 9371657643955939688476) (lf 8254873627) (lf 8254873627)) (node (lf 17248821471) (lf 120958292295748) (lf 17248821471) (lf 17248821471)) (node (lf 3252619) (lf 1071965570347876420) (lf 3252619) (lf 3252619))) (node (node (lf 122608365592731) (lf 131954483036212) (lf 122608365592731) (lf 122608365592731)) (node (lf 1859779) (lf 9372080983420424912926) (lf 1859779) (lf 1859779)) (node (lf 1639378441399468076) (lf 74771354583048) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375425)) (node (node (lf 1384489) (lf 1035944471856726100) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 1135039060378615872) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 990868890010025996) (lf 7852564533) (lf 7852564533)) (lf 3375481))) (node (node (node (lf 7379382255801213173892) (lf 878304192388087836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 1116979578671136798) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 84666422288410) (lf 68725987057693) (lf 68725987057693)) (node (lf 140203773386943) (lf 8117459195324550135844) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825410057) (lf 1134999474403246120) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 8412490002516081475612) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1062958371697426502) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 990900775847329862) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471254331416) (lf 131954483085370) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8486466154191170060422) (lf 1144024267790204968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 8117459179931387346952) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 7181131823) (lf 1135024763170685014) (lf 7181131823) (lf 7181131823)) (node (lf 2007253) (lf 9150621006130030886998) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 8191345237617185357836) (lf 974935) (lf 974935)) (lf 3178881))))))
set_option maxRecDepth 524288 in
private def p30627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac330492f83f224ba7e0c0df0c1200a400c83fd088a03647e082c706a60cdc7e58fd3941e097c4124fcb8d263f0e524825f10753f067d88fc11f6221544cb8a1d0e8205c445a49278d26292412a89269f831a7c42389af0e821f9e0b988a88e231c443f34fb18d261a544cb4a4d83f2234a4b1c08b04f2258a50ac6270cbd27fe12a886093f7159c32f480d9f621f8215ac2b514321a6c4cb42b58d321a7c4d540df81be203415a83fd13fd0ad615a808902123f0a4f5c0e9134f0d040b0416587fa036a0b1c163054a0592406ca51056a037c4d380290032203406949e58c063f2a4e5c33706a5269e06f808b01120534014801901b5254637a88c38fda1c82432c5eb0ace14242e0865c8e830d044a840df856a27ac44a89cb0e82279406f8089019221941608fc108ea230c212848d13f629341ef80e30bb20fcc3cb86e30e1e04040348fc291872854461817d134d230e50a82c706a60cd44614fc1856a27ac52888949f6f17bc3304faf8bde3e2e313866094a3022c044814c8ecb1b9c3b249eb856a272c3a089e507560e6c04580890052006409780d5087e2854249847d13d636bc09e8e2693d704c40998dd092cf13ac2844741856a1d0421889ca92c70cc417148c382e6230a4a8c08b01ea3eda4a2c2c70bea09dc015801912a11d0615a8a41056a28542fa8277005600643a082c7128a29443478a4d12a30a2c1fe86670ace15b40de4945866e3e0248fc25f00fa0e12425c1f9123d1d064d3874110ca203621c89ca8e8305f450a42b5856a0b5c3a0843712911d0616b82b5101a100c30080df07560e8c045874112a2212c2f28615052a0a64169894513d61a5c7e0896690970b5c4a88403005a00a41d583e90c020eb4015895510961854149829505a625144f5869712ba259c31385cb0d06162c279484b8c0216cc2f189eb12c61a3c4ae8967066e1a0c2c5853112b11d0616b843d12910d1630085e51fa20a5c30a42d78c0217a41668614856b1804014801904fe0b5c30a85e710a2037c406860105ae18542e685e50bc6179c1a282b50b66100c30087410886273c34789d3066e3e2a3a0c27f13fd0d1600c827f0052212c4dd42b5856a09bc2ff8fd31faa281c50c8197060a0a043a086e30e1e26ec2218faf01c604041a28a029fab3f4c34e817d1f5e110c4e74fd3803209fc014898d1097110c06c42d784fe00a400c82d710963f3e21b80d88fab1ba43ea85ae9f83189c7e086849f7b05f4503484b85ae0b4c7de84331f9e212a7e8c4eb0a5114ae2c5852a9f9f26340be89ba9f7b006416b827f005203627d8c7f30e813d7e318868494070ad413781e503c23d8414248fb8dd21d24148480d8c0223ec406861493ff00a400c80d893d7258c34e894491f717a400c85e7005223ec21780d8932700ac01086830d0a163c2c584151f7923ee2f285e30b66180406f89ef13fe23ec4f5869d0d1e264c4fb8a03066e14c4341858b13e523ee2f385e9003200a4428c44101b1203616982d7101a1084219899310a205f44f5480d8052006416682d701b1037e47d8601101a23ac06f88db1f62178c30a82d702fa210a175c2911ebe1c3206fc80d11d623dc300808b0056008416986150b6616e42e685e50bc6179c2f488ef11fe238c46a868f04de240c19b86850d060bac24e858f0b16236447981dd0c3e17f427282af01be105447383df1ecf3d9c7a3480d80420064220843d101a020c7e24fcd8bc618527e5c3370c4e3e2e7c586849f9317141574fc78c4e172a7e2c08901613e2e1d583a3011600b40158021003212ec7c581609f8702c44194fc182c212ea7dfc0f9055d3ef60ee82ae9f77022c044802900323ee60a680d48e231b943884fb7896e05a279fc2791e7d3ed613c86030c62172a7d9c27705153ec647f88db0d3a23aa7d7c85510d21a744234fad8212020a7d5c2170a7e156a3cec7f70f393ea631386829f4f062c0ee4fa588ce04a27d1c27905ca16ec15746678cce16cc3314fa184f218b41744f9f84f20b8a7cec5ed0cc9144e30281d509e2149a286c50d0b6a144a7cdc5f10a111ade35b83370d093e66044804b01393e5e1a8834f055d3e56209837a9f27022411383b5009a027a3e2c7c50edb1f743b6440d8bfe10327c8c3b30096052c04e437d86b60df27c7c221013d3e360e8852a9f1703a407384bb075600d27c4c1d909d6149a4e1c8df0a66270a7c3c7eb0e653e161ab84fb007a0d9236fc0910dee1b7c3b683649f0713ec2ac4f81858e0d4a7bfc6f91efb1f343d84f7b86ae140c02183649ef307540e9859c8e7700ec0f2806e8dc31b8439d4f7780860d5c1b2819f1eeb1dc4396c7bb0e593dce23485ca8e6b1fb439a4f7181523d467a887349edf11b41d74f4d807e3d340484f6d80aa01ba7b5c4770ab93da62048f678b5e1e7c7b2c7f30fad1dd63f587749ec71ca43f686ec9ec30a4439f8f5f8fee1d227aec1f101013d6e39987eb0de53d6602d80a89e8b0d043138f449eaf1bcc7aac7eb0dfd1c4e3f587129ea71c547a8c7ed0e013d3e3e487bb0df53d360cd86f70e571f743954f4b89fa15627a4c47b0bb219327a3c3df08113d1630184b50d521a127a1c3d30b413d0630281d1055d3cfe19d8f3d8c620b9a0d8c1a3036200d260cc1d90a592e2e60c853117152ffe2fe85ff17fd3cee15982ed0699) (ReplayFast.packedGroup 6 0x3d140b888be90cb037c09c884b1346022c43484db091a058c432889090d3294406f81391096268c0148019112203542208a410d2a29247a2886582da22fa42ec4db1f75212e12c882e908718047e64837882612ea3e9c3f70b951e5e19f858f039a08da3a4c5c30cc104e606f81390c2b180416a8fcc848b0cfc2ce41398272037c5078a410d3e18544d182cf139504e60458fa101be096c12282510e921e5c34f813912e11e5e4b5892903f2242a3a4c981109624f23a3c5eb13f51856507869314910ad630082d50c2909b63008614827324bc48940df81be1d2434f8693056a09b409c87970fa61d1c48185330a6a28f451884eb102b17ac408c5670a111f4e52489c7085a27923cbc7d30f2d1d2615a826d01be00ac00c88eb1022283c3a485330a6a282c50384eb0bd6159c285825503711d2613680df02720ad44088815141e0b441d5839b0056006413b85ef128a032414584930e9221940de481593ca10b44dd481181be09b447582b50f2e189c50786030a6614d45058a19140d1f4e4d186271fa91e5e7d88a1c8e93082c4938fda8e8f0cdc37242b581be09b415a8989066e04e4372c2d106a509b609c80df0dca09b2388c33b11611b96214843f086a032437285d30baa2532372c8df0e2225244d9826f011602240a684750e8e0a143a286e50f320fcc1ef89b68e8f02240c88193032e271c48789bf0ad608a2141c26f0f4a0a0c373c6e70e8d1c4616182b911a91b8e137828284db04e421f8885027209b408487110dc51d0630186270d011c4604480b10dd305b440e46e38272037c21f81090dc63f1440484b513a61a544c646e38116058c456426d84da00a400c8139086a036c13b82d10bde0a2c0848089005602c44178255037a159c32f86b78b821422136c0df027210fc13689cf0d362632193c7f30f2d09b609c843f12b2208209cc0df04da04e41938a550d363f0c4d746638e220402193c0df02721a543468a451fb226aa09cc139064e198c2468a508cc700a400c80d4864f0c9c09c848914a210c44e3802900322514069452b8c0a3f42193c26d0272037c1938fbb086214ac34a89d28a5710c44c643278116136c2468163064e1a54436817111950c9e04581631102211c0b588a884db04e406f8603064e189c136866309b6123449186b7117e14ac440816b108d198e06f8139064e09b40448021003220bc058895d010514ae0b8886084db09b449186270c0614ac26d848d0d02162c33186e90dc605c40b588808a5709b4491852b0cc71f4c421452b8cc61d04136852a8e8319fc271452b867e0a8c30180890a6614d42d6856d0ace09844df8a2101620e0c295466384da248c313860311621a0c342858b0b1e12742588749058a1d043e9866304e225ac0b888a68fa7236c0b8889e84db248c31386390c060cdc35b82491162136c13688cf149a2362136c6030d6e12c4124833711621274341858b0e921d04162866304da09bc47b82c71135198e2fc8533126e25e44f981c5064a0a443a786e50f463d1c4ef843113850c9e301813901be1f4c19b8663116211d426d89230d6e1a1c30b88150492162c40885cf064e1d2642186e98a662172193c327113e1b8e29988bc864f0c9c46c853312f10c9e07082c50bf209c419386e911a623cc0e482910e961d3c37186e50fae1e8c46f8431084a238c47383df0b5e146420546e9858a17e441b86e90e920a440e381c5126d20de3ca8533138610c421289df13e620661ef83f2902b25f4417893904a607e448d47d381be1f4c522869b13451f4e09c87d3102a21a44d581711246231a40ac0df0d36236c3018fd30a6614d42e0898d133e266c2c58f890a4a09841c18fc48fa7037c12b88370d362072398c7d30e61204647f85331471198e33188151236097c4084815903224e441788191272092440a4939848e097c49c4819827220644ac895d88623eea4acc25f138d206619b88b103f22062491c08b096a058a47bc6030052008434186851326261425a8fbe9163022c13c8f3c8cc727fc331825511ed198e06f833704763e04331474181c60384458466384aa24e40e2866301c603844fb8741117d198e16189630bf225f4138832505221d24374873f148a25742e782f9050504e606f8fc10272248c489866312b20ad2331c9131fb6189c507856d0cc53f6e4c48fd7141d248e09c80df1fb6248c49348cf91fe233c47b8fd78ada199a491cfdb01be1a6409c8fd71246256612a89589faf3f047eb4fdb81be1a7c34981391f820ad448589a3135e15b431386628273037c09c8fb11fb628764d7869f14393f6e06f8139056a3f047ed88eb141e14d44328a069fbb1d8c3f1c7e50fc53f6e06f82b50c4e1a7c4d18fd591b63f4e30185330a6a267c4cd8a198b1613ac29382a30d0504e67e0813901bd26264c48a1d0d1a28624c4c6990d2629524c2c02b0042162c2c781dc92b3283c34c8a44913714cc4ac41399fa61a64349813911fe3f5c481413984163f4c34c86931faa258c09c898513120cdc44d413984163f4c34c86931faa294409c833711363f6612f88369137180c33386270ace1a0c2c585330a6a288209cc20b0116022401580191136295417d86670ace06f451881951cca384c09c8db89faf00a400c86270cc217b42f780d89fab0eb41cd8a49148a199c31385771f97)) (q (ReplayFast.packedGroup 6 0x14fc3854f8f80a6029a7a3c3d106f53cee0298daf845e02a24fbc053015126267128985817a03524aec001015124a6318833b05c923fe0ad88ad1003002405341ed83da07d415747f38152002c10147f18b7627da3f6c3bb1b5d1fae1dd83d88dbf0d5c36f47e5879e3e523eec0891f1d0d8e1ab836286cf0d5c1b3436186ae0d821b2c35706c910262ff84088fb717fc7a3460d8bf21832205c5ff081519c62fd86708ce717ec339466f8bf619ba1b8c35906e10dae1ac836a86df0d641b747d98a5e2fca140c26f05010a16137828486db0d641b647d7863a3cea3dfc27912b91ed63da89888f77018447f47b5877626123aec3d312511b6e3f286da8eb71d743ad473d8eba1cf2397c75d0e5d1c763ae871c8e131d74384474f8fda1d3a00ac7ed00291ca63f6872888bf1efc22f47a38f7e1e8a3ccc7bf0f311ea63f987d68eff1fcc3bf40b98fe602e23d3c7f30fe11d4e3f987528f0b1eec40047598f761d6236ec7dd0db91de63ee87788e171fac38546d98fd61b623c1c7eb0f6916be3ed85ae8f031f642d7445f8f52117a3bfc7a708bd0e463c183908efb1e041c8474f8efe0e423a6c78507211c2e3be839085231d3c14846db8e9a0a4205cc70b0171005636d80148dbb1b7400a46d98db200527d4c08b02c5389e1ab84fb007a389a7acc3c71eb1218630288609f4b180c7d44f8d81163e9260cc6051f19049e04581268257022c095412d811604b21c0c35b07010de61ad83788d03180c34042e984f20ba2344c6030d111a0e30186828253022c09443e986ba0fa2050c0890141026e044809a8d0f180c34345298c0a14a247bc605183114b6302852c8a4b181429245278c0a149a1bfc35b06fd0dee1ad837a89e70d7c279418f84f6063a04fc089013d0276044809c883b181c20e45bf8b7e23da7e6c6b90c29037e34580de9f2302247c84bff8bf22ffa3e6c3eb09251ee63e687b89f8b148c0ee4fc3870601fa7e0c28701a53efe3b586ec9f630f441d7446388ca118a7a6c3571e993e2e27a81bc8deb1bd43804837879e20da7c4c393073e124a3e7c7bb0f9d3d9633585888deb1fb437a4f5f809e06f27a6c2170dbd1bd637a8f3c9e6301747984f3d842e0242798c05f055d3c463c587ed0dea239a713c3650f8a156252ac04114a936be01c8a548de31d743784a5587b229463c58087947a023a042c085002e021a526c6470905292602a88ea8e97137c36a41c3852216bc7b2874a8377070c00e81ba88c7118c2e5498993120f0c1e28f22936704f44d947678dc21c6a3a8c2910ece1d424b5c6d312d61b5238ac7ed0e29230e01780d88f5b230c3d64a45948a369c09a8dd0948b04c409f8e2694831bb451ec7ed0de928e61ae83ae94433a9c3208eae9227022c4894a1d933226c434989a88f631ec43e6876e9433019c01a4a0b941637fc09d8db0941704dc0a18e5293ff191c2ad42e784f20ce417349fb827a04cc0a08dae8f8f0e241c386470f8d27de2e0854f0a52168a4f9c4d70905279613c82e693bf09fc06c486d89b621b23e3c7c70ab51f5e3eb85ae935f0e1c4d749d38236003c10349cf8096051405e80da937f04cc0a08e4893770b6c6a349b7804a06f24d9c1331b5926be18b81190e261d5249cc13312711b7e02084fb0dbd26ae497878a8f871f0c3f6878a91373e0c27d889a8f431f943d042e584f20b924d1c4e1092d267e3c987258eba1c924cbc54f0a9a172a4c9c7390e3204624c6c3fd092126264c28f0507923c024c2c3bf077a3c424c0c08b075d25f607d80d492f316d42e0866492e319e42cf496b8bc619924aec62d05c925661d7894d86be172a3abc7ed0ead1cce39987eb0ea925262648482928b0a1c06c493d9f0e1f0249cc2db062d1bf63ae86fc926f04dc04947238f9a1c8a497c7ed0f591f1e3e38f7d090524a6230867909ba12fa493c1410905248e04580bd1f49246e09e8092922702f42368128921f00e4048490b8c0e180c26149038c0e180c25c48ff872a0e4c1c18f9491ef0a7c2e4852691e7136479848eb807201ba473c21701251c663e6871891c70b6c08c48df882612e246ac8d50121236e323821f0286156c7a7809291b309f413d803491ab3d3c2ad48d38cf21b32434c04110d1233e014801b076a02823e4c4d507b913063dd87c8897b13041cf84bc8d0b180c19d8f5e85c7180c342428b84f20a2c171804f034a02f401a48cb8116215613c8854918f06247a646ff8dfe1fac37547878f0e0e4245ec76b0f1522d604888a787ae229637e875d0f25215619c82e2908f211c45246ef8fba1bba423c8a103f2229a40ec7ed0f8504e634581388fcf022c19a80f502c11ba63f389970dd221523f3c7e7103a211a3f3c17d0fcd22c621484c285c309c417047f785320a540b047f58fee1fd2456c45902b6045a454c8650121227e380876b8fda1daa44dc7c506c921a6434808e90db0ff4249486986c6219637e875d0ee521763bc87dd0e05212e3da87eb0f1121061e3805b012620ee7ab80a69043042403f481d82ea2102374c17102fa22d209cc81d01be212c09c825d04b61ba442e843f10411ba6045816309c6123440286e9101120ce0458fa0903b04e424485ed1f16037c425861504b6097440e88330d2a20ea430c1d10a51212e09c80df1096268c4328433086a290443086951492) (ReplayFast.packedGroup 6 0x3af42368047021202f47528359011e1bdc3b686f30eea0db41b7886906ca100c1ef87db0a2a13941f583ef09ea1e7c22383e901b21ea405c85e90c2e1b6482b85cb030e13ca4c4c13f011e1bdc3b686f30eea3d541c18ea51d620f1c02d90651eb20db44c480a720f638942018393072e02f40a7908b1d79299e6e78d6300423aec09f8fd50de63d5437b876d0dde02c41dc8daf14cd422e09690899252130a6d7c05320f63af42368039027e32ec65f806d00de03ec0ef80bd1d4a0d5c434836511d60fac27a85351cc6103c0278daf0446036476081bd050e0a242a385a7031a172c2ba8ad30c9e210a228c7510f4a10243ed84510901299e6e78d6300a6008475d813f1faa1bcc7aa907b1d7a1bdc3778713007202c465c8cbd1c4a053422a815120ca046408b80a51d6202d4192841314ce10343d2806d00de03fc0e28750a0d301843f28ebd07960564265844f20f612a425580ab02fe0604240805900ae0cb415e83df0ea21e94205505388aa05447fc8116a08f041c798503f80823a921dcc3b91d7d3f461178ec10deb265c7b746df8216041415743b99b9e008475d813f20d107d607f80d78ea21e92041cf51015500867e883b1004204bc6e781311c4a119c05e8f8d080204ac19c83fd0926136c0b38299020a035406b804f1f6500866e78ea50082023c37987131eaa3f4437a8eb106b61b7c823802100a2002402987e51ac63af40238109115a020c8418e2503ea051c829402187620d6c81f907b014e3af41dc80210fc9417e1ad905ea10f05fc842c7230e09418e7aa907aa08f054483190469fa3373c36f86f51d623afc7528fd100a6358c842812f026241dc7124fad808e3eb2842c6f51d620d6c6e786df1d7e3a947e880510fca3af40048041011e1bcc38988ad1c4a1bdc3b680531ac613ec1b383eb008e04244c2c1471309420e02481f10105420605e900ea0ff040c1574fd180823f4479e507d80ca0aba7e8c6f31eaa41ec75e86f70eda0d6c3f280611fa141ee1e58159014d41de05e902f808e403e1fe810901a9260619c82e48deb373c37a8ea5205e01048328e250762016c1e389810ed2401c4c483631cc63d641f580bd009e403c06a81091ac540be02083b1025e023c37986f71eaa1db44c48f58881f103c1f44989a0de0d9237acdcf1d7e3a9402086f5131240ba832c05b078e05440988f57814e3d5c04749899b9e419475f46df9b9e262483b86dea0f308bc05544018762196c2008498a0df13d4280906f1cc541d62a38f6f81163dba823c14f02a2248c71246df9d4a010483c835b0dbe3afc1d89047011e04c4712808b08ce02f47ec812b029e0ce41dc80a70e021dac1b183eb0f7e12621dcc3b9079a0ebc2a38ec0a08f1bcc37b8f550eda0d9427a9075208d41e636f8ebf025e3a94020808f0de61bdc7aa876d06ca13d4823907520ef014c1c18d62a0df08bc8375075876236bc837d0131d8126266e7906f131141ce24c812b205b0ce43df49899d4a010475886df1d7e0e144c086f30ed2023c1b1813107d6011c08489889303016c1e38f551302029c018814f02a240b2838d03d0b9541be758805b078e373c36f8ebf025e3a94020808f0de63d543ba80a7207e0db40a7815908063af44c084db073a12ea836c1e51ed9260602d83c707623d547ac80a7207e08bc0a881591d82389475e854707a62602834d0691d4941ae029806ca0d3010427d9067a0b2023a36fc2170dbe3a92817c05b078e40fc053814f02a240ba832c12f00b60f1c10b80930de63d54053815120c7051c7125045a08a1c0216ec2dd05be070a830c3b5044e0134050505f8a8e3ec282ec3cb02b602aa2fac0d30bea035282dc501012241664328364a0af152c82ac5490b95414e05e905181a603542fa8fb2a09f0dbc11585150b3941361078ff18a8206247f8504b89ea0d92824c74f0f6d411e2808e62a08b15043a75003878a400a821c41107d141060ef806ea01f00e438087030ed61bbc3bc900ea07f11842338ebd1c4a40ae1e5902aa07b02fc1f4503b805e06f26d7c3cd1b5d40e61e3851b045e3efe1b7885d1eb1037606e801b01ad23ae01c81e5200e3efc47550318762141c2829030a06f11bc2e550358cb628e632984631472172a819c04f037a00bc06a503188c6125c24986530fa540be7ec8e24a027151c1119012a05b3e34712502b82b6029a814c46b0b95409e4568e24a04b0ec4811c6590ae51fce37d86f30dc23d543f950218e02407e51e8092a03b1bcc04a4689867618c4344501b8d4a198280cc3cd1e753f861e28fe0a02f0e4c1d085769eb73d6c10150158a8e404e2d38576a0231c641c8500f86de29242988364a01b113c240500b883603e2804c6fd011d400e2809002a00f14041b25005832a0d92801c3650a361da43ba836e9f17061c7c54087810e1dda800c04d0442026a7ffc679097118d631a82e69ffb03bc07980349ff73d540534ff98e321c140534f6f87a63dba7fbc06100693fd629f874e9fe73efc1b24ff1845e080a7f7c44f0f0d3fb60c580349fd7115408c4fe98ab60e3c2414fc19f820aba7f1c71308aa3f8c08b46db8db61fea7f3c37700693f96389845502363f8e008870a9fc3146c1b7477b8f9e1dea7efc04903e201f27edc2d9040d3f6605e81289fab358c7e9c039011d3f467c28d629f2b))) (q (q (ReplayFast.packedGroup 6 0xd927b3c5f321813d8e0c4819a9b9f3d548544cbf81760aba65ec2e50c660eba65dc6390af532e67b1819a92fb3dd40cd48d3806a031c0e047fd83be0992312c6f100dd14ee27585ca816f130c21284be816b008402580b507663aec31287fd0e021c5449780b70a763af480683eb0212035405980bd204d14ee05b87fd0e021dac3128021016a0ed475f8ea5072e0e5429d8e25017a3f64095833902ba0424010804b011232ec65f80d501a60fac3dd8e63050e3cc47f682ae8f77010c28183668f53008410381892002398a29dc0b70ffa1c04497876b0e2a189407e8021016a3a941ab83b51d7e0ecc75d804b08aa045c059800302121eec06a8eb107d60f1c24283670aa61d3a05bc7fd0e0a1ee4380892f0e2a189407e8021016a3a941ab83b51d7e0ecc75d8cb9197a05147128455022e046405b88d31d7a0f2c265900d09561d3c24183ef0652188c29c853b0c821ea43fc866e91a700847528357076a3afc3dd8eb1078e3fd2456c05b11a51ff631280210ffa02bc45648d3878e029a456cebd0042012c83d805100b63ac40848fc28efb1de43be47fd915a02d431280fd014e0f1c3fe48ad816a189402d87fd8f763ac2312c021016a0ed475f8ea51ac618943b7c7010e1b1dac7c24543807a0d8c2a1806c8c4b358c02980fd004202d41cb907b1f1e029475e83cd078e08ac7608eb10c4a38940a280bd1fb204ac0ae815f0ce70084752803d076a3afc1cc8393009632ec65f8f850ee61bc4037806d03ca03ec73180d3050e0b9415786310a46168a312cd63004202d407e8f8f00a602941c483871d4a0ed475f8f850ed21c4c08c81f91c4d03f60a880fd1c49150e1f5897c85bf02f40108145079a0f1c1e58ec11d623af41ad846d1ede3f64095854f02be0b9207ec021028a053c0ac8fd908da3af205ac0fd0042012c75280b51c4a05140ffc0af013902d60348357197232f40a882df1d7a0f2c22c86731d76132c0ff87010e0a1c54497874f0e4622b408c900d02fe060405a80b70c4a0fbc15e81010e1a150c3ea41ff85be3af422c83cb06ae0084025907b001222b438c81ff072119ce01084e9815e3e4216fd0b905be3ac2192c7d51b9d0b7e1e3805b1ece3aec22a849d02a20d5c65c8cbd014e414c3808703000602d405b87150ed61d3c3bc81190c4a0d8c1b2836d06de0fbc2728f6883ff0084852853f1d7d03f675283570042012c6b1803d00a603f475e907b0e021ca43b581ff1c4a0514050820b044208947318ebf0312140c00a836705bb0fac7ea41ff9d4a358c02980fd1d7a0f2c0ac907b0e021c0c37787790e0a1c8c22c8715023222b405980b5016e0b743dc8357197232f43a7862503fe3aec26590a107de12a4205879f0a861ea20ffcd6300a603f475e907b0e021c540ac84590232043c0b180210096052c7c880a1047a07fc56b42dd807a0dbc036806f038e03ec07f876b06ae00840258cb9197a1d3c1b183650c4a13a41f585dd01aa16bc0a587511d760c74265818081fb3a94010804b197632fc07e8e25028a02f4236809d01423f640958225047a08840af8ebf1cc60b9428185c30b661704288888f1fa22c1a07ec1511ece3aec22a8ea51ac603f475883cf06ae00840448cbb197e104c16f83ff07f20b741bc8325079e0d6c4cb852120520eba16ec3eb08aa00f4218843706c61dbc16e8f7d079a12042428ec109ae18e476185a911a50c9676083cd208a3e3a16fcea51ac63d9c75d845505ba0f34760815100a600f416f80a50e021dac7c28365200e3afc27a90131cc50b7e76080fd1d62104c0a8849d00a600f4010804b197232f483787690ee61c4c3788117023201b403780b3016a0c9407d80ff03ca07843a880d91cc61ff43d28221081a07e416f8b450ce62ea425a867905ae1112837c03d1f0a41bc1b242dd88aa0544029803d197232f47c790530e021c0c05a80b70e2a1dac377811906c60d94036806f07de13dc07f81e105b93d9e436802081fb054424e8053007a0d5c0108cb9197a0f1c7c787010e061c543b586ef0ef201b41b6836f01fa21b475d845520a61d3c1b18119016e189427483ef1ecd21b6230814b10d943060da8fb2a17f12a4201837aa0df41bc75f50bd8a7e080a85dc12b205a04a285ad0b506c542e6030835b07061f9285bc3b30292027285ac7b1201942ce3b490b19eaa08bc7ac50af89de0e02856c4130a4e0e02855c497092617b431485ca8b23118420984db0702164425c433b8c620cec34150a9829e3e3a853c3390255429605790a3844a027a850d00d20f61c243d9509f8b0e1f3c383509d82a23e3a84dc1d509e2063a83fc4db09210436086907e92b3194c82b8958a01f02f40a3900ea1330f24385509787d2172a82cd0590129425647085351399424e1f5900d89964032848c14f0985423e0a3908d817a04aa834c3af025618cc172503f8dda28f47e94fd58166003c06d827f033d373e3f7864a9b5f1bdc3b68f8494cf069c01a49899f0a3afa4a2c459022d042e085894488bb06f422dc5130701111e2a0820287e7116c22e83b987e602e63cc87808043373c81f8dcf00423aec09f808f0df23df439186f30f063d5453383b9197232f44c480b91d620d6c83440b99b9e008475d83b914ce262409f808f0de63d5465d8cb9197a32fc1e3805b20ca029c83d8e2502aa) (ReplayFast.packedGroup 6 0x4621c5c38b00220e348c582db231f1c6c8c6c6e1040d462e16d813b023546261d9814922a13dfe7bf8092a30f141c28285caa30b131c1de83daa1b70e5c86d518382b22bd28c0c1571f1d45fe01e878b0f121e343b587750dde19cc1b2517d877e0f6a884c3c72211413e89491388e9b016c7aa8775209e02a21c8c53f042a0b6c1c8874d0e321b8408d800f220145ee22a8135022d45e60a084cb089e29328bbc13d012945d61ed91738f8615628b8c03d06c545be0208362a17f113c3c18f55099641ec0ac8051217d44263ba8f5500b644240538403222d45b602988ea8ac70ec41d48563093145ae02a836e8f9b04bc3e651699ec22dea804c48320121eca8b3c46d0832030c1f447e586b61f9275dc3b11d75459607287daa2c70ae4306507d80c641f28b0c4d907b9457e23083cf0971457609b88fea2b7014c1e090c7a18e01b28acc02f003a0362461c04f118607028abc3350dc91e3e3c783d69f630d6c7d846ff80a60f047c786ff2289139627281c2a12319a48485155826242928a9c42906f54546022809c901b2034142498182562604094514f82a204528a6c6f70eda452e0219006a293013c06c802f037d451e1dd8a5497430f1c8844b9d87820f5a5cbc15b1f1d2e4609e808e95ef086404a4af3891217b432e430d896a0d043434307860e0c3417d8bc286070c0c17b8af305da2bda17bc30305e20bdc5c84b8f844643d257ac0530dd601ba0b2c27704fa0592181caf5171e0c0c5cb4b95a28e2e845ca82ed1739451e8a38b9705f22e428a3c2f3060a2e3a075c03d1fe64512073c0eb01ce00d28a2c03d00d9450e0208090a2830f04054513f8f120f6289ec78907b523fe3898f55079623fa89dca3d0f160f6289cc4fb06c944de2d290f4a0cf010483340f181e200d289ac521070144ce30286030b45029602980a497d318645f4864d0f4e1fe2898c6e70b5d44be24f87daa25b0f04055512b87820f62894c8bd07b12cde2998b36a24f01044548362a24b0ea41cf91238c0a180c2cc512180a601ba88fc05321f1447602780d2997f013c06e80d504ee32fa88dcb7917d614d45f9444b883a0dd422551198a720efc385483b80a620ea88bc14f0975445637b8a3d0eda1e2c1b183d707d6131424a511387823e3a24dc05b06dd125624a83970935444651e8f552206023a887c62d05cd443602090c88c570114315510b8cd612aa884c05b06d91ec63d88484a20f120c38e87b2a20b1bec38380912207000405351018a7e081a87fc05506d943f645e8362a14b01040474e258046119c0a4812b1f1a40b424b462b876a42922bec2d7037115d62ba83990af9074e01a88d903a60aba314c6290c560eba5f8c5690a1119be196866e97db00fc27e8e2485c3188c1704be98c3219ba5bdc5d9057a0c143714b7780c20dec214807e85cf047c1734b7597d22dec5bb852f16e92fa65f685350a662fa25f6cbf10a622fb2253c3bd07aa212c25350fb9f0a389c3b683890f1a0f6287cc3c107b243de83780a8a1eb151c2bc50f38c4e0b8a4a4c44f129143c623083d3075d43be01f821d012143b6000808ea1d70efc1ec477d86b21df2874d06f1eb13d0e33c8f42a1cf3f84872cea50fd5438e11080a0a1c304fc5288fd09d77138475d50df8a6e18e42bc47dd809a1f7286ec6ef0a85429e8538fd8a1b70ea42bb50d98752124a86bc4dd1ffd4356025814b0141434e1fb83fb20ad434623690cf828a3f62866d0cb114a3f42865c039219304fc04750c79e9e0f5a7ffc3d31ffd1bae7fd86ea9fb71cd451e853f042e1d3c048844d000a3f6c09541138e6a28f429f82170e9e024c0488113000a081a82ac57d0aee18a482a50c58dba1bda861c4d521830544854c3c1204e0f5a837c7090f253f8e7f18788a05311543858788a04f1e247aa8f8e8e5f08443974fd582a2029a7e8c4d507ad1cbe29f84fd0ab23d8c39787ca8efb3f8429c877c9edb00ec83687eb1e9f1bc43c946738ce60dba760c03f041e262275fca3d1d7b1e2c3f548c7841e231a75dc65909213ac63df812c9d4b1de43c64e6389821e441ec4e258ab23d3c0484d63807226263f5889b914a02423d4c4550e9d19ce2988f6c88f30f2c0ac80aa81fb0d5c44d40b588da059a010c0fd1ac6008423c8e63015e008407e8d63008a02d40978f991f22026c1cb83b51d4a3aec1058ebf008604d429f85031c4a0d9405e877102561b8416c87a888f303f46b180b5025e008416ec0af200103f616e80b5025e008407e83b31d760e5c09a8e251fb202f40958339029e012c1ca808900a626243b484791eaa061c7c780a5006a0f3411580630ce63b024c4c02101fa3a941da898888f3014c01080fd076a3afc29f80b5025e0ecc75d8397026a38947ec80bd02560ce416c87710ed21b847aa820920f608ac1178ebd1d82057433942dd9d62008407e83b51d7e14fc02a80b5025e0ecc75d8397026a38947ec814f017a012c752803d078e0b747c784790e023f0e3b5836285bf151c2cf42dd86ae1d3c38586ed0ed2150a07ecea5007a0d5c05a812f0042014c02580fd0142082c11282211d7e398c28181891f86389416f8f8f0e021ca43b5801505ba1eea7e1c021016a04bc02580a1044a3afc29f8ea500a60d5c09a8ebb10da3af47bac3cb08b241ec3848786913f00f41e38f8f113e)) (q (ReplayFast.packedGroup 6 0x186c76583b3111a186c76583b31d5e0f041eb878b0ed645c41f584e71c5e0ee443644e78766052c05e846720e6433a1dcceaf07820f5c30d878b0ed645c401e83650bba1e243c183571996333422c81530e9e12a425584e707be18841dc461b89aa0f0430d812f1d5e00f41eb878b0ed63e148038ed320c239b230dceaf007a0f743c58789125e1dac1b284f51172232a192c4830e16154c273861b0649232e757803d06ae3e148038ed31cda0ed41139061028a38bc22a870b090614dc65d48b99d5e00f41b284f5070e0efc2418ed50c723e148038ed31cda0ed42a382270af52236267886d90da3b4242cd1730fd51cbe01d872e9067024483186f290531e2c89547fd84561ff21e1c359089e0f0c3854797896a0b8a397c1e50e5d1e3e26783dc8ec712041de8f7d0f1d1d861e590be8ebf079401d91968c6b0f048138fd0824b049431a475392fa0d92388c1590796132c22791988dd302f409646af8796029a312c6250ee5168622790988b3716841d0859a8c9b0ed4050464b817a049a2cbc35b00ca3fb220ac4150975164e2c98597075d10860458089065327ec52242e186121554325416982d228b43cb82e113361b0451242e182d228b4170808b1f4225d4176895505e2223406488591f7a022c0b48a2d05c23e844ba82f123ae2232170c2e1133619343af87f50ec61f8c0458169145a3e844ba831d0f2e1a2c8ea84e1140e0ca451886a514520afc30685d307fa276a194c7970d1646fc24e84a31f5222e2170c169145a1e5c3558a31106625d419484210fce1fe445c875302a20b82326c08b02d228b47d089750f2e1a2c18e834d05760afc4778a291f9a2892210c169145a1e5c34586c30d561f9c5038a3111720ca48dd41698f2e05a4210899b0d6a2892210c421140e19340be88588c9b10845038169011605d44f588b8884305a43888975063a0bcc3cb868b0d5e1d842108a290ec6173c3f1860c88431e5c3b0868b069905a6518816913360c8c3cb868b0c9a1ba42108761069a1e5c34587630fc628943628a290b9e18323b0c2bf057a28a422088588dd30c24374891488431e5c0b486390da2281c4cd8a310c321a2c210828d057a216421d842f13b627bc7a4912f0f3a1fba374c30523662552210c79702d218e43688a071462266c191868b0842276c3b0834d02ea1ba23b0ca3102d2266c19186190f2e1a2c3af87610fea1e9c8e48f4909461ba617988b9119625d2210c3ab0746108421d86e88c9b05a41d583a30c9a173c2ec8a2913b6108421d84330dd312e4374464d91de1934446863912661e5a326c16913360aec4148a2914620c8c30c87970d160c2c1a687610f4e1934512847f0d8a281a499c3ab0736022c044814d09c22632414ca3102d2266c19186390f2e1a2c04580890c12183436887e909c21d941a6830b029a22320b4c82902d224ca414c247105105a65188a25065a18643cb868b01161b2c3638a071452173c12d88ef058618343ef87f50ce21274251849f117227bc19a80f502d11e5e8ec80df23c225d48f18a31144a1e5c49982512399478e8ec8139145a037c3488a2504b6266a8f0c139145a1c444b18a310d22266a8efc72d23bb1bec04851db8876034a8ecd1d9122a20a412b8a24a3b3082c1d6839b011647642bd91db126607e47d08974a3b747641cd83ad041615dc1258828a3b302248ec8e0f04263b4a8ecc089042e08546ec51d7891a47560458089029a22341788a44a3a7175414051d1858e473e2f78fb2a39b07e448a51638baa458a8e5c1f10379472634891c78c3219c28e2c3c1107720ec7e942059f0e1c4c1028201071e003c08d4083879a020c7f84fe5879a3f928e1c653230d470686280908fcf022c0b183ab07461f9c36186ab097146fe3118670a07f00e4029903f00dd2e3e2d38b8ea37b13d483351bb8c46128c33851b9866a0d4a374cfa90dd146de16685e91f651d361e3874ca36b0eb41cd82230af146ce1d6839b01120b240d482291f6609442f985ef0ae546c63e1855a904b209c41280349043011c41051af8bca0ad28ccd199095146b63f591090f1146ae09f8092a1d343a43f551a9882e148c15751a7828a3e625cbc3cb172d46862e5899706be43c289fcf55227d467e1d385a2a3270ecc436515f8a5e2a2a7f2d19f01513bf6209915e94c7016c7f04a5f9dce0f041ec91a11bc6297c6bb87891eaa464a52fceab235246846f18ee714be05140a58e391dde11543e484d50f161e2449784830c8a3bf42d48efb077e0b6c2a08fe494bf46846f180af1d5646a477391a704aa08fc5318a5f06923bf411785a91df5462e22a918a935726ac2414a698a1a29a28d3c04b234d46a68d08de3025e3b9c02591a704ae3e4475581411ddd469e04d912b0782469a8d0cee707820f643c58789147a3d5477383c1235646a4777813f2341469e3c48f55234d46ae000808f027a3aaa8d4d07b014e3bd40a7815108c238e40a38fd880af015c0aa80a68dd71bac03651a7815e35dc8c9c0531f1e41ec0a7815123263bd44898e38a343468404951a58912036a8d1cde32343084c75549b7802e26da8cfc7070f9e1622836c03b20d91f462c3873d0fa14676030837ca33713ac29251998f7a1c2405351978782014c1ec8f4f00dd464e0a89192a32b0e4c04f5193828a38e28c8c45502a2) (ReplayFast.packedGroup 6 0x4d482942e18bae0b82041c22f010531fe1e59182860f0ecc71242f7860e0bda63dc3bb1fa12dde1c18b7697db08745f64c2b8086400a611c3cf215916461e78590871704d48c8401380260e2a60fc06320152e4615c91d2945b0c8c8e4449b878e126a4f5c3d12269103e234840e93b70ecc86a4869874215e236ec365063322f489543138a82081a0ced05d1ea60472051ca3107b100560ce89db002a27ac1d880a300820d5c13a82730426024437d86f30dc21b6436e8a2d00a614dc01b8c1f063230aa0cec01500820c4c1058223033a276c8ee801501461cb43708869006e28b62a086dc90d30ec42a38a2d18f6326c18cc08b08ce3ec20cec19d194a324c516431386260ec400a8869008209c4139826f0426024437d86e10eb208041178037171e18e409e8318946322f41b248698626276c1d8801501460104138827310d2326c63d808b08ce084c82f8091006e1bec2a0918c93b70054020835704ea09cc02d89da862700540ce804104e209cc1378869194a07c410980910df61b843ac86dd0402150411580370b4e098c1a1813d062521a6280886893d70674020835704ea09cc61a805313b71b643798b90933708bc0ac808290d3010410c886901211b7613882730426081a00ac0a3033a01046608c7f0762022c23380150416088c64b86dd196a417c01b89db20991b7600a820b04e601041ab8275133500560ce8cc1014631fc233808b076201041ab827504e209cc00a8cb520be00dc2a0822f04121cdc36e80531846046e0a39076802b0d5c13a827300b6046c00a85a70eee32ba08dc3b106ae09d4139805b0dba1cdc4f584f5023527ae13882730aee405429b8a31006d046e1ab827504e6016c36c876906c9028e098835704ea09c413989eb214a1bec37986e10e26045408d80a3071e0822657cfe1006d327e3709100992701048ef48698df61cb44344c2f86ca22f48754a7788ee155a425c44f0951160622784c70b02461442584aa946308bc1044a2d808209cc13785010432067a514c5f30a1106760ce8a25827e42944aaca3d12a9067609f8a2500820d5c4f590a500a2014c37d8c2f0e5a067464f810921050676139826f0a0206740ef8fac944b04fc1ab8a2513d642940298a3d12aa30ba512ca25221a28f43c587c9070633ba512c35700b627ae13a8273008243148524245848a16623e6c049239500de68a803718ea1f343798ce5214a04f466447cd99ca1f34691803718ea09d4139835700821b640298c4113d628940988c92944b04bc83b49eb806e31d4020827504e60d5c36c80531882011c3e68d2313d6403c64949eb8e2609d4138914e8f9b1f3401b8c7513d600dc63a8ce500820d5c13a8273144a1b64379910c944b014402d80531a0231040f88a0787063eb24f7c4d307b527ae1078cae8f9b00dc63a8829147a1f32434c27304de00fc0cf47cd812201046724733a2de1f34852438d86ae21a201bcd15071a27ac00080370e66026c67280af007a3102399c3c10e6527ae1c689eb00a6310431580af008a349c04f809b0766348c0978271028a332464984d50c8e1154883919093d70f041c6827504e6012c39980a10766339469183570db224de3c48fd08e6709d4097814b028a348c8298c92871b1ccc6208053071a31d41108225195e1cbc693438d8416243c01c820b04ea09c413986fb0de61b8436c838d040d248e0a389228e67082c138827313d631d43998d23199227bc65782231a4e44043708d150df60f040499105126e04bc0a78923192527be4f58c75041600fc8ee89eb18ea00fc105827304de1cb40cf850119c9276e37091dc8e6727ac63a8733195e04fc4f74733841609c413982231992349c880873313b527be4f58c75041609c4139803f012a1bec51e86e10f16081c1c48fd11a2927ae105827104e609bc31582211a4e32bc88084fd0e6e1cac0cf804319c9276e138826f0286191c18c499b80b647024a6c055228924ce1dd916a922b118483f41ff83fe3b0a1dcc0491eb90c967e888a5235507fe1928ecb22561e2c0ff8dd9147a44347574325877235b40238eaf064a3b4c0ff8dd911df0104895878b147a20743b5809111de0d92192c3250f1628f475781ff1bb20ee46b68041011e04bc09890811c5d0c9648a912b076207fc6ec878b1d5e1dac51e804101220d9410584f5202907fe761899b077235b40ff83bb126507fe4a681ff1f223b2a0ffc3d90f161e243b5892f09aa3abc0ff8e2f08aa04d424084830bb2332c666835707da0c941b280010006414a4cdcec303fe38bc0a883b91ada253453b81ff0782266c4be8eb8933742e40b1497d80b644fc053494d877202bc6b641ff828a0ee46b680450042253476583b303fd25d61e783ae929b0ee46b6894d0c563b4a4aac3c112a925361e0894d12ab1e2c7e8494d8a7e0ee46b683c1103a1dac16e8e6d04223abc1ab85030f763dac3a7493387063ae2477c5551f55232e062803487733abc01e83b91bb20084465836520ce1da4097813f02623d547658e2f08ce3f640a79112919723bc4654915a1d63b52477ceaf0772376402984f5007a1e2c3c68a3d0ed61bbc047809122e24514037812f041606541f580fb03be40cc73648cba256008245cc05320f52236227848290db051c2a1462186ba253230dc03d042e36bc04843b99d86)))) (q (q (q (ReplayFast.packedGroup 6 0x21b427a86ef0de61dd43898f55224e0fac027920301623d4c44d8d8b1a1e344c6868f1b1e4e014c52080b3229241ec1608e4d05123c8478191670de921b644d80208a8701047a680910dee1db4377804f0a86462c930889b10d940b68018923205a4452930c04101221bcc3898f550df61b8416d838724b242746c5518b913648e2436cd8b1c9a014c43645439ad2492401040b3821e462c0a680b30012150a92fd0771f61497605a812aa0b7010482d804111363a32414ca3d1051496e92c8d8b22da3a3292cc041113539a61098e689857016c615525787ee0fa28bdc461106d41de0f781eb055d29567a6804114aa41dc0478a3d0f1644ac9044a5b94b614c45355077842604bc92d813120ee38aa52ad25714aa4822400c151100245ea92bcf4d24ae496292dc13d027e3b1a92cc13d1ad1495e913923894ab0f0452a525583aa0e02913c041244d494e27a83eb0ac549461dd83d683a7074c0eb82aea49f084c0ff5071852e41c28dec3b10aea3b548de8496a413084c01051d582a24822160c04122420b0402983c7174245ac4568f590bfe038c0e3832b052241ec8ea5071852a08da200c3b1080212643299070870f0e1c1c489d2a4970b6437449498c8a252219cc3b12006248c19c924aa49b0574157524b85ca1efc2a58572a407150490151d9a0ca47644565249808248a2243c645090d46f609791bc9cd3083c7344ff3a24213d47f9524782a245ea68acd1506c949161e08041243e0f5c921c16f02f21baa3fec7690ee63d5437891210ffa27da885c3cd08b2056c88552339eaa48ca920c1f1140f01845035047808e02048238084a47f48d4132826b06663e5c37251cd8a2a4732134c2af246209a491ec3370b3d48ee1148264a47304f40105237a36e0362918c2332461480e0209202a46b09dc13d81b8a467248c0a788aca46308d4157522f827a04fc6b2522d82a2488a820c923200640b4820486d817a21b2163c277058d48ae26f8ffea453024451e878b0de63d541e08a411f1e05cc5ce5227a43e44aa912c7f50ce1488e16d9101001e0452910c4f5136d487e1e0878b0f121e3451e8f550dde3f4c7c7816b20d5487628191dca4370f2c385521985ae06fa90bc5390aad1bae02986eaa42b180c2cd5213878244ac83780aaa4230a1c83e4a41921e2904835520f8c02180c36a489b8782226a906c217121d46a61e886d70da6184c33d907d06f646a41be520b8a72389a904c2db1fd5481e1e0904ea40b14fc07e5203879a480611787f38fe6024287ed0fd07b13f0e1f58fc2a3ff08d433d859a8e6728f43b587328fa70fec3e949f38c8227ca432c0410922125c1f5812f10c941060a39040911b132c446420585b608128fec5391f050fce22a83f2a3f70c740e151f988ee0fca085c04f021547de1af818d00692cc629a8b30a3eb119c09651f38a8a1c2a8f8c5eb0a2143ee10b90fa8b2b104c1c0859509710b1e16382ae8227044c3c551ef8082413a8bfc04122fd47b61ff828901b147ae1f59170a053150481451739ef6140c10d9172a3d30a1c06e47c38f860f528b9c64722e504ee323813b090519ce02a803d0ce5479e1ab8ff4a3cb1aac7d251e38bde12528f0c7c30abd477e0f28f62a3bb0d943e2855ca3b339348ebc14f124547563d191649ed30fbc1f68f68a3770cdc343514980da01bc07d81df229144a61fc91ba8f0344a47bd445f88be1e028e9c44f1fe94736115859aa343194432b91a0a3971da47c251c9807a413a174c63305d147062918380a37f04cc16d8dd8a37702fc2075191a3221bb28c6c35b231946ce10589daa333464c6cc40b987be02e440c51918ed6452a7f4c1411fd146362c890f0a11b05148465183807a45fe1dd904ea0ff0f7c0e15049a2fe1faa1c8c4590721041e083907e8953116482484a8a2e71dc4260855ea29f1cd485e514584ee09ec0df513584fa09dc06c511389f6289a3a5c6790e95441e29a8ad2a20b14cc56750d584ee09ec2dc85c90a1206fa862c047020602ec06a50ad8fd6426645e914aa11f0b64104508181d20aba83fc287223940ee22a902683e701240f9903aa0e700bc0dc50638a0620aa3adc75b0f953e361fe84e6818303a40608f8ca0a70f0c3d59178a083119c24c503b850e06e281bc4c10ab912a60a984590951409e0998390a01f02f40a280d48dd311b4374500d828a192a805c13d0301400e233908e9fdb135c7dec3490301299e0db8a669f63006c81d4fab84ee09ec0e04f6b83de0a1c0dd4f6580a241044db4f5d8dd205327a9c35b070a208a76ac397075215e22b1c3b10aea158c2bd4865812a21941b14ed388aa113c6a54ed18082226e44d83d8888f06242234ecb827e4032761c3b10ae60ea42484869872621a275cc05522fd3abe518878e9cdb11643854e2f889e150484c4e2588aa113c7254dd988b2054c08c4daf84fa09e409540ef81de03a488e48f3899e23ca6b6c471206d349e1df8fd09a470d8c68ac8bd07b9229e453808e9a03007c01981b887430e4c1d0857a99df0cc43df4ccd8be63eca665c5b30b82143a664c60701ea0aba660c2c7237132ee2808c2e996b099413382cf03ed0f261e48f648e6f17ac287472b8e6e1cac0cf4caf808228c43f54ca58f1628f48864c9b86ca22f48c24c97827e419a2c0c3890b011d4e02187529927) (ReplayFast.packedGroup 6 0x323c6108c25842e31ba090cc4709020f042e4829f053a0a8405a812f184a1bcc51e8f550f16312410b8c6f185a31f40288c8102ce04843e48c370826308c26d8fff22c23112640cc591fa230da63ec27904fa49da637c0392451312661f8053238a41ec0a78c48984b04bc7e98093187e087c612491b991e43bc63e8fc90416246c6404c5984f209f48fa4c4984f209f464792751a49311e2408c47189231646474c499892320c62cc08b24f5312613d827718923164281927b0032022c63e81f1037d31660b4927a989317242dc8508988f33f47a68cd0890317242dc8481188e02246248c6f191602bc0228ff719863164028805b11b233f464e851120c6334262cc089008a3fdc7aa83c104f209f4053907b029e3164642927519ed31661e08f55014e053c83d8cc306b232646478c590f161dac63e8f7b1905330e1108fc8993309e413e812d089a11b4385853f1a49322e6378f55189212041e08c8b186e014c9438f8e991712046238c49191605142408c99188d322e05a8c8b193330848f58c8298df312462384810f1231bc05a87c9191531be3e4928498cf051405a4c59811201147fb8c8b18f63212624c165188f120413c8c4718de400c04583c118ce32641e088ad1f1e316493d8c1a89030f04624848118ce31466d78a75878224da240c29d0542043c0b0848094e701147fb4481811205441e085c50b7209ec13c827704fa12040578045101629d4539803500a2029c7aa87890f9219946288cc2890305441e0804b198e30dc26a813508aa36bc38f87ab02fe120407d83eb2269331e0a883c1196f44fc7c74c999eaa24da628c2f9150131260b2829d0542043c0b0815104f2314493c82db016229d256cc78922f9211e14e82a124fe31240878161108e32dc93c8151021e09e463381351932053456c4cb7908e054414e82a1021e058413c80b114ea326616d8c50908f04c414e82a1021e05841e08151244e211c10580930de63d5438988ff115a029c004811505b6331c85c8cb6908f3f240a883c1026209e464c86f31eaa1c4c05580a7045601440048847022a07e445192709933023c049803f04263262913c13102a2471414e82a1021e058413c80b114ea0b6c6124daf9eaa1c4c4004c49a4fe3122637c14f04f209f46238159025a11b463740b5853a0a8413c827d024e02d46d74ca78426480a62bc2231f91312613c8c572006320c13c9003053a0a7c1508293189249e49138c2098af49146538c5719be0f043e4813f0f161e2451e8f55011e000467080a6994f09e41e08ca71836311c633808b0f9249ec3c48c591eaa016c83d80a718de053c3744ca78082289461b92811f92329c107889aa503082c44d5245a48a337c1e082790c6a43349405245807a4a0c63392451052023a941c279144a18d4940cc47029e05643748c6ea4ff0894315927f25064a02943d07b029e3482941d1eb0096193494189db250b05146455283a3d6012c01e829d04f60a8413c8277021e05844ed8cc30782054416d8af51686077c10681b9194d47ae26a803d0f92456c025878b01f61dac8f59134a5030f044ed8c370f921e2c3c4804b0e2a3d543268801028a308293fc62b044a309c670863513b6337a670c27904fa053c0a88159190649d46705277a0f6029c93b8c3c9a4309e413e8c8b24ea34827e4c1f11f9133ae2e4829f098a136467584131ffe308a93ec3b120bd3f8e1dd8c7b026a3f8a009c21500253fde13d827d06b63fda93dc35b04f609f40238ff6a4f30ff49395277829e49d6236812c82cb012c0a58164a4e7011c0849134a4e3011c46c526f81aa0b2c06d526d8a5e155a935c1311c4149a638f817e89df13bc29352679e3e132c7925257877e4722208c41124ad456636f9158a4cb19141a486a2a02302f40a6495988c20ec41fe9129122a196c4ac4dd988b240446ec52578186495a931c5ab24c53b0e2d584e10cb20ec476190d30ae5498e32c85749fc301547f0526185b204b2851c3b521450c4e1068312a4b70ed4112804b013d0c4e16d8312a4b3115409a89f28efb115402a83c50ef9494e3209216a46b003c10446db9c5e1eac4464347868e1b6a911d235044643528f9c51b088d45d6108853f09fa45d2009c4550026409a57bc03f15ed1f4626c83da888f15043e88446a3b3084410b8dbaa317241c0cb89168627062418951498426083c72f512788ee0d8282dc215244540b63b381149893312462382ae8e6f0d7c1ca83a70af21cdc2bb4fc9809248d2734c20d1b9932ee0218cba97630e3c2554baf8f121e3a5b1cbaf16c614cc5d84d1181d241423a4c5b70e913436303844499ff083c6564cfb808228f43b5808f06ca0d8c0979252994b329463d4bf387fa3aea479c4d511e5295626b8f18948316ec7e448e3842e39a2436cbf317de14cc5bc454387fa410208cc1150232003c1c7820687e702cc52a804101221bdc3b6836509ee1bcc3ba8f55224e3d341ab83f320b607c450392591a2234347818f1b078e016c5d0805720f63da422991f287e7011c02080910dee1db41b284ff09ee28f43c586f30e263d5489383eb1e9a416c0f885430212261450383f30fd647621f9ceb719fe33ec721815107e6238a2a1c041025e48e416083c120590b06098813d1c5502ce0468a551e9a496c2a183b70082024437b876d06ca)) (q (ReplayFast.packedGroup 6 0x3e8e0c58fa29197299c66641cf819a232a0e5c1cf039541263f58ea51741401601c921e9fef00046ea4471872e11c2489c3cb12253f8e7aa870b014e113488b4da78e1222e267bc05b21cd314e02d9038906701044194477878e2e8467e840307523ffa22fc05b078e33da089c3d30e9a1e243f540078042117c6e5912b0f16044c05e800688bf00847a68fe30a7e314c62784fb07760d6402d83d91b4e37543c58789021e20743b58ff50eea155c1b0847707c2126c2ec861d0a32117a7f1cea31e9a3732164c1a90591072e0e580348c5f18bc3404e2f86ae38ba4d3c063134d369e6d38dcd1fb70f044bec15112f9044e7a68ea31c420f04895835902253efe1cc90d88ecf0b6c8df81890ece44021e2c22f07891df605984fd1cca384c7358d530efa3982767ce5f05b638522e3c5c70b8211ca606c03b23bd24f629f81890aba24f41034b85808648725c1cc0d170614bc5c24c0d8a6a14cc60644719f3e0b9405e84711ad13b360ad8af49d971cf43d94cbd88da433c846815f197931461e08c509d8f26ac3e44ec5915a41bc92840878072021c24d4eb78b3e16640ec85289d6b1dac86e4eab8f124612754c3cb027e244a715c1311c55399e6ea8001209d2b6688c8ad89c5723fc3799154991f016c6ea4c8588da20da5e1c055191d2eb61088ff08e6701b439986ec95ef453457b43fb87f624525d4d19122410b2616491ce839b07346424ba7866a059a5a3c30f05fa2f0a5a2cb45174e2d1c2528bac968b2ea45a2849f16952ea625084a317512f1e177830906022f1a714c0b311c608446dc4dd5a0f641bc3c74daf809e47b23fec5050ff911be05e90a6850b1784142441188de1042687c0b51a1d35a6045906891a7013c4694d67875242aa059c0b3004125464a890a4816702cc7554913a17e1c4437990ec90033d5415b40b39002244c0598dd499ff08bc8a04913922638ac4008d6919fe4302489c91319ff133c26a872f23263b1a489c145173a1e247aa88011ad2014c854907b029e244c39748019b5e3adc02d8cff0e5e0f047148ec7144a1f246ea878b0f121c547aa88011acd38a68c9811b1baa38ac6e9c04120c936be67f90b90e5d359e71580a71a4b02f40a2846d1a43053c0944cff8f1e1e247aa83f31baa02bc0ac907b115a014475b88218706208267ec05b0cf20f4c67bc59f0b3208ac28a8fbe99d70f2c7aa870b001a41ea397cea900421cbc6e98ceb144a3b12675c0210e5e374c895878b0ed601041b284f519d63b3c1e0904f1d9a226c10583b1202933ae010872f1ba60efc1ec878b147a1dac75483f3221a42948b78ec502620fac1d890411c51331e0a2809a8ce71e2c33987888e5f331c3978045004202bc31582dd0fba3b341c983b30a7e3b1426a81451c52058c0a88a791fc62ddc75a4cc79cce00847548cb9878232b684c83d88ffb0634279c52109e51cbe39780b11ace1ff476682250042012c326814513b638a48618ec48ffb00841e08ea9004247246b3472f9ace1cbc75487fd1d9a0084637c3c123911ff601083c107620ed476290cd1ba51cbe7548d670e5e31bc1058021007a0f0489f90191d9e169c80a87fd2095327601e86ef0eda40148904c6f9ace32746e98c6f0041327692d872e984b00ec65c91208e5f3b340108d670e5e399c3ee8c251ba51cbe3978d66993306d406c4c8f8776431a645c2270aed1dee10b92008d0713ec29c8357103a1dac3a79127242d163e1e0904f000243e22c3c85d17410f16531877b0a3614e41e28586867f163c19f8682803b009400e8080990b0cf46644c8180b6376a63ecc5914be13f46dd4c5989f614046e24c4988ce051c2494b0f9d9604fc85087b300021bf486449a38cb2268a4bac46d01160d6c4ba4b0d9ea20822585cccb0ae519ce38a8f55100114ee234846b07520f4c33c85a5226e15dc2cc86550a7513c601e867306c90c0e0ea84f10a510ade0a888ac850b0adc14242f786060bdc5878b0b05de2c32587c30105ea2c3a279c54909e5311e8a78700988b01541dd904897ef0ec432c913696a72f945a984a317ed30fe1dd90cc93a7013487146af80a61aba39ec71d0e7a274a61ec0b519ad30b601f889a984343944994aad8f8200147c39100800f28f41e082171e7a024c003812f1fb52a861e089f681bb0ff406e4a998446143a539c3d312e1267e13d8277009a089c0dc49898a8e0ec4878491b8dde1cea46cc99f030122fe0209067012204bc88a48a380822622423c27904ee202654c8aa105f22ab2240c2f9220102d642380b48243022453940b5890202d40a88131238a20244518121214a309a451c20b1f92228c10b8cac9147087467f48a18f1644443c44809890202d4098809302420f040a886f31eaa029c028829d0542043c0b0804704f609f4450880904ae22fc46080349013202c40488d89143228c45088d8824302d40a8848102621bcc38983c11eaa029c0048117089a01444568a3d0f1623fc8e28c2d187a0f041eb83f319d502d6240812100b630fc05a8c6f188a308205acc3f0242016c24083c1016a1bcc7aa8c47014d02d648d8093025e02d2623c48107e63382622c3c1016a04bc04986f3147a3d543c580a720f6053c62c8fd11a4130fe240820b186e085c61f8fc919fd30de1e08039243e20a41eb92431fa504862408c470242) (ReplayFast.packedGroup 6 0x642f98377039d0dce1b981ce86ef13ac37285ab0a110dce55c83370d6a1b9217dcae50a662c720dbc073003217cc0628123039e01d403d80cf04ee1b2c37282a705460cdc0db843f021210a417d84eb0a0a0dcc2d683d100cd0bee28485610ace169c29382fb073e0dce1bc806685f70fa431b85ca836f1b2c372833705460a9c2f980c500e606dc0918277087e10a417d91f714ce0e941d38621102218da17dc3a313860dec2954019824601cc09281cf04aa01d403d8019019e09dc4db80cd019206f4800818b04922b3417d843f16ea0c0c28983d122a50bee55e8aa70d26188c17d8ae7160e2c9416185330ba6183459787df0a261fd42bf866e85f709541b981ff05f62a421b9cf970d82125456e42498c060cdc16341cf824a01cc03d8265003206d456341ad86b614a2092c07500f60924092910515110496199860503b20b1a03ac07504922b4a03ac123155201d40928a9282d327ec0b0412583f22a5203ac07b003201cc0d281b504aa05a4515911b08e204940e7807506ee019a03dc07304b206bc12d8ac7003300640918073034207ac0d681f104b2096c06280c900f62acc21f847f13f605841b9447f866a0dce1b98a6f158205bc53f437386b614bc4178fe7159d09a61e8859f0752410c4cb407b85960314120825b04ee0e1403d8f411832218419b835f0a9a167c1d18a1880f71f645f7401980e6006403d826909ea094c123825f00ee26dc23883ad0c0a03240e781250606144c1638373066e167c058839913a509a603d801909ea01cc13481a504aa11c41d681cf00ea0ddc1c243ad95fa290a134c073009e01ec21f807309ea06f40c5807b0032048c13491570dca0a9c19b8333247e032427a89b71f6247dc0de80cf04ee400409383ad08fe478c2b143ad8a2610b42d384bd075a18cc2da8b4510e613ec0598895826636ca439ca5f0efb08546e54633897a0b043198217168918ce09e872e875b12f456d872f0b6a0fcc77c83ad1c6d16d66f084fb1c0d158e23f8f891f7e118c24983b10b4616b223fc32914b50eb616d8b1284d313d40398123019e09dc7cb860508e203242d586c12002125456e8a5d162a31546598f4d016501ee27a911b04be01ea0e5c1cb15c62bbc17e8ae0839712f45058b4506220bec5b7407b956a14d4541401989ea01cc00c802b019201ec0de825304460954238860501920eb41d5839b074601cc06782cb04ee0a24210849309321b0c372865f05461704134852680e7033c1658ccd236e4744064807307360eac0b484990396033c8e88073073603241d5849904b2108440241cb884201ee44a853510e501ce1658fb30b6a16c406480cd23a246dc666812304ee072c1638f97066e11fc105807300f614a4293835b2136073c1bb911b04be169c04d8e2911c631f43be407b88e2097c03d856317a62cbc6078c1118260bec34681fe8ac72bfc564407b962a07fc03d853122bd01ee5688535170e1a345c4407385963ecc2da91b7199a096c12c81f700e601ec5f587d9156111fe165847f04b609340fb807b174501ce16581f700e614a41ad863288ff03240628335024e0b2c7d985b5019a47448db8ccd019e11fc294835b0ac6446c1bb8633a136073a2b1c35b04be095484d81cf06ee2a3223fc47104be095404d8b6308fe297431980b30ac6291252ecb030a5e2c02319c4fd1b72384c0988a5c83970b2c7d985b50b62032406280cd23a246dc6668123019e09dc151863303960494238825f04aa026c58b8b1915f62d8a58cce29162a1df258bcb1708e12bee238825515f611fe58c852f0a6a11fa58ccbb516060bfc5cd4afb84aa1b9436585ab092a02cc27e8e651b7204fc57d4b178b561b92576cb390a622bb2589cb13162e1a4c58c4b15962a0bf41888ae30a6a2c5a58acb1505f62bbc29a8b3e962b2f5c2988b6e8efb1df418882fb17a92bfe2998a8493f74974093477d966a2c5417e8afe824b0754092463385460e741ca83a5074e1264095863304b60964120824d1e8207b42b9859d1f321df44bb8917111e0bec714477d86b61df44fd88068c6700cc013863303ba0924238463386b60a8c0ec85250c6616a43724633874e0e542b9863304a602845218afd12ee245c51782fd1c512bf629a88f88c673e6491d412385960cc40918afd1f6511c65c18b8b182908ee165827706b641f40e7412583b6073a091c331059609dc7d186e5019211c409287bf12520b942dd85b30b82290483b823b02463cc40ed86332095258e32380068c6718cc12a85ab0a123d7a23fcae916ca0c445c3447d88fa2ac42998b21177a2fec5f18be7174a2fe423f832d0b0617644b1447d95162a1c5b48b7315ca2df45bf8b6116e20cb42c1847d0b9e258e1888be88c67137c366842f088612e41c989d3016209940da8beb16f214c45f741238476258c165833105ca290406484711f3e048c066859704ee16ec83b86330b8224a43728fa3039e07741ce8b270b3e1492593c2550b52466c7af423b85960cc41728a410b6609dc2dd90770c6617043df8fa312c608ec0eb82491ebe073c1ca85790a112b7656e8c6b0282315256ec13f027a3312238c33108e23f647cf4471873e0e942384adb95b62b7459384a516592b7625184a116512b6e56e8adb093e2b7a57ec5b305c92bee57e8b0508f62bea825c33102cd))) (q (q (ReplayFast.packedGroup 6 0x848e48e5e867b0cf484042818bb60c1414043f587be0fd2325c46b097118ce08f885481e303dc078410181c604022e4c62f0e8215e22b1c3bf13dd111e0fb8279027e04c466f9003190510be54c8572846f13d41b341f78ac6343c21780b50c96317c11281f7009a18ca0fbc5631a1e02d43258c5f044a0ed421781210b9216e414f829d052609e4650850f03ee0794280901516da111c11b81f916d5192e2178563016a343c8b68ca10446013c319c03d24463eac0ef8ff28c47079463f442f824210ba2e1cf55117116fe29c83cd0f0d158e05a8021016a15442b185bf0b6a32822dfc5c90b72013411085091f5516d610a85268ac7048405a8c310c36317a293c1890a0614fc7bd8b851eee1dc417c8c9e8243158c09042a1841e480a090c29d024215fc14f8237187a09ec2e485b90a1e02d4650822f0a022f020b2c22f007e083c3f94121987a16d409080b51a1e345c3158c570a8e317c6508189041e42e465083d304f617242dc829f0526143c29485010b321d4c33c81df04da11c2090c3570b6a02d41508c5f02420f1c633816500410a8605a827904fa010479e86f31eaa0a84236812d029e22b485c8cf0854302d414e82a102c2321c0a885268b6b02d42da8d0a8243317c0908cf08b6b0a8414e8167016a30f40ac85278a4e158e62b81f100924352293c27b0b9216e4650850f0a022d62289cf55213911fe26f88de82cb321c81d81651a0d111e5b3827b888e09ec05a8ca1041a008213dc47f0a26343c223820b1f9217242dc827b04ee142461381c11e9a013460d4513816a111c1058cd71a1e17242dc827b04ee186c2848c5f009a070223fc44704163f242d380b51862335c68b84658a820f341179019213e00f480c87010e061dac377852706c9111e2da80b50ac60f342238c5f0242330c6788ca1045e47ca223c0b50b6a158c117847f1942413437086fb088e43bc6874447816a158c11783cd0b6a11fc65084470a2a0a74232829f046e16e414985ab04da146c289838319e111fe2a08c5703e2343c23f84f5004215643e087cb1f0e1bf4101800522ed16d62b180b50b6a317c9018cd68b6b02d466b84650b7e17242dc829f052616d413686230322143c0fb85c3044a14045b145c38b6a170a311c5b50c46170e2e18d0e8c4732847c9825d133d170e23285510b5916d62b185ab1862482c687456388ca158605a8d168a9b132c42545278a624482289cbbb171a2ef42b5852f1771142e28d89c488ff01248a244658b4e343c23280b5186214fc7138cd688cb02d42d38d0f0b920a7c23f81210a5216e414980af0b52330c136850b194213f45628a91159209442998464896f02d467844959ea2450223fc47f0b4e124c68780b51862186c66b447f8b4e11fc249c0b518bd11fe687853f0b7216a468785c5016a34745f68ca11f92095412b865f00420d24423447d8a5e20d2232ca8b150e14bc542442f816a30c2216ca9f05da2aaa214c4b7068203d417185c3083903ae02980ea86cf0104454836688430cdc17143ab9d1e083c6fd4379872e0e4c19a833709850dde0a888a086e70eac1d28034865f22c427142fb877a32b2163c4a3065e471a160c885110e00d2134c26915da2cca134c26915ce14bc57442698a6614d4597423b873a467a092c125016507b60f68141016507b605981331ca9075e505872e839f0ccc0eb82c6839701941e891c08317062c0de41b7872a0e94249412585822252091c3cd0a721dea066c9b3004103160f6904680eb180430186cc80e701cc51080b280e719143218eee8033048c067807300320b5c221844101920d3c36386bd092a031403a9001163e27ec194407b8842224203ac01905ae0d3c0918443085e110406486c70d7a1ac40678495018a094c09289fb097a01ec03a8b2316220bf457c407b96a61cba03ac9bf17ca050409984cf1ca500660e5801904be01ec039828906f201dc1c280cd039e006403d825f0192033c0398253048e072c144837904d206dc21080c508e214244bc85bd034e10b421f812304ee165c11d807504923e5c19a900d097a0dcc1bb853305f50dde214837711e626fa214c72f03fe134460142698512031406682770c0a259c0de818b0606144c124826886f3446c4b3886c839f01cc14481cb0032097c129807b13b6073c1bc896722350de600c825313b601d20e7c25f039d0dce5ad816f180d0bee5c0816f1681073e03a886c839700640648253019a193408480b0836f2cec59b8aea824b0cd40b4407580ee02c200cc07b00e6048c0678075039e095400c85f3019240040db82fb024a455c325837308ca0de42b386e506520cdc21681cb08510de606781cf003217cc06481b705f60494232807506e6455c03990010246095403d8379049211f2232c4950e8e17042328bf1092511f6333864b08fa072e325842d0652072c2998a6a88fb10b41948429897a2b6c397437985461b921bbcc0505fe2f421b9c5f309d60de43724125803217cc0e785ab12ce01cc00c85f3039e0bec2d5834f0596049403d8277021214241c285bd20fa3e9c16342fb836e01cc00c85f30192048c09281cf04aa01d403d80cf04ee0dcc334837705f61b9434586c108f90bee17d9001054e0cd41a7864b0652125481886b70e8d0dde00c85f3039e13ac1bb83798546149c2d3850886ef) (ReplayFast.packedGroup 6 0x142c05b81ff0776211c77984d507ae1e2c51e8945842646aa423c11b0a1638f40848ced03fe04f405b80b50a4e0d7c019803120ca0adc0a88003007e1c0473d87151b5e1f344a2850904fa3be2285c1ff027a451c05bc32f1bfa3bac0208527074e0e94013839d0062016c8328e51108e204c8a188330de63c947aa850b115a3d640a7822b025a480c79580b712523eb412e859e908f0cbc9278dfc900714cc41a46f1900622dc0be88aa8ce7218446e45278416149c197835b0de20f046f9867303fd1bc6197852704160e941ce803107761bc445183d90f12016c6ea8f550eea382c15b88ad174236dc0a7840321151bc629383bb065e082c0ff8de70ce704f4542452784160cbc6fe8eeb008207fc09e80950dee1db41f9836504461404748450b9dd60cbc6fe804106b63c1c1d2803120ca22b46908e50865f07fc197850b1e5219cc1ad86f1015e149c10a89c28a4f082c11085268de30cbc2858f290ce60e5400f809f04161f74293ce910a4e07fa285c01f21460d6c1978f0706be02bc37885a7070a14942858f2a8de319cc19780af1b1e00f41ad82251a3a347c78383a7072a0d7c016839d0aee15e427a85eb14721984313845f06ca42cc79546eb8e023ad438146739dd60cbe00f832f0d6e18ac11286731af6276c0a286ea8ce70cbc315835b078219cc6c2803d15921da43b9876d1eaa1bc43c68f8f20d605cc1eb467387820cbc3158225003e1adc4238ac9007a276c0a28d971aa219cc63d484780b637541d2839d0ed21dcc3b688471eaa1bc43c68d9d115a49440b9894c95930cbc3158225003e428c1ad83a7072a0d7c1b284f5202a15dc12e8525070a2384278c53113890cbe1ca832f0fba274c05784f10296051456444f1872a0cbc4e987dd015e0d6c5678acd028a1f243c686ef0f161dac3c483c10ce6391c2788d50959f0e54197814b13a52b361ad8f351e1e460c6cb4ac99af61bae77990c31c7902de1d2839d125218cc05b432f83fe0cbc10682151d410cbe1ad832f015e270c1978257012e224c105832f04ae094c4d281ff015e0d6c0bb817b02da2b247708d7b1cf60eec01d86ea95932b242938ec51e292b267628e8695232a4417782f312492a4648682fd1359241e483890d05ea251a483c2ef05da241a401c17302e22662197c395003e02740ff832f0c662b2440d881f19822a4440b90b705f2199c41c432f872a007c04f81ff013a202c197881b10062b3440f480382e20bb4401432f90160e5400f81ff013a24a4567881f02e20cbc401c8030192205a567c395003e027c566c25510610cbe40583a50066007c013839d006205d40b88305104a200c41c848d065d2b261ca801f013a18cc40d82f305da20e440b8667239e05243fb4ac58e9a1e22043d03f010e14c48334ac18bd6142255cc1e5175106ce02380af198d040e0818c1e834b06940d980348cc7038c16286630c192ad63c48ab19eaa2aae117912c9553022c233927c93031db43c69250890f134c24340c381862602553d1af0af909f61fe83b12252470c48a40c384fa030c8c34a9f83b214ac2cc4a958c0a2a5254cc46b230d103e3e9840e8fdb379c6bd87ed1dc12a56300886c9527143c111850895231fdc8dc479d8c4e178c352865e851f127c3fa879d238e0a3c89749418bca142249fc9410d3624fa083c1f3005e041a19ec2d106660cf415780ed09852a2e2e786990c192a2635e874693cb047c4f24a87891a1afc7eb448f891e3e72542d13b01250e0683e8380881b17fc14887a3081907662cc81d90b3d2a0e01f8219012129fe181852906be00d253ac4d7090d0fde32c83b10b56088c76185791daa141c82b83f71d7529be021853f042203f2535c13d1a81297667d8ebc94b700fc10788b5878222d2522cc0718121a6c5ed4a21870614848ce423787d608da50cc5a721e9282e14c829502cd15962b2856f075d27fe29f82110ab1270e1c28910933f193c32a8620932f146c4d049798a6a26a24b8c38f0aad13c61e0877509e1259e02581450d6d238e107808291bf134488548a98a023d8a44ac3c1014e41bc3e4470b925e1d3c86f84828d6f0894326407f8d6e3994010807f015e354c26a8053218242a46ea889480ff008435b8e6500fe0e5c72f870b1aa60f0402287c918a21e2c3c48e1302121dac7aa900f219e0fac0a7910306c51c2e010807f072e1adc73286352186053c8678e1280ff397c03f8d53007a012c454407f8d6e3994010862b22a202cc1e0853f00fe1cbc85c8e6106b2237c3858455028a384a46fc0210d6e29d4732407f8c5602cc29f9151025e011435b8e650042131c22788df1cc201841c1807f02b203ec675926891bf18ac059853f0d6e399401088b1878629d235bc02107823e4405789db044a1ada454c09f2146082c90280b2912b384c692872e8ec711b40944085898e113c3b1401d83e2007404280c90371125629c83c1042e08bc3f980050002125485e48918a722fb2442c14708ce248c237816690e7119c05e90ba90bb02f40a2804b1d69212e456906f0fd5211e3b4876d22121e34262925086fb23fc3d5406580ca148c1be482f89ea40921dcc06107060ee23ecc9b7037603247ef47878a7e08544ff477ba03221747f043dd89a60f723a9c3d30b4a25c2190c26f06423d84140474785a609b235bc0b31aa6)) (q (ReplayFast.packedGroup 6 0x17cc2884b398fda226612b8838910f221c44c8aa7236e2a9c59f82b50bce2ce422189d0967f259411c889d145e24040cb8e73167e02dc22084d714352cfe59c843713a12ce600f8031246d22761af889c954f08e41af89410066007c16b81bf04a2291a44cc033003e226455382d70381226611c835f236e226444ec5e50a2122664438a2f124a259418081991cbd221e11c866690f70d7c284487184aa08e405b8883167221c444b887b0d3a1a5c44c889d0bc6189c32e487b90e2225c44382d710f5221e445801f006209fc06988710882225a438c255110602dc34d869f0d2a2264445889d1e8a21c40b8883f087e221a59cc255110602dc1d2803116722cfc44b869f0d2a222c44e88930c063d14313827b025221c43108f3f0bde21fc43d82ed02a2388259fc25511062ce411c80b7167e222c34b879d11392cfe12a88831672007c01884890882035259cc0b7074a0e5424b889909321a6c2198896966f290c525868d148d2cd63498a42964b47645924b33866648f2597c145028e0d4c8dc83311eb902761ca801f013a094c0504b2d896a1a12593c01f0062034c21a80da964b378c1078e7684ab2c9c1ca8b25003e095404f82390efa204a57fc35f06b62bfa594c80310592c9e4188b2584a6097c11c835b123a1df4057838513911df68d182170ef90eb61d68a2696470d7c1ad8297059e14a421748f7803e00c406c458d86be0d6c2c688f69643008416d8e32963f04447104b1da316064c0ca895696332c5c52b869714352c5e34e8691143d2c5634e869f149d2c0e5818a4f0d3e286a589ca530d22293a588c3411f492c1e34c899896071a6c34e8a169603271443088e095ff162c292467386be0d6c33989a095fb26b44d8868f131e10f44cc42d585aa290a57dc53111f12be630186270c412ba64d4852f13390a061598280922f245c29888d095c30e14566c07701b1265e29989cc92570d6c03c83848afb27344e8868d13a90a4e1ad8cd50a3633a2126c93f125508e600f8239049a0a4c2b3857d132e097456690a315d1265e2be824d0526159c2b5835b06be08e429280b70af6265c56d8ae311ea14cc5704adb95b62402570ca4f061226a2401c803101d265e2b5835b06be149400f825f21462b8c47a821315c123d61ad8ea30a363ab22bec24d0526159c2b5835b06be08e4292857d016e46bc12d8ad28afb28ec05b801f004e0d6c2bd8a3715a61a6412f89c5141a0e1421f807c8af70d7c019801f0afa17942874293849a0d6c1af82390a4a02dc149857b04aa15b44d08ad314761a744e2843d141915ee00f835b06be08e4292824d052615ec851891911ea2714570838503e2452247ac919144600cc00f88f5037a06548a48dba8af7288c019801f06b6097412b88f5037a24640ca9149138a36ec31583848527093411c83a7072a0a4c4cb857b04462ba24cbc24d052608e42b6899715d12bbe1c28aed888601f24cbc033003e0d6c3e681bd070a185414ec9c10a5e2732149c01f06b618ac851838504ba270429888e0849b08e414983a7072a09342b9829d144e14bc2988a430c23185447c429d84720d7c1ad852514690a4e1ad835f0a4a02dc149829d1962334467383530692265a126c3a7072a02dc11c824d0af21cdc577835d230e2bb43084aef86b60d7c2928cd519d2146c51a4611816e08e412687370c222a9e019801f154d2a4e8d781b88c2302dc11c824d123a0e9c1ca85790c5a0d6c1af8525148628d4525897f0d2a26940fc893b04820b52126c35b06be149454985710bca1fb4126842f948628d416ac53311f108e611c839d074e169c891839506be0d6c16b85b915de0a5c16a86110a52188457c85990c4e10ba57cc39506be0d74680850f20a92bbe1d38395108609b42f285728b730a4c2dc826c84730e742d38aef0a2a0e9c2cc89290b3a448c1ca8a4312fe14bc2998a2711f208e41208a19123a269457682ef19612bbe61e839d074e169c89180b706be0d6c51a88610a520eb414b82a303b2289c57683530fd92bb61d3839506be00b41ce90350c4e3f2a574c35b15c22ba428d8e6f15ce3b5a574cee91cf22b9e1078c2c95a72b4c51d4ae39242246429988d095c30d6c6ed8de5190240e256dc8dd0d3623f2569ca370d362682568c10d1fbd2b3e4e6853313892b3605b835b03e246bc12d8ac9870a270e4c789cd0d3627424b4ca4b14861a544d2495989ae136477147ed948e290c34d89a48a4f284c52386991485142e4a9869712d10cbe5258691148d02de197850b1bce02dc1ad81ff027a1fb4775450b8a1625644e4450b92b20d6c05b85270a160d7c4e185a70a4a271428d8f2b188a368a4e1cf29188a36824acc35b016e0e12477c1591ead149e05b852706b6270c10a81fe8a170cbc1ad8df31dc223bc1ad8ee1065e142c6f940b786b60cbc05b8df31dc22564477cf1511de3c1a4acc35b065e02dc6f98ee10a170e741ca8d0306be0e9c682802d0a1640d47878a251e0d142e1ad832f1be63b840208527074e0e542bd8a1909ea3c5c6178f06816f02dc197850b074a0e74018805b1baa382c4ac8e0518f6314444a87891b6e053c3ba812d1742100c8444959865e142c05b805b1baa382c63c81ff016a00b41ce8031023640bc4ac8db7025e383c15b815114731c0438a873520b5211e16d81188a17) (q (ReplayFast.packedGroup 6 0xc44d489b10d1a26b40dfc62d037e2bcc06d44a78c2a2872165c255016e0d7c1ae8fb50596129c58189a9160e26b2253c073025e08e400f8031037e17b406d42cb80e604bc1658f3e893325b409783a5072a044471a849902d610d442444898a7e016c7ba42cb874a00c40958b2d0251065e589869b0d2a295a0cac239037e01cc12a80b70cce09dc2f78af9006204bc1d2812b003e065c4d886931332122406a82cb025e0e5400f8fb321c6065409e81331b5106560ca8e20832f09dc2f78af9006204bc1d2812b072a007c34a86151316122417880d50596065a245c0db07fa07a2140c6030c4e09ec31041e980e604bc00f803101b617b412a8239016e197459386270c2a129c4cc41c185e22c7a0d4c0b700e609544d48193091208e40df812f003e00c40d480d4837f17bc316865e83530b2c2f7812f074a0e54018812b13060bc40cbcfb31c42274c0cac1311b95064e097801f0062185450b86030c4e1e6c13d86210bda17bc06d40738352065c0c98191032a095411c80b706be01cc28485b30bd61fb40df8961149e2c4c159828115fe0cfc3a18ad3127e1cc40e08adb035624840fc8929130507060e4835b03d2265c0348384837f08e405b819704aa01cc1af85090bd61fb40ca81930d36226456440738352065c0c9819500e621c412a80b706be00cc00f835b037e21840e0869b162a1a7c1af835b10c21234373863e838306a40c98033003e07040df8197032a01cc43880b70916123450b82510f35122e0c9801f035200cc0df81970382095405b82510fd906a60cb819500e621c412a8239016e13e43f681a915b6122c34d8b1315fe2b4c28585311455142e1af8a28891702dc0cb8255047221c4039819509f206a43f68193113223220d4c239032e21c4039819509f2064c0d48ac8832f064c11c8033003e065c90c83e186be25020cbc2d7016e122c0ca81df0c2246bc0c9819100e611d44388197154e1a741f0448b83260b5c128819687c3257c5098a270bbe0a0424584270e8a278c4fc879907be0fc20cbc033003e2a4c0e04193832e46dc0cb819500e621c412a8239016e0e5400f83e10d361a5427c87ed1672295c4928b25013e0524494825d130e24040c98ece89f313e405b43e1832e06540398871047202dc1f084f9891a17bc50a861487c302dc11c82550fda297c52786431cbe20d412b82111241065e12a8239016e0f8427c850b0fda297c2fb8a4f12c2155432189211cbe065c1288ada8bef13e41f084f50a1621c403980b7032a2c0c24585f704aa1fb41af835d0d361a544b28a571f6a261c1768e5f032e066448082511249142e27c819500e621c405b848d0a162146509879b8d3e290a285c0b7032a13e44388073091a0f843cd869f12c221440cb81990a16094449048518692397a3cdca170f3614d4476479b86be0d6c43086e78a5e283230ac615143e1a5450b46158d3e1a5c529450b91da1a7c47e44f9832a01cc4388239016e13e424685e30a161e7415a88ed0d2e24122e2ca4b0d2e284a285c4f90bc621c4039848d07c2065411c80b70a16171432f450b8bc61804310879d0c5a142c0cb8e5f05da25cc34b898a89f313e44e88073074a0e5421b843d092113e61f0819500e621c405b83a5072a13e430a86e7162e12442988aff086e2712373c23914be0f842aa863b887a244412b88228c2b175c34e847512be284c2138197091627e414089e307be18543a244f987c2175c0ca80b70d3a01cc23a887109f2257c5098427091627e44f183df07e21e6c3738b7b0882218a27cc3e10bae065405b869d00e611d4438823914be155431d885111ae23b4137848b084e239447485ff07be0fc43ca879b0faa1b9c27c828090a30e941ca82b50bce124421e825112210f860ca807310e208e405b801f00620f84443889d145e1a74504848b10a1221e2868a2f0d3628aa1f0c35f091a0f848f8863f94121a7c51543e1913a282434b879d1465065611c81950a1a09541af835b133a221c1f089ad0c7e23744308fcd15d2268231fc255133a09544bc819504aa0f844d6887100e612344cc863f128e065c72f82390bc6197c316896d120e007c1148ecf012e42da31fc255047202dc2f791b70cbe26a431384a78d2626c21f0c239110e297c12a8555121a0f844d4898d04aa093c40f43e184aa08e44438a5f0aaa243405b8643032a0f8412888dc87c3397c8db8197128d065612a8195133a08e425389ad110e297c2aa890d0c7e26a41f081a9131b14d446e43e1933a0d7c019801f06b606fc43083e08c7f129c03983a5072a26340398871003e00c424582d710a118563cc83f0894f0654039887104aa12344cc89a504aa2674019801f094e26a430a9218894f095405b869313622bfc1f0c52f13410656039823906be2b0412a8239016e0d7c0ca89410fd9065612a8191047202dc4d68a5f0c7e190c23a83a5072a0d7c2848f9b0be617944c88491128e26a4262868d17221d143cc84db07e21cbc01083e107be129a039c255047206540398667135901ce05b823900e5221e12a89a4832b08e405b80730472199c4438194962b28bc2978ad2959302dc12a88c906b607c456448c984720d7c019801f037a28a40dc4195816e293c34a8a5704aa2c5450d84e3096a23240b889c3087e21aa0c9c35f032606544b28a2f0a23) (ReplayFast.packedGroup 6 0x289a0d6c35f03590ae615c880d22c5122e1ae835b01ea1072162c2c50c19110616282bd135110ce2c1866e82e305c407289ac832703940c98a56868b0d1441c80e5106210a61ca801f0b5609447a98813013e07c4592850d10560fcc63e4345885220d47a9801f004e0d12214c83901ca20c4213c60906be0d6c2d4852516510d165768080867f1284502433b863a0bcc1a641038176040a147c68f051d0cc61848b46865f01041b242c78d1e0b1a190c3d114410c7e26d917a8623012c80742ff83ee30f2171c5e3151101961e8806485970cdc8f240e58c72039215ad20f23510ace1e38cfc8523085491642858bb247e2141c3970a7509be1cc8d66849b0efc3e8423982823fb20dfc35f06b62182072c0e5016e06fc11c852704be00cc00f8027006220d434c8824847308e421f824c84ab10c447b424d84720934072801f004e0d6c12d891e849b064c52580e5066e0d4c0df8b2301c908e64e480e504b606fc11c88e115fe2b3a11cc1bf0afa02da0cccb1d11e2235c0cc88d0837f06fc07282d30326272c52541bf837e03920e0c4431f9d06fe12d825f1046097c00f802706b62bba072c17101ca06fc0e0801f00623f3c4c740e582e226a405b8193136207044a385db05721a644cc80e50d0a25b417c89c3084a138c4ca84750862264437188190f321d12072c171016e26a434c89990382251c15c85db04de064c4d8849d096212d44ca88ab01ca08e44b682f9138609543ed824c84ab05c44d482b9050509362188990847303940b889a90bf202dc3f6819313620d7c1ae86311f6a0cec19f858b049a2b4c19581c905221e8c29787db133a17c44c841c185ae05c405b87ed032626c40e085f315fe2ba456941c18c0609dc31087ed13522bfc5698ae9199606bc2998ada837f110c4c741a9835221dc17f890883530c4417e887e832705c405b866903262cdc0d4868d135202dc346825f106906a60c98171135a02dc3348b3704be20e20cbc535145d064e05b81930596291c3478a128327007c0188193088610dc16b80d88327274411c827b032619a405b868f032e28240df8441086623da0cbc619016e1a3c2fd80730bae06a4221843d086e215c21582d713b227b40cb8952835302dc34781a9137a10cc4da41a98c3202dc34785fb035226f20dfc601074e0e942f486210c6e0cc47c041a980e6175c22082d7084e21344a589b9032f0f7c137850109ee44c414241938cd205c457e80b682e302dc1a181710cd21a440d481bf032d05c60c980b70686270c0b88193149e02dc1a187ed14ae2bfc569853315b624ac41c419382e2064c50d81bf887a27420c9c17113a2110c0be886a82e302dc34e81c102e206fc58c8193067e16cc15a82e2837f05c40e08433037e0b2c21e858d13aa109c19f85b30c2e18c422082b511c226d44e0884d137225bc4e282bb038e176407185ff07be09c418e84e4837f02dc1af835d06b646bc2f28345088208e419789e311f2218c51a84271f6a176415d85fd038e27e44bf80e304e20c7417988fb0e7e1b8c16b895e82e307040b88255037e0acc21e89d485670e9c1ce835b061a10f4159834504721672159c9c911c227042c584f0837f10f44ea81bf0b660ad212ac0b70d3a0d7c1ad8b19126210a418f89ed0bfe095416b82b510c2254c2f38a0d04de0acc4ec81c9137a110c42b80e322d1095605b819305c62c620b8c1c1016e1a740b88b19032624c445b825505c70b8c50482398472122a171c8ed15fe14c45064255863e02dc34e835f06b60b5c15a886112a6179c506826f056627642fe81c9137a110c24c885682e307041af835b05c610f412a820b091610cc0b882d710c2110427c892d115e27144a5884d0bfa0724159819901c20c8227cc9dd126a22ec511895710b60c7c2fe81c904de0acc24ccb7b01c23d820b8c2e304aa082c0e0848b087a11040b889d511c22bfc2784171917605c442d448ba35e15ea171c1c1118211040b88862859710f44e442558c76070211cc56b07c107a61af835b1601070605b869b0382260c4948196838302dc34d80b7038202dc1a187ed049620d20e0c3430fda093441a825703f224820dfc3410f2d06a658c89b1135a1a3c4cc41118b8a2692039c11105ae0444039812f003e00c48ed80da832b16e457c4193948e1a74509411180e6095411c80b70382065408887ed149e297c0c9850b1456155449082571069064e1658b028223070403981bf032a260c0d48031025e0e9409580b703263d14462811119062be42f782ca832b06540e080b70d3606a4039812f04aa08e43f68b0315fe2b4c2978a2f0a162c9a0e0c1a9006201cc09783a5037e04ac12a8239016e0d7c4d481c10fda26b452f8aff0c821a645698999093222ac1a084b505c616cc2848ae8838309544d4819580e604bc00f8031032a122a0d4c255016e06a44d489b10d1a26b40e081e904aa06a40e089a9016e26c434689ad094e01cc097801f006246920e0c0b704aa06a44d489b10d1a06544d641a9816e0954253803100e604bc1d281bf0256065c0d48695131613e40e088cd09b6058a27cc19503d106a605b819704aa06a425342cb825e2c9a0d4c073025e08e400f80310cce06a48d241bf80e604bc12a8239016e007c01882cb094e13e40df819689f302dc12a82cb094e01cc0978239003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44612a819500fa0b240508255032a006403e83a5003e0e74018868b0d8204441a2806900ee0cec2f780cf0bca18b4328812b01aa107c25c81e902c607b407684fb0bda1cbc178897682ef222c42b8177133104462d882550b76028433283fd036d028600c839506be007c1ad811104f610a42b6856701420b0c1a686590b4a267c2928add04d10d36161811104aa065403e82c9816e097c25342c38032007c03e803106b60e1421b807701a9044612a819505860b2405b82e302210b2630081f7133d0b0e12a8195039a096c05b865903ee267c04e8add112509c603e80790c0a10ba0f4c83f112e22240f4888e84ab00c41a6843304aa09c413b807d012e0b2414d828705850b2600c8255087a09c421986bf05923d9c1d64433803210f41388431087e065403e801f006202dc06a8a8704a625a2214c92b00f909c60188271069b006421f801f08620352163d1cf028a1fda138c25504e21afc35d801906b60e1413b801900fa01e429d427184aa123403e8019087e06541d28033003e00b4013839d00620d6c05b8fb709c6199c316843d084a130c66089690ace0e144958069037a0d348e78297056229fc5ff85ed0bb610a4433898313fa28dc080827101c60b1a214c6950a6a28ca1a6c90511fa1a5446e4255803210fc12a434586b60e1219fc0af07090cee00c807d003e00c403b80d2864718042f186208617241c4b6842912850c261af91f085d702d465041958c06189c067801900fa007c018835b070a24ac03b8195059e155406c42cf803e00b4013803106b60a7c13d8a7f085d06562f186a503290b1e0e382ea858b0e941ce867709710b0e4cf8228858326fc010429d80fa095c12e85ab0197142c019801f01950a362f585e484b715f452541e98ba2198a0e6c5d50daa02da076c0ed143e0cfc46640ed81da22dc24f88b281db128c25289ec819f0d7c1ae85d2819706e4286401984b626f400c898f1392033c4e6869f016e032c35389d1131e273415f869f0066007c013803102f605d416088af06822a2c3f48765067625bc31889e48197263c4de80cf139a1a7c05b82bf0066007c01380310da205ec0ba817d058222bc42680c9221e252c065896f1fba1f5a067c98f01ca033c4ea40e584f61ab42bd8170819f1a5c05b8033003e009c01886b913a2033c185830505e60b044a5896f019221340b98633115d033e34b80b70d72274406787f90f4e18647a489b502fa10ec42640cf945a0b1c24e849f115e122c4dc4019803201f41238253125a244467781f912dd00664e880e500321ad44e4401993a2039412d801911c203b406789c481db03b44e880e5039a27544de89b9093e274430c80e50d16273436682c30b1a2a2c49687df065a4892076c9d113aa1864072868b137a03b44e281cd139a1b34161858d151624b43ef832d0fea19c4163849d091622ba0e6c6c7059503b64e880e5019f265c36389c8803327444ea861901ca1a2c12d89bd03be0b3c4e4827b0d8e07a44e685cf019e00643ef87f508660b1c49681cd115d00668b182c5129621340768018819f27342e780e50d1626e414e87fb0fc61e845459163058a0a344a5884d225e033c4da429d8c320394345834500f9096e4e4829d11c20d344e682c304b61a2c36586bf0d66263c4e889d50646173c30687e90eca425418489c084b70a74470834d139a03944e8825b0a6a27021a6c07d04f60d7c1ae86010d8a03944e885e30b9618b44b7824b04ae24b40fc8910853b0a744e686c51f9a03944e8429d83be07a4304834d01ca274412d829c869b077c0f4807d0d161b2c35f86b3131e27444ea82bf0b9e186430687df0fea0d16219824312590c261a68309060a24444a5856b0369096e03e827b0d7e17ac05b8af913aa1a5412f898e80fb208c12d843d087e0d1403e847d0bd620aa23ec5c51062177c05b834506be11f434a8811145511f6418827b068a2be42f38a3280fb0d7c00f802706b60e1403e886108fa20b22f6c9a915d2267429a86728bcf20c41a285e586be20422efc25b068a1afc41845d384ee17bc2e5442986022422213c6011a190a0631385e32035096e1a2825b0bc60a0405b86b91061096e0198031003e009c412825b103e0d1441a869f016e174c40b82770bde2be436a8429084d174e12d881f106a1a7c1a291630fd21d940ba87d71016206c887817b100d08ee11d8b2507e631645198a23126a160c7068a6f1b8d032e06591630c1a174c4a745db86460c744c545d590a22692140c281104d171612d881e8503096c40f83450d2e20c4140883c8b73265424f89b08b170e94018862d0ca204ac194457d966a284a2bdc5e315f115562f68af88a770d7c1ae842f075a181416585eb1f8d0b2e1af835b09ca149212dc25b068a14ec1658831068a189c30181df06be0d7413d858b0b9620b42f188028a7720f4418834506be205429d8555104e15ec41a825b0a6a20aa2bdc43d1045155605b83450d260b8c41a453b868a1b04418425b901e096c41845339496160c51a42ab85560a7c4cf4527945614cc511451191da14c450444b591fa14bc47841b5836a12d227cc3a7072a15cc7b3857889e3010482c42b98baa0ae2272c3a7003e00b4013839d00620d6c0ec8a7f0b3112d61af85108963180430186ce8943290c4fc866310c512665218a350a5e) (ReplayFast.packedGroup 6 0x1e40038073055606b205bc079000e01cc1ad80b70d820aac06581bf0a560eb2065c00700e602dc3608191146902de05b807980f2032c1ad800700e60d7c2d48524819701e403e81910196095c48c40cb803210a40038a5f0066007c10580cb0399025e1d3839d0b32001c0b8819880f301e40bd8429003101e61ad8019070a025c00c807d00f2001c039868b075a1434521811112bd025e0da809683230654003819114be064c0d482d50a1a06ac48e41958352064c28a8019032a10a42b58ae2832b06a403e8195049e0b520eec0db0872034a0c8c1a9003215441af8f9b0062142c00f819100f9064e0c981a8839b06f40dbc007042a084472f41a98a2a00640db84290969066610a8eac832f001c0398cb11966267a0c9c20b000e01cc0c9829d032b001c03983a7072a0d7c1ae839d05aa15e439b85eb035e065489184e5133e1aac7da830b19610656003807300fa0a4c47a899f04f2096418541938416032e00c807d1256032a0bec13d043e024a0bcc13f11dd05de01f8f5682e314cc49d411f800e01cc33a84e481db30f4003c07d000e03b403c801881db0d1400c40e587764944050cea506dd001e07680e50032001c21e83ac800f001c050817101ca12c4076835f06b61b5c369860f020214a4292829f0cea1882080ca2715f628d2072c0a103260394080817902fa220a080c007014205c408086c501ca064c07d817681cb001c1d383a501420404072827b0c0205c400c860f0c4218dc362839d085612e40c986f1023e058a0c9c007014205c408086c501ca03b43458019088610ac21b886b10ae21bc42d8853109e176423d828f0c321fbc27d8648820303b403e835b003210a41c280770326028407685ed003210a408080a1000e05c43688aff01da05f42888a0c8203006403e835b070a01dc21480ed0202064e433885b0a6a2112080c019000e10a407681011202065c5274101803210c421480ed020227744f3853511c90406050844100320d6c1c28069000e05c4359842501da1a2c0c989a91456294c4fe81010c3201f438787a705c2095c4904193803210a421280ed032623a429a89f0832700641ad83850bb2001c050817100d21a2c33140ed81da00641af850f0be617c403e801f006206461ad8ae081db001c0508171053a064400c8007014205c4076807d003e00c436b843f125632641d383950af2032a0c8c191000e028414e8170832300642218007014205c4309860f10f603b41ca83a7003e00c42bc8f6701b103b61af8f9b0be20fac27a8007014205c403e8033003e0d741ad8019125610c421b86d10dae0b3c3018fb50b4a15ac31081b90cee1ed4068800701420d843b6878d07b200840d48a91130d028603e825f003203b421b807d04be028409280ed81da01f412c825302f7032c04b4125866e0b4c35883528223064415c40ed800e02de03e83a7072a097c12985788143001c03e819301421b24365801912560b2c21740a1803201f41ad80a100ee0e12050c007014201f40c9825f0d990286003809d83261b1c169807d0066007c01880d90bd213e48db887b04b2094c7af409786be0d6c24c88610759009e0be885e800f01f400f803106b600640ca82550142001c05b84a7086e0e1416b8acc800f028412a81950032001c0e6920f068a009c4cf843724e5009e12a81950142001c0e6801900fa0d1403c85e3013a18e400f802710f64514191865108560fcc1d2839d0972139403e8079003e00cc0de8097025e0d548898e071c021b6c706402784aa06540508007039a00b400c807d068a01e404e8309236e03b40cc802681db03b403e4027825e01f4013830b01db025c114402d84f218b4191402780fa0d6c7308021228e02bc6dc400780320d6c1c2801904aa02740978111051a1ae4214819500fa095c013801908520a3400f803300fa027412a83a5073a065400384bf04ae06f425c841f00ee00c416380d8804f007c01981bd00fa0d7c1ad824b0b52149407640078032095404e812f02221ae400f835d005a009c018835b02f6001c20e82a914fe04920dbc5270a6a14c451b412580320a34214819500fa00cc00f8257049602bc0de80ed84762b8a003c01900fa01dc050809d04aa06541ad844501da04940b18145000e02ca0bdc01904aa02740978111051a1cbc00c842900fa00cc00f8257015e0fcc0de8e070b6a370a092c07d01a2123c316825706150446214827b00fa0e94019801f073a0d6c32c899f0ada159c1c2829b120606f403b91cf084e06641f58ca91956021465140a180fa044412f80a08223096403e40a184aa065405080b705c6096a050c07d03ee00641ad833f014103566a68c511b2502861a8834f073a065403e824704aa0e940198027014212fc25c8cc905960772050c6bd074e01f41238cef073a06542cf809d00320e941af803106b602c4050812d174e0aa40db40a18d7a0534328865704e2188204ec255032a01f41d2839d00620d6c050811101aa05ec0e681f7013a091c12990bb19de07a42c58329024a033432b8f4d0c42316c4818c8f18e107a643b887903f221fa0dbc52d085d05ee06a86bd022209540db8a1302f626920dbc111112503560888255032a006400f8031016e096c21b844301a90446050819500fa0e741ad827b0222178c35c832304da16b414b824b0fe1)) (q (ReplayFast.packedGroup 6 0x35e471d86351baa053c8688ef681cb135402d8c7b01ca3b146ea878b0f1217f40a7815502ae1dac7aa87751eb22e840e481f51a9e43446cd436b89aa3b140a790d101a90d7e0c3908e8597191c4b882ca855b0ab41538161121504a6108812886bb136c25d435b89b2379a1aac9231b690d3638a873502310d162a39022867f02bc8a8433b89c219641d982250b563b542bc807521a61242193c65b07f50c8e26c84cf1d3d0c761c789f286130c241cb91a68617191c26a8fd10f1624bc40e8fe88613051405e90bb14e10b3e6288895029e0b3a178c05b09aa3b146ea8c51029e3cdc8688e5c85ab016c26a8ec51baa31440a782d485c30eec3c041e3889a3fd20b5ce1521a239d2076cc7b0f123d547ac8775126607242fe83bb21fe1e34377878b125e18d40aa815700b6375426a83590076448483580ed03c605ac22842d59c3a434474d42cf9c72434477a42cb8c8e249a164c5fd0bfe0daa13ac145017a11bc13a42c787a6449448142c58a8a1d3a0fac359007a2f0c8b880ed03ea459215ec0fb05790b0e63d804314610afe62889671c290ae62a382b91baa1e246ff9251037e136470242bd87d60c4215dc14114e90ae602d8dd50e9a0f4c6ff42b3a10a08e2155c3d322463dcc12d429f80b637543a683d31b850a760a081351a8108ee01f850104760d920d2c3d31589001e00381a48537001c2b24293800e3ff20e9c00703a503c600380f08523001c65e40e7800e039a147c00711950a3600390748517001c4c4427b800e299a13cc0070c5109de00390f084eb001c6b44273800e234a138c0070de909a60038f6e8363001c0d8425b800e0eba01ac0070069095652e820b114508ee3b986fd041e450a100d0db217507e61068ff083db140405141e98a8e0eec3f580a30f1213d480b874c83b719fc2d1411d83e21f62007c2db08b2056c82e87010e2a1cd4007811c83ab24a42cd41d182120c420e6c8ff0f1106fe2a381be838319142698ec6837f1694159400f801e08020dbc5630c8a134c4d541b59ff23faa0d6d02d220106ae3029214835300ec55c4055800e01543c4878d0e9a06a4377839f07a6164c313806f03be098c3558420835301547aa87752282473449941998cf22a7a0cbc53f042a15620cac46121ad064e48d878c83233d3c8c2417b828629320b8c6470ab61f1c3e141298a7e062440e87290e6a1574240819e823f08bc88f411187b21e2c080c81d0f0d03b613982750db1038e0e8852a819f19641d891bd0416219445f83a9105d032e22c815b095e1edc3de87150e120474004902a816f052c4ed808908ce0272050c1330521027600380bd00964234094846f02ce282c07480f30bea0a2c069409780b60f1c649800320c901f6003814708ce02f485d846f12460ecc0258d69092e12cc5058d1102cd01e61d8904080e729441264033800e07540ed803480630eec05087ea805b441c5634027a23614ac436401f8262006681082b6800f001c0398019004e00b435c8437053a007c0188a2f0bba27a2018c01f0bb2175c4ee402d803e173401386010032001c0398c3d0c4200b4513887b0c9e10dc52385d913c500b600f80270032177421b89e2803f009c0038073003e00b435e86b9134900b60138019000e01cc01680310d6210dc04e4031803e26b401880270c0200640038073074a0e541af835d06b610dc21e860f085612444c889990da626541ef847b1f6a17fc1f88ed919be33744b687950c42187c3ea811f0a3214944d04031804e00640038073074a0e541ce843d0d8e1ab44cc89ad086e10ac24889910b7212e423d8eec805b009c2218018803f006400f82bb057a10a401380190886211200fc0310686007c03e824f004e001c03986a50d720b2c1a1802d0201007e0038073004e1ae41d3802d072a15dc352807d0596139400f8efb0202090c0b8401f804e001c03986a50d720b2c016807d0066007c03c81bd0486025c48e4079804e001c03986b9036e2472016c0270bc600b4300800700e621ec32781970ae2033c1854031800e01cc01880790b56297a03cc00700e615442d4802707c20064003807d068a10a41af803306b6149412b80af0f9a2c9448b8918806300c413b80270c0217a4310861706860064003807306be0d7421e842b0da60b1408f8fb50032009c21b843d085601e42ff835f06b614941d283950922001c05b8ef11dbe339477b8405080e132c50689730a3e14648fd40b78032009c21b843d085601e42ff835f06b614941d283950922110c0038a350a36145c28e8ccf1db63b64265897310ae276418e80e320fd01e61af835b0a4a0e941ca8491000e28044eb89ed13ea11ec76c851b1de100c600c8027003e00c40e040278032044406580b7000e01cc0bd86cf084a0d6c0138395074e01e42b980ed0c0a466c33a86210b9a10fc1c280690d1612820bdc02700f2001c039835f06b616942924111804e032c05b800700e61b5c57f86d0804f02dc0c8801900fa0d6c4d08111141a0e1403b80268223064451b80b713420afc00380730d16032c51d85cf003210944fa860d0fc20c9c1fa843113c1032e05b80790322065c06589a1022209dc13c895b05da25ea088c191019604445068079000e01cc32a83a5073a267c57c8607120628fc4fa849f19c504460c880cb000e01cc35f8a348197) (ReplayFast.packedGroup 6 0x31a47008dff0fd6212c87c803120921e2c3c8814f02aa055c0a8822b0a2a147c201878507f619a433c8e0509b23fd41f184090f3e1e943bf87510c3a0fd20b6c05b017207246ea83bb1fa222543c48f550eea3d645d0849b0456100c0b68e0702221cba0b6c51507763f443c887850f162074497814f09aa02e41ce83fb0cd20ae4088816d03fd0ae67079265016507260e4805b0172169c15c41c98a8e016c02a80b907760d647e888951baa1e2c3c481550ed61dd45d0849b059214640e085a704461d341e9901718da13d40e48de0868b151c2d28598863b439c70142c38cfa1fc214fc4ff07de0d82146c3b10b4a0d1209dc455027506962a583a480ab02e402a81a5051a37143f587890eea3d543c887850f16207449782c3191e370c1e9805b109643e415b90490936053c1158da5080614541fd846d097619a433c84c51b9205b426d8dc082db190435086a30a5e05b418e8556851b015405c81a505860a346478dc2851b015405c81a5053e37041d8828d1b4a0adc1f88f5504ae372214fc2c30172069402a854707763f443c485a7053d0d6e2718444858b00cc53f42c3834a015405c8cf71b8d070622982c4834b0d6c0e0805501720eec1618547191e169c203840507ae06946f0440789aa0d6a161c05b21ce015405c8de50a020b0a202c98122950d6e0e08055017242b420285a71bbe016c6ea80550172378426d828b037e0d6c5074405a15a016c02a80b921ce37921fdc3d309860ea42d143f58c161a821f8c75d032a053c20185871159070602a80b9038242b46f141d58a2a0754096411382261cba1bcc13d1cc901561bc8c3f07e20de40348369070a358c10580391d8233dc1dd83d9188a39e473985470b4e0ec42bc89c700a90fc61bc8d6301723114592437987ea3b041dd837923de0fec2d38041080a082c0f44379880a0fc41fa8ec11ce60de42d385470fd643a43c4874d07a639d40fd88b0880b0eec76883f11d820eec1928e7287e30fd4760840507f60ec41f8820b202a13d46579148880b02e41dd91ef23b20fc21fdc3f31ced0fc676083bb150a228c09883f087eb3b0467b8e791d8233dc735813d228d0fc670a811b1aa90f8649483d305bd0de605c8b2485270a4c0b3436b8b423aaa178c5470ea50b8605787dc85ab113c26389ab23090b3e29f82111e95095e3c491608493355427e8d7683831fac0b5c4fd0f1620744ff40b981723e3405c89db0416052c7c883b306d20924034816b188a274c1278c211eda14fc42c8531038105ae124816b0172276c10583bb188a02cc71c909d0e021c5439a8118849302e47c880af0492095c7ed8d4284af05ac05c89db02963e441d9836913a6095c27d83850a1a2faa15fc13302a20adc16d834d0e01092605c8f91015e05ac05c805b1baa466208cc15105b604cc08c41c1870a385472f813315c905ae05c80ed82960e9a072c20d181902e605c83bb06b2039407687eb10961e2c0a781511fea11348678e3481db03b407280b91ddd03b607280b900961adc0a28ea71c6a0adc38087031eaa1c543bc878914c645847788ef3037e46fc77640e580b602e4025836921ce039407680af04420b743ee81b3025e1fac1c9839909aa31441248e3a81db02e4076884b029e016c1dd84d51baa31448ba816a81db039402d90e7038202e452f8efb01da05146288e3881db02bc1dd915107260e643a6893681cb070405c80ed07763f443c887850f16207402d8895029e1e246288dd509aa439c07282cf057e274c0a282cb8222388215fc775093614547aa8f5904560e4c1cb83990e9a433c2d185a90cd238f429f864124da1a82076c05b017203b46ea889518a209860a7816a81db016c05c8dd5112a3144076814f1aea43446a141c180b602e41dd90e70c56070483081451fa23754628878901ca07ce2a385a70e9a0f4c71b41c180961adc0a28c511a8603b415f40b983820b2c05c836900b602bc17f90e705aa088416e81f10fba06cc1c983991baa04740848fdf0046009402e805f1b5e07cc29585090b7a0abc170884b0b1e41240a8822b0806394c1bc826085c33ccc79681dba462076a16ac05b21ce143416a84fb05c22b1c03f8e970b52199c74c864315950b568568e94859702e40e0804b07760da402d90e7015e13547e88c510f1624bc40e876b22960b5411082dd0fba06cc09783930732047412484f505e20b2c71642d589aa0b5403f84fb0595070631580b88007000c1b240b987760d641b581c123921fac27d904f187230d43c58789000220743b5877500620d841b685190a7e3fd42ab861d0bb202e20e0c36b038231146c9436b83820eec1ac8fd10f161dac1b583af89f60d8440e83ae86d70eec7e88eb906d6016c6ea8d9887bf47a465f43af8a7e29dc7fa419987a606620e0c3b501120eec02d89671baa439c0e08225075e25f472b43af8b4e43d480a84f50bd60eb46c88e5302a2227a1d6c1bf03ea19821d3c04b0d6d070602d90e71baa0ed404483bb1fa2314475c80e51a82352c14e854707a606fc12d8d51089a07020fac3d303e90e96235825a873b16a47a1439586820b7a124c1f10f121e4c7aa87251eb208ac1308343030a03ec7ef802500ba017c4db81b90a5609242d141cf804a01740e781b886df11b491541f588d6153c12d41c99ed20d82072c05b01ca))) (q (q (ReplayFast.packedGroup 6 0x39cc10c84cf007e22d211bc09107a2018411b83831e8e100c6dd813f122639d211bc3c1046e00fc870423781220f441c18de10ec22eba0cfca0b2371024e7fb8eae8123001c31580911cfa37a401f820f004204f404a86fb0de61b8438981191c7e39f46f4803f041e008409e80950df61cb40c48ed70a020d9c0cf83eb06b902461e0862b0b4e001c2a3828d012239846de813d01261bec3798a3d0dc21c4c3c581190fa2385c74387c91cfe119c2708659046e39ba048c283000e18ac14683a1007e024437d86f30dee1b84389876d200e38c408c8ea28507001c315828d01160f0400383a1007e024437b8a3d0eda1e2c80383250f1e0a0c76c43a1878218ac0038cad1bb50afe37d86f30dc21c4c08c428d851a36f41098e60851b083c73441ed878201040f6428385163b6a0f9c52b0b35073e0f88049039e2b4209cc28d17ee13d410584f08187151c1e9828304b5021e2ba90db1d61001e003822513b6021a003c019057e001c631822305fe169c2a3808707622fdc8098b8f004237f428285070ca604e423182771bee0d241d0815909a21c7c0c0812f01860332003c007057e0bfc04383b103e6404a003c01900420afc043800700320eec4d98701147a1c548528e33237e3b9215fc2bf010d0d7605e8109008e277a15fc2bf011600642a383b104ee0d746df8df700b641ec38186ef20da046c699437189a23ef21aec2bf0032482491c801907e248cc37942bf810e006401082bf1b5a386410c803f0b4e151c4d980950de61dd47aa83c700b60eec4568f5907a611840a7822b0b3a14541b8840306b90ae61e3805b05710afe00c802107ea36fc10682be87eb00640108137241200641f888010de50fc68a18095007e39c21f7c22713b50f8e32786750d990f0e3858720875b38648158e8a846f0ec42b9823709210aae0fa82aa837f13246fe4087803206fc1e18d87075a3b8c91c8086875b06fc00c8df501120ed41128021202a28644b385eb075a39241dd8f190e021c548df43c3803206fc02d862b1bea169c2a38ee307861bcc7aa874d20f60f4c78c43c3803248248a141bf837e169c02d80190786025c7198021128a1bcc7aa8f59115a41ec115814f1dca0f861f086e88787169c02d8547003200840a190a520ce1bcc27a85010e9a0e4c1e990172026082c4198e8a874f056c0da41bf80b60f1c00c81bf1bba0e9c4b3812f1c66054459081b4837f0da40df83850b4e0e9404483b5044a0e9c4b39015143204bc27a86390bd60eb400c83bb0e0224bc3b5888d06ca00f46c443bb80b6006483d82b71c950e960588ab2837f00643158ddd0b4e0f1c2a3835907421da43d5914b1b7e088c0108141074a1c0438187050ef21ee424d8515037e37dc22784cb02b2252438584ab1bfa0e4c3348344837f151c1d087ff00320f4c0df845f1bfa19a426b9264874b016c00c88ad20f60adc0a78df71b5a0f4c374892908bd0e8602d80191eaa1d3483d83d31bed0ae60a881b484fb0a0423842698a02325a12bc5c708e616dc287407b8116053403d4255811602f401a41fb8d5243ca0f4c03d216905f602780d920220f7a089c67d2252461a05cc03d0c4a0d9202ac2a30a56091200cc3bb22760062018c54b0fa5006602a8019006202e47e9890f0efa01540898031076204f409885431c410156622801983d200640be81e9003200c402a83691abe09a411185a704260e145d1417d9aee00c43f5878b147a05f46af41e980620fcc0189147025e044c00c825519ee07a46b5813710e629aa0f4c03100aa088c02081e88227044c61b80308227016c00c803100aa044c6b9804107e6088c8738d9503d3169c0f441138032044c0fd82571aed07ee00c811303f609a667b8d7883f7006408983bb0a8e169c0fd83d7230a134c6ba81bf1af507ee00c8113006204fc3c58789147a3d543a680931eb20f4c0fd83c31ae9095e01883bb1fa204fc7884113994a00c200cc0190062044c8bf813f027a04c475381d582363882089c0191d7e239c018401999ee02d40188019022604f40594113816a006401883f303aa02e412b88ad02261c0212bc14f02a2248c71c41d5816a006401883f301723bbc26a8b9d0f16044e51e877d012500660188019025e044c0ea813d02623ab4018825510e638b20eac01902260c740184113806204f402d85a70a8e37540894019806200648a38ead00620eec15c401980aa00c40ea83b12026451c02d8dd504d207cc71b872f042600620f9c26908c20f4c156827c83ab00c48a3805b0b4e151c6ea81d51dda0f4c0df874d04ae3bca0eac031012e016c2d385470f92375444a8789029e3d543ba81f30e9a3d6424d80bd073e08ac0ea431d827e04f476442698a8e0ec413480068593084c80f42b984262a120e4c13d1d4d05b620785ca806333dc0b680310172212c0a7815106a905b602d8031017205b44258dd5029e05444918db0832f3754703416d87a600c423084db235903ce27d8196800f151c1d8808b08ce051c49180bd04b611bc0b380f301de001c13d90bb074100c6018805b01720c74018805b01720eec1ac8c511fa222546ea90e71b6a1e2c3c4814f02aa3824236892f0eea2e8424d84030a3207043748fd91bae24a409784bd18ea31dc70484df1c2237947b484868063016c05c83bb06b207246ea816d18ca) (ReplayFast.packedGroup 6 0x3c02780d91b5e10c421b83f90b9604e41f188f282732a74547830f05ea2b0c3df8aa481b72a3454d830f05ea2adc3df8aa2807702f402782ff044600b406d80d303ba108c1bd802500c641dc0dc4017801e005c920803a81230b7c19b8262807734b46af8a251ac9005e1e8800f044601a405880950e5e133c04585470b4e448c17f87fd017a00ec0978091010e005c075d21104f502562d3823505be0cdc13340178116013c05e8597099e0ef41e885472246021c27a83d7002e1e2c07d8a3d1fa603ac6e54091877a053c1eb87891eaa1aba042c3d10a8e169c8918085046a0e52042ccc920fa3d1a01dc0bd009e1cbc01680db01a610d40ee84cf155d00b605e808b05120a1c6b6846f217641f413d8574802f0ef41eb88a5009e02f4069817d025e0fac0428fd31ba1003e0488007002e00b4044809505163c040078d7d007639f204ac095002e02440038e3f004239f410682db19e200b41da82251432030c7d08f0102c605645a14017805a03b400b40e592b23baa04ac9670059005e01682ff002d024601680ed000e024404a800f1aae00b402980b5018637547404091812a003c0038091197235ba048c02d016a0244061c3b50a8e02241e9825b03ea169c112912301850246003809501223c2401dc03b0c45024601683b5044a40540038095012213d41e084d501ca1cb43c883d681233acc048872e8187030c2bb8fcb1da9049e02581450c99025601680b5002f005c04483d10a8e169c89183b5044a417c76a82790aee17ac33080c3028a095a00bc08907a2151c2d39123076a089482f8ed504f215dc2f5866101861adc467801704ae17ac1e891231ada13ac4f582450f7e27ec07a8126805b064409c80071cfa00b45548e191b7e003c6ac803905d6169c010920900a604dc04a86f31eaa08140b683ac805b064409c8e71032204e400785a71b7e48247448dbf0042050c6ac8039011e1bdc3b6836509ea1bbc8908053016200b45598a6d106610f4215814d1d162afc1b784d71d2106460c881391bba064409c800f1ae2083c0f2803f121e1bdc3779120832304e4007823b035234ca0b7c64504720d240a79261062d04e6003816f0272003c6ab8dbd00720a3444d4139878244fc007816f032234ac05a813900a6169c5548da5205645046e1816d845605b20c8c13902de08dc0078d55001e02d45548d3f1aa604dc2d390a520ce1bcc27a88ff0322357211bc16f027208dc8a4890f0de63d5411b80b50b4e2aa470a8aa1172e08ac0b68e74846f169c1e883b10a8e49241058a19202a196c27a850f065e13ac3b4859d1eaa08ac550419b82b204f41b8416f82de003c5738cb91a5d05be0b7819b000e06a46ed419b846e066c09c816f077a2aa401d81e51d9a36a211bc2fb033705bc09c81a90b4e02d46f08dcb03ca06440c4820d09ea30920b6c28b00520f442a3912307620b7c2ce867d0a420c9c0b64191851600ac01483d10a8e448c1d885730cb6194c279816c814f014c053814f063d04e600781390336355469580410322356a0cdc139046e39cc2d38139046e0f046e080071cfe0f440078547033508de09c81fd046e09a60298dd4846f001c6de85a71b8636ec02983c107a2312c626803d227e4504053822b06560bc416f8dc90cd2134c1ee915b1a2a465c691879101c213fc27b81e703c214d41f687850ea21a8431e85ae83fb0f04866419ba27e2a84115859d0a46492410581fc8273003c09c819b046e08ec6b94237827205be01f83c100a6079439d903f15ea1bbc3c6816f173907f60588cb4833704e401f819192aa432209cc00f027234d4029873b0dda1dac8a58dde82731d7c0078d2f00861f243c5876b200d032e13e83448123014c0c8873a801f18ac048819b0272003c55480cc801f024485c81fd0122066c5548139001e38646df8e2b1d15003e0488139033607f40108aa907a201842d383831e8e100c00790a524121bec39680431152077c503400f9b5a37dc1e582db041a032c0078669050507f60fe809103362aa409c8e33026237720fec09103362aa409c80211c6637748a482bf07e1066e3158237027202441d0819b1bea392471590b91e31066e1d08237027202440cd82691c3238ac85c8e8a83370e8411b8357027202441e880610a8e36fc6d680430a02281c19290b90706077c12e82431bee3d1c3b0859f0796132c20187270cd212a438880cb001607f40cd418f831e0d721d0c09107a201842a385a706ba3de4190818e846f18ac09c8e7101220f4409c8ddd1dc600fc864823721723b9211bc2370de50d9e1c18f46846f0e0c3b041398c56024485c83a106ce024411b8aa9078207b41dd81510262228409c832317390eee1e08e131c3604f40ac88a10f1d0e8604890b9012208dc55483671972370c6d28db9039b1e3c09981cc86cf024485c8091046e0d9c55483a1078239d470a81590f1e04c445043a1955220a401f8a8324d6023a1b3c0912172024411b8aa91b5237846e58151026623fc1928a070e3e093c1b88bf71bcd0c960308820846f024485c8237064a0d9c1d0878b0f1e1cbc749813d15ed0e8651e876b214a452c1bc43679b820bec6ff4325846e0244512832486bb011c12a432587a20e0c3e4878b0f121dac3b0914b1b8508de04890b9046d0a0e11582de846f08dc6ef8ea71dda)) (q (ReplayFast.packedGroup 6 0xb5c2384055802e169c07c402f80360ed48094029807a465a012c3b51915006e0078007002e12dc01d85470ace15bc282850700360aac1e98a9f0cfa448c8c38029081e198200dc007002e12dc01d8567001e013c2b8850509ea151c017862b03e2098c1358235046643cc54f839f0746009403880770f7e006c02a8653012a1f4c0338425091a100204accd519e633e462d80411d5d019e28287d3230e11141f3827b01b101562718063017603d200dc04f0ae2141c27a84b70c020b5c421801b1416194c7ae82f701c9006e16b84370856006c07740258ae2159c0f8804f096e2a540869083004a06e416b8026805f001c00b84b70076159c0078385005e03ac32981eb0a8e025415282a700aa019c8c383a3017e06c2017c00f002e0e1400384b70076159c2b8854704c608d411990f3153e0e7c3df802705ae210c00d802d141604b43978d61004200bc7114095802e038c2b390f30b36090c559402d805a0252081c297004d00ee007803b0b4e088c2ba403b8b4e003c01d83d3002e151c8918113153d00ee0078223007503c6078844881df47dc84b40e985460cdc19981f28077003c07485a50a8e21a48918575002e44dc0778675230e01541cd8103009200ec1a881071e62167409cc0bf058900ee007801701d216942ba913701de24a42a388692246040c33a918700aa0ed41cd84f517ee001c072803b017e0a1c09c416d859a02fc09ccf3104f5040e07485a5002e44dc1da80f9870a0e92077c547072615a454f40c998b633546798cf5019233e2074c017001e001c2a385a704462e3c4348575076a0ec489184f50a0e015454f868501de138c03180e901f2041c081859c820f003c1118233048e073a081c5050a520a5c1a940f9948a03d67838f0f1be63b840648f1281d303a407240ef801e005c1c285a7171e0ec4075c4e300c62f9206dc0db01c903a616b8747007503960108dcd1d661cbc75180c98082326a00bc0170762003c1e885470b4e404c891800f0a0e0ec43fe83d10a8e2e3c17f8653206a118c8c387d30052410a031c06309b2134452a40c782b2054471b409188d22a62031c8f324cd00be1de913f172d00b60168bd8802f003c0638507002e0ed404487fd07a2151c2d38b8f05fe448c13c85cb1f9602fc031828704f600bc83e4063801e02240268507076a0f445c7827905fe1ff42a385a72246172c05f859720be0f9411380d900c606c404886de80c70f442a385a7224601341138f93004a018c0dc9077048619ec16f40c7802e0ed4809800e812b2e7c5c982ed1731021e063801b803641ca042cbcd17920be45ef403580824022016c30105de2f12011c809085a0bcc1828a96802f0f442a385a722460bfc00782230ffa00b4011814d011602f40278597002e03440648289050e35b483e828f0aea021c0c88cc9207a172c32782d706b5005e0078023029a022c05e802d07a2151c2d3912305fe00d40b68a07001e008c027822305fe0f442a385a72246053405e802d011600d40b681b90b2e456400782230b4e0bfc1e885472246008c0a680bd005a022c01a816d002e04bc02781b9004a165c0f784f507d602146ee8ee3161e3b92042d0671bea37dc0f48d32806b003c011814d0116013c05e8597025e00b400b802107a2151c2d3912305fe088c3fe85751ed606ec0438191055e07c404280e902fa02c46d783f908620fac2e581390c9e00d41c680e4806b37d40df8df6805b0f4404a402b816209aa011c3d1012a003c00b802107a2151c2d3912305fe088c3fe8023005600d4016828713663e7c83e827b236a21f443a82ef11023e0435587e703b203aa01ac00f009e088c17f83d10a8e169c891802301a6077403286de8057003c11182ff07a2151c2d391230046013c00b8021202603d47b5839b136641f407c8597006a0584074808507be03bc21b81a1005502ee6058c070d2a2f6a017c5a7046a0b7c33d8fae80572bac5988b3a802f005c00783d1012a3e7c0a683290a8e169c89182ff04460794011802f0176080403081f1020e040c07c80eb246200ac7e240bb801e088c17f83d10a8e169c89180950046013c3fb816920fa0aa420d80e901de02147dc81a7035e0dcc0fa402f82c60812011c04f004600bc05d907703720a1c15792311f890816920820185fe02c440280f902da0a1c13582d122390796007804f07a2025400b814d0a8e169c89182ff0446404c7b590db073641f40f28597006a03e41578163010a332407480ef1f7206840fad0b9016209ac2188fff1f01079605d925e81f3013c2cb80ea812b003c1118095012207c405840eb855e41f420b86df01f1005e007801703ca022c1e885470b4e448c17f804f017a165c0c880eb001e0bfc1e885470b4e448c045801703ca02f40278597032205b411181b9004a42e40f7403b80762e541988bcb05ea2f3a0f7c0bd08da0bfc1e880b104d609940f786e501b2165421887e483df11b41e886791f2e0cf40ae8c1e832302f41118f6b032107962d3823502be0f820c8d24d010d05b60f7907d036103d61008574802f003c92080168123169c11a809080770d0c5e38b94802f003c045804f017a165c00b83d10a8e169c89182ff04461ff40588095007605b414380c901a241f4157825504f606842ba808704d603d47c082e30d8611120b6c6df01b6) (ReplayFast.packedGroup 6 0x1e4c39291d7030101de3978e090093010409e8049011d00ee1a484d91bc23bdc12687930e4a00ea039c015000e1364397834900ee01ec039813d026636c2039c72f069201cc6d880bf89b2054446c824c80e70104039407b9c12396c8aa86f90e4605448054077869213646f08ef7049a1e4c39280c7201501c68528067947a1e2c8754035802a1a2c003806309c600d411280671e32049c3158d89000e3c8c7128e4b026a1cbc32284830f560f342894067844a049c315804b0e5e428c1a4806717b6091c1178bbe80cf396c8608d9a806b1a2c031801500e200d47728f191bee010409f910d0df61be43ac87230e5e1914804844d017a084c0b7403580e21a2c2718063002a001c01a872f06922f6c03380771bfe31b43228c090e920504595866d06922f6c3458019049a2afc0db878b0f260964123844d125e1c945c08bbf165e121c11c81850b06071414c82b105a60b441f580e11806112c2068bfc80ef2afc1298213175501c634584e300c600540eb814d165500d677b8e091e5e01048648a3d0f160f7200ac03501da0052024c6f90e4600ee8eb900a802b001c00a80350076008403b866b06920ec4268868b00ce01ec05f82230092475c03840bf8762001c2e4815900e101ee003802100ee19ac34580cd02b2058c05f820b00f636b422c82db11be150439e87bc817f0ec42e48b4b15be12342bc8b5f05d20bf45a640bb880614541bf4077869213446fd813d214a1be4391900b029e054c4918e4e8077005434580071dd219ac01083490076056403b403b802a1a2c26880071dd219ac010834900cd00d600a802106921a2c27184d1000e00d41da82250b9200ec78e866b17ba05640cf8b5680771a2c00380210692134401d81410c56001c0428d8c806b02ec00a802106921a2c27184d1000e00ec26880071e3a37ec22781410c8a00d205dc01500420d2434584e309a2001c01d8ee8810b056445c908506e100ee3358066802b00ec076803b0762005434580070176030c1058223017e1a1c344862f23761d0414a8573199a02144cd8db8810b0d2404240c387621a2c00385c9017f19ac3458159017e01c41a48c4e81770ef426683db1baa05643c9805100a61c9469d8dd706920dc40c1812f026603ec1aa8db5008e3ea45058339017a0256147911d20a101de03891bb061a2d3a038cb5d033e2f8201dc0150d16001c27184cd0d1600ec2668a11012a01dc3158e031bae05640a08071047102561de84cd07ae170c3c44077877a13346b58d3b1b2a0d240a083b5044a113c0ac83c30301005603b83b1077a13343458007012a02ec00a83db0f1628f48a1820b0b9202fe1de84cd07b61e243c18f55003219ac3458dd502b2015c02c8b5d225a12ac2568a0b237208c422b85ff08162f843d2834b0ea102ee03b8095077a13341ed87890f263d543c187251172442c0cd81d51abd02562668007017601041de84cd000e0f6c4538789027a04c47aa8e2d1172046c04a40bb877a0f6c0ac88a1027a3ab204acd6b00f7066c09e895080ef1334345800709c601dc01dc66b181646ec3a0803b148901de1de84cd000e01dc020831d114d01de1de8ef1230a056409f88a080e31eb44a44067981646ec5ed40558a820daa024c62f0d021d04585403b8d0e1a0414a85b304d900ce09a82b8805f0f4c161402d879e11fa015c3b11345009e1d88326804b00e4399401d8092007200dc2111279005e0458290801f08443b34007800e005c25b803b0036193c2d2800f0a8e009c044804d004a18ac1c2802b00660b8c016402b801e005c013862b070a3e4c00384b70076006c32c80c30a8e1694012804d0112068c071824323fe06ac2cd9077050207ec015402d800e005c013862b001e12dc01d801b0cb2030c2a385a5004a0e1402690610112088c327826300662a5411a86bb0d4a461c3df8a9f17ca0e7c017802d01a20b3405f83e9246203dc13d402f8e5e133c0104027801e088c0038017096e00ec00d85a50a8e009c355802f202e166416f830304823d7a017c01b004e001c00b84b700761aac171800f0c9e16942a384f5009e066454f802f074602ec04a801b000e005c25b803b0d56151c2d28a9f0746003c0278351069e193c8c381071e6204e42cd4027803616940078223004e405c0038017096e00ec32c805503e21f3418180ca8057039c07840278036169400b85470332003c0038017096e00ec27a82230036193c32c85a5005607c4131826b046a08cc3df80c901ca461c013807700e202fc1fc817d1f7609ea013c07b004e05b4016402b801e001c00b84b7007613d4111801b0cb216941c2802b035e038c8ff80b101b500ae007822300361694015401b800e005c25b803b001e006c1718067076a3e4c12f862b202609641c280e902060d4a05dc4b7070a00ce54a802710da461c05f803280cf019c1e9801b000e005c25b800f0a8e169c1118b33224602ec02481f1020e3e042ce8303037102ee2d38067000e005c25b803b00360b8c00783850176446c12c8ab28177151c28285070ade271c15540678036003c2a385a7044601540f88067202e06ec5998f8080cf003c0f880490446169c00d8007002e12dc01d84f501d243cc7c081b90606166c04a8106805f038c120859a8037003c017801b002e003c2d3822300aa07c43e681bb0606)))) (q (q (q (ReplayFast.packedGroup 6 0x11841e08053227e3e3c0a780b109b60c7c012838502e62aba07acb111229029e0c680290032047c07a83c1227e029a07acdf1000e06c203ec53f027500d627d8a688053062c014807d00f206340298007009603d462887c91baa39643c580350f1903d601e80530782001c1ab80f509aa314431a87c902aa055c8ad8c8d19221e2c07f913f0ed607048a0836306ca0a7c11683ed09ee070a0c6cc6f00f1062e014807d00f2014c1e08007007a0634827818a831b0f0400380f518de395489f909c81eb0f0401e90d1029e1bfc7c780fb0e023f0c1884029805201f403c80f5023e014c62887c91baa396c3c5885d0f1903d603c807d00520bfc637811f01ea08941da803d0032022402589670d6e31443e48e45192a1e340d483cf082644a43778e1f034a461c7b2845b04e503d662886351a4a3972014c02900a6047c07a418b9baa3cb207acdd51e5d00a603c807d078231bc01481aa814707ac0c54029803206bc07a8225009a028c01484f503be06f40c589b7031a308a07ac1a9023e3a5a03ec07901ea01f40dfc00707e501f607a800700f201f463781be80fb01e407a8007076e00f417f81d500fa31cc0d484d518a237148ad8db301f644a405e8daf04e101f603e807883ab03d40038079007a481c700414985b6084c1c340f5986e047c00c80f500f200f41e08e031be2383402981a91b8e088c18c84d51fa2314431a8dd506c60d948ad878d1b6a053c70483eb09ea03ec02786ef011602f423691670dd20f3c2098f6523ee36bc7da84c281eb01e487d92571c0601f67c288bd0f9101e603e80f51ae601e41d982ff078207d40038d7703aa35d43c78dd50f161e24006881d0a7e0b3c7368d551a8605244e941d5803235bc0fd81d51a8507ee1d980071aee00646b7808904ee0f046af81d700a216420fac07d1af207d40f78d7483eb01f407a8d7300f200646b782ff03a707540e941ef82b2133c0c0cab522f9020e106808280f301f403c80191add01e603e82ff01ea35cc03c80071aee34bc0588181042e07bc6ba81f3899e375400088b483df0f04614831f082606dc1fe814f039606541a08d7b0dbe0f7c3e8812f114106060038d771aaa0924286803f043a2b1c45a85a909b235ea03ccd79030208bc0f783fd00f107be6a181512425060669781811af107a6108821500fd05ae0b5878e838b04c41bb407d81ea07140f483b30296274c03e83c12326031c65b41e98782014c6ea83d91dda1e247aa8f8f213a053c8688e3483cb311c05441dd80a6075e099815114723f520eac14908ce10441d983cf0826136c4ba8307120642bc13741d3876602241e7841308c20ab418f81b704b61fdc1a0838102c20aa427741c5986e03d46ef83c100a600646ed8dd507b237843c48dcf063d06fe1348e06837319a40dbc4db1df906c600c8dee835f047c78640eb8c0e03aa0d5c11f1e65069e1c4813b826a115409d41179a5a34a40098d3880b3050408b805882e33d540b841a38032360a0d0c1911a7106666288d4082e305640b88182832741c40e941658a8205920b8c5812259050e10f8170822f190416a407b843e01ea07ac14301ea064c1df8541033211540a8813515561c0438a87a90022045a0ccc1991aee259c6a1419b845e150423687630256053c16c8b0d155506666af8111877e04420c9c11f01eb03d46bc80071aee0f040888d5e8307113c67540f581ea014c0c987c881eb050c07a819b0306001c0cc90c31c71066e0a1801901ea066c1e081a102223a8a0d0c10f093a06841308634834315440cfc221009a11b404480bd028a3f64846846f0b2e057417285b30b8229042848f6a83370f0486182ca827704ec16d82151d95060e0c1819988da18d40a790ce81eb066407a800704d23bd20ccc2690e5e06461e0811081eb03d477b4183a18638ea0a1c1431a5e014c0c881831bc906461e081911b95050e0fe8d5f02860f040cd8d790332349a0cdcd5f000e35dc3be830a83330b243c541838782060a0c8c0070222378a0c1c22f21ee43aa0c0c4951aed05f632385030f7605f43b8838f206d05f63d887ba82f700646f5417191b60e3c03d416d8dc21c4c1c3416780323b6a0a9d0b91bc104e60b887c7071e26ac1ea412d803236f2089c64123c227ba086c4fb0a1a305a083c359078e40ea081c0191be1036e0a380da81ef100c07840f582b218d2078c06106cd01661e584cb089e45e402c87ab0a7233aa02cc159089e45e40a087ab0f663d543c18ceb0e4a41ec02b80ab095614f40c080590cde0cb41a340ef9f2a1da2075c60506fd03a61de8e6681cf04f475140e582c6031c53e40e3830e06e2070c92308ce022c027814708de0a4a06dcfd908de43140b340d1a1260c42065c7010155032600c8dda818700647854095817a391203dc1431efe05ea03bc3cb02f1012627e8e74807713f427d8e74806b051405e8eb4802b00d407680350762005401d8df70e5e0d2403b8049098a0ff4624404980923b9203bc015007637dc772872f027a429437987130df61b84725815100e7084c423403b806a00540038073011613643978349007601dc03d812f027a02f419c8923029e13d41df872f0692136400c824d1bda1e4c392818301f6028c69b804700c2282c04a40a3807a028a03dc015000e00d4039872f007613641a48077049a) (ReplayFast.packedGroup 6 0xf0400c8fd51c8101fe077800b022242e408984d514de01fc0058647028204e410581b318a2006470b4113801642e4077811709f600640898e7e81df045c08c800b2172064407741198032002c85c8ed8822f002c27481108167006475180b31c61044600590b902220f04731853f0032373410a8f828227010c36e4111801642e406440fd815e0ecc3ee40bf9b5602fc6f940ef80323a8a06ac3250015030662880191b5502ce1e080e2813b46ac04e87f2814f133c52d409d800a3d6a04dc67914e6166c1d483751ffd01e61e083d90f161dac1ab83ae805b119c0458147017a013c237859724de261406082ae805303bc1b24025993e1dc2005c02d004a3e3400540258052001c0128079029a001c0df8d3900ab085429f83c11cc63e0a015c679036d00a600c802500f200ac0d18d3100523582015c02500aa02746968d6b01361cbc016800b08ce01e40ac8aab0e023d5451e8789214a0934097802b03fd027617f8079004a00b402a809d07e634ec0f78d36813b027460e8d3b1a6e056455587011eaa1cd43c481f9049a063204ec13d214a28f43c580290f1e366a02ac00b00aa00b204dc495016501560db89292005002e0128079013a001c02a800b0e5e03a4059400b800e002c07e8d4a801704cc1e0809b05b6085429f800a8137001c0e68d9880ab027417f8025005a01541d980890032026c0538d60813702241d982770a6e001c00c80d51a8a353404d83c1042a354409d87d081ab02241d982770a6e001c00c813301aa36041e0821501c70b6c00540d581120ecc053400b82a20d343808fd5001600248168206813711841e982ad09ba06543ae85a90cf2106c20c81612342026a04ec2ff00f2009401680550032038c04e8d451b0603546b040e386ae038c6a08d6b0e5e133c22c8ad90096052c35b80b281c7038c6a78d4b02b204446a88ab50499044619d80fd81d23532071c3c102c60ecc1ab813301c6366c08f815108b21c7c81383711b3e368c112803081c704cc7c8814b13b608f40a8822f15ad02fe09980be813b0bfc01681d300ab0274003802500f2053400381bf00a9027603c8025013a35046968d6b22aa054455886f2813b02746948d3b01ab04cc16d8151022d02760c590a50de61c4c37d86e1013a084c08c40559a5234e416d853f09f6085407e8aad0ab100b6012807905fe035402a802d003235fc07180071b2604440748d908223001c0cf800702ad038e6ca80e303de3642071c145017a012c00c8d7f1876022c23690d108de057465d8d5b0442165c83b82af050e038c0cd402d80aa03540128079022200b426a8113029203a43974149878205041ab8155173a053c3c581e3219d044e00380b31b3205041e0815902a900b603c802501aa0154088846d000e006484689290292358405983c1005a067c27d81ff03d2044a0a4c14121a2053c1e08154822300940a4816d078204446cf8d6b1886310402c8d9a82233f443c4811102e21cba088c171022236620b6c149004a035402a801908da05b46cf8d831ad6191c1e78141017a051413a90bb061208540bfc099160905b606a805509aa43440a7818082ab13547e8878b0f261dac392817f01f60c441f58363000222520a4c0d512ce0156012807900aa34d4020922f214a1bdc3b68149000e44e46c941499a6a3654917807080ab009403c8055000e05240a6c3f31a59052600381bf0341015606a802500f20154696922f032d015603c802506ae05240a68d3b00aa34da0a6c141004a065c03c414988da052400c8d310826006469883cf1a7608bc2a083c109aa2e743c887890f9e3d542c49091155505260a0819681ab009406a8d491aca0b6c0d583c102a2045c6ca80071b2608540eb800b001206b208bc541045e2aac08ac7010e2a1cd407ad23502290356012807901aa045c00380f4822f13541e08c511a96353c717913c81ab009408b800701aa06440128198822f01e4012811718a235041e08d4f022235341da82250a8200646a283cf045e13540448357173a1e2c3c4804b0e6a1dac3a78f550d6e07e40d291411a7e1524028800106ca13d42098c2324aa09ca08bc14d004a06ac03c80b1022e35946a4815105b6055452c4117835605240038116829306ac0b64117822e34a47a68d4c822f13540a48d2d022e069c69c4149808242947a690e10df61bcc05986e10e2605220b6c16d1a52353c02083bf21c105b626a81af1a7635ac02090a505b6084c87086fb02da1bca0d7c357077e40a41eb40f58356035407a84d51da606643238ec681eb35246c880f5175d06ae14e8d65026635220d2c44d08aa096c1e78d44817f0d2405f419780e228946ca418d9a7a0fdc695418b826e29aa0abcd9314de356a0aac85514c1047e47f8d9a81eb23fc6c8409d9a52353c535807081370cd4369407588c20ec40db831f17e60ff407a4067809602240a291a701360e5c04e40318b56196493184e10af23b5403a849109da00c2014c21300ce450a012c025005203b4029811f004a00a403c8dd513b6088463781a91d35047e01491930049029e26d8461106e46344d381b6804b00a403c8025014e0fcc01e80532492082c18c836509ea498c6ea8007023e3ce480291608277190c8d840a7804a0f0403c803d00a6413c0cb8007023e37547044025805201e405383f30762)) (q (ReplayFast.packedGroup 6 0x155a10cc21922ba4072113c19f01ce044c7158110841f14fc0eb401f81d6007c09c420785b60082102c1ad022200ec010800f01cd08060a98071001e030a0ffc50d16a107f68f3819883f716d402c41e585b600ca0bfc64502d901f601081410c8e01f410a80eb08da073c0a280bd061242ec0bf41cf87a6005a091c151039d0386070835f200500161e6822f0246085c002800103c907d683280ea83e7056442041ef8276224404041ed994e00820f5c26504d60ccc0c941e9a10e3e3a0f1c7390e3246fa0eec22f1611075e3d487011fa905f60bd807d018104de10d817c80e704dc039416f828205ba0eac3cb074d074e629813882670f3409940e381c603aa0e7c15901a90736072807103ba0602099c22f1ee22eb2071c13301c5036e23380da822b053c0a88923032902ae0108195019a054416d8115015507261178f7103f1002e00589ba838b002c16041c380162c82066c00b0199070600583aa8363002c90441af801634620d6c00b1e4d06ae0058c32834f002c64441a58016344a0d1c00b1a11008600580208343002c62e419f801637ea0cdc00b18c106660058df8832f002c6994195801636b20c8c00b1bf906360058d1a8317002c6c5418180163a320bdc00b1e0505c60058f2082db002c794416b801637d20b3c00b1e3505960058f1e82c3002c78c4157801637da0aac00b1e49054e0058d88829b002c6b841498016336209dc00b1dcd04e60058ed6825b002c771411f80163b9208cc00b1dd5045e0058cda8227002c774411180163c8a081c00b1b1903f60058f1c81df002c79540eb801638ca074c00b1c99039e0058e4e81cb002c70c40d58016392a067c00b1c9103260058e508187002c6a340c1801638fa05fc00b1e0902ee0058f00816b002c6be40b3801639f2053c00b1bd1027e0058efe812b002c78340938016361a047c00b1b1d02060058e7080ff002c745407980163a42038c00b1ab101660058e88808b002c6df403b80163a3a018c00b1bb90066631800b808a002c92080710032016402283c1007602d4003800b1dbe010451282231e1a0ec40188f1709b21f4445381c5025e02548174071801600ec3158059008a00ec003800b03e2281c081405980b201e4020803b008a088c00581f1078230bc03890fd09ea04bc1f58109206501e602c80790102023c02c83c1045e01fa047c0190016349c3c78ed921723bb203cc019007602d41d88045044600c403c8059001607c41e083db038a281c08d8e30810304fc0e4407f8f161e2451e8f5512ba023a02cc05921d61e247aa807f09ea30bc0008cfe80ff43ac3c48f550f161cd403f803b008a088c005862b03e200643e68187140e05ec06081710a8208bc5558ded0412053c925407f807602d41d88045044600c4005862b03e20064503811b017e373202cc00b007618ac0649241008b0f0401d8007008a016403f804121c202040f68e968103011403f81ed008a01fc02c80190076001c0058e8521723a74715811b1c3d01fe02c8045001600ec31580071b8e040c85c82fb1c1101660228cbb00fe011400c83c10016016402090e11cfe42e474984cf06f2229a03fc0451976011403f80410782002c04090b901260c8c453813d0262046c7094093807616ac27080ce810300646538e6080ff011465d8059801600ec315812d217207bc6e14045801600ec3158019000e01146f28edf1cf242e40538ef6808b0f04022816500b101e600584cf09b23b8485c8ef880b3011400c83c1001639bc85c8e7502b21e3c450813d1cbd0116005803b0c5636ec005803b0c5601646f384d9019201841e090b9070637840ac866b049a1e443c487cf0f062ec40224059801600ec31580c9078201646ef8fd10f1205c40a94059801600ec31580c9217201646f0820b1335016601d80b500930ec4018403b80920fcc01d405582a23d5a028c26500fe09aa01dc01900a2002c01d8059015e088407e83b90186314402a4059801601440f8803b140e06c202ac1b31c85014602883f3009101460058055015e006402887c90f161dac06a80490076452c74140518016014402c80558076002c02481b12172381c62c809280a3002c01d80c309d206c2024c03b0016006476e8049248239da024c03b0016006476e90b91dea133c01d804914b6378a024c00b0076006402c8edc8077002c01d81f10092281c005403b80760f048f7805100aa01240058121007601e40f98e7480f3002c030838301d60f048778a3d0f161f4437d84c1007e224427e88b50abe1e3c26286391df23bdc07880650b52105c7cb82b480ab002c85c804880a300ec0468b24809300ec1e091ef0076085c00c83c101ce2a12022c585017612b201dc051007603a402a872e8077014403c803b0092011203fc2350466073a022c00b015e0ee40b380190089012601d80fd001500ee024800b0032143401d804500b302bc1924045999e334c76c80591d4500ee00580af0032011476d803b1dda13540308383158e2af40408251232a2dda024c3b30016143402280af067e462404f812f02c6031c1058a7b0092133c53c84e1091a2a042a980e5016616b41e88b7680f3002c03c81f10032281c6ed407980a236ec0b58de0803b02bc16e82210039014608b811101de01fc03c800b21720884057810903663f7c02883c1227e) (ReplayFast.packedGroup 6 0x6fc000402d930a0414442400f800e003a00bc13d1075003e000800f002e00b46688c27078e111c670883a805b07dc00740178242003e00b800f0001005e0198017225200040468047021204ec08b8139003e0edc096809701d602f4138802d12c60ffc6d780d90a1a08a411b85ef1765007e000811b005a007a019c3f3000100b6046877c802f0004010813d07e604ec09c811f043e07ca007c08d01f1000e0a980c302b60672000c007000200c40019193025a0f4c09d853f001e03ac0a881350042070c03e82150c8e038c01984c512b226bc09c81190686104c33c85a90c9625aa007d193025a0f4c61e81170276434400b815d0732076408c895900f9000e09d811f005a0204001814d11721c04497803501d6003c0104035823e02dc00d812c800704ec0578f9100ce000c096402d823e08844ed853f025a00a60c187ab003745e40104003846a0082000c0070002000c8c9801b00a600f4016802901d2059c0a881a90302088401082db071600cc38b87190e2605ec377876d0e0a1c7c0378365014a08e40ef84f5045605b44db84df0b52026c3f24029a32600b401a80cf1f0a1dc43b486e10e2600a201ac0211f0a1dc42608786805b012c0fb8145017a43440a7815f02ba00b40d2801d035205ec0c08413039600be36f8fc0805b43440ae815f029e02f40a2804b232607dc1e9801d005a104c0e5836f005e00840e786670282191c1cc8a7101322c1410d8b3d0496097c8998b1b0dbe0abc1a480d3050e01e2017c1a30dbe0abc0d480d3050e0162016c03d013e3e1427d87691eaa3e3c01083890141007602986eb1159006e0018001232600b400d818b01d2059c85c817b03ca008200dc01b2326024c061813508aa13ec01086470186002c29f82150e7a1f2c2ae401ba172464c00d85a90cce0714010802f003a027c0be84d7012900768c980af004216a401a83c7047642e40fb823309ae45cc0568ac3015e042485c83d303e20b8400e82211fbe0e5c1cc8431023a021c02f805d055a042c29581db1e6100d611d80cf02ca0d2410a80f30eb624e200dc0af217200848c981f7006a0b1c02884fb011e02cc060809f0c8e0b6c00d408f89f6143401083c703f6023c23b87770ed6452c056c01301c9023e01086470cce08cc26b8c0080a302bc02840358042137c333823b15a900be05782dd006900b60008003005e00b40c5402f88da051423780bd025600bc056402da1a20574236814508de02f4025919303ee00b4047802f0356024c05a841303961b7c157831101a60fac143802100e2050409b402fa17200ba047d0d102ba11b40a2846f017a04ac025919303ee02b40d58093016a104c0e5836f0dbe0abc04780d30c82199c143810c815b0f4c85c80c4805b43440a7814523260da4056802d0b52036c017c46d028a11bc05e812b009604240d982dd20a20b9411f8297005d036e04784fb00b60f1c29f822d1ff61f02016d193028a02b41b490d102ba11b423780bd025607dc1e9802d058e03141c280db011e07641cc801681b7135c5f240c5867e0e6417289290b823ada056c09305ba0932016d0d102ba11b40a2846f017a04ac8c981f709be00b406280ad070a023c320866717e902b605780ac818b024c11e80ad83a210c4062402d8b760b92001c02d000600f40cc816b09f614fc01080a18c8e0912016c00300020f4c23084db12060ff40fb8199022a02ec27d81a90ee21da444f80450dc21c4c053802d032a00a605080208007000401480db032e06640b58195217213ec22a8151014e0f1c02d81fd0e021ddc056849b045614541ce819124b21eac3d787130eda000c92340db8002136c01481972172029c0ca83d308c20f1c0cc84fb0342066c15b91090e021c0c3e0876903fa1de41b0838f0936155c28c8284805307dc0008029017a44a40cb819900320edc08482711b5e29bc02240298236065a000c00700520004010812901ee05c406d80d481ef22e43808715049203da094c021009600f405b8145017a04a40b884fb048d04a602986eb1171041e1cb90ba81ef46fc074406991721c041e5803d00d2276c11081cd0a0604a206dcf850ee21da43708713014102ee7c2819880c70d5c7f74029800200a40298157033205ac83d83cb0e020d5c8e981568053055c0cc81150ede1aba000c00701b603dc031818b0126054c22783cb06ae474c380907b000200a2031c0af064a019c010812302c602ec2d484e300c6199c5aa823b02fe059a05dc0af00ce0714057802103ee02ec0d2817101d246fc38b876d229601440c040bb8042094c06a80bb020e0582129c02106ae0f2c1c8825280a3088402842538182033c29f905281ef036c0cb816b02ae113c1e5819906ae3fd40ac83cb0e021edc456854d01ee029a0ffca0704ba0c9206dc3fd01b607fc7c8814b076602bc4e9818b0403080401041ff87fa036c0b18123032e055c0ca819904a6029c503838303e231640ff425386ae122206dc0b701b6065a128c15d082900a627d8028849b07ec01042498e1a1c0445c41d98cf216a41e9859f03b248c47cb86130e9501460f88050848f0584323853f048b08548ee42419d52047a11ec093015e05aa11dc6430c8e059211bc4fb09fa020211ac11f01d60f2c00941fb83f604b2119c095020e0322118c53f042e190446a422d8c82))) (q (q (ReplayFast.packedGroup 6 0xae01580c0805b000401681130002001c315810300a600f40c682ff044a0ed423a9129024e039c01081c502a20b6c1c581b50e2e1c4c1c486ef0eda1c7c01c806f00da0d9411c803b03be03ec27a80ef1f6236bc2d590548073062410682db231e0e2a016c0070c5608941e6822f0a8200b40a683570072049c061403982a21ea4065402d845e0f34003822500a602a43808715024e00b407581c3071500b61e68541045e014c0548701000e08940938735004207e402590a322521c0c377876b000200b417f862b076a02241ab803d03ae03941b2806f09ea077c0dd80a3136e3ec40de828923ee061c82a8c230406082412f824b070a0bbc5db403583f20082016c62b044a045c0d5835700a6075c09381a6800f0004002819f005a06640188007006a011401c8c2b014d00e600290b90352065a01ac4df000a00d405390b9016216ac11183cf009e0004002819f079a0064249822f0a8202ac045846d017a3214128815f20ee07aa003c0050322135c01081410c8a001c38087030e0a24bc39a87570e46120c2268455032a02f43bc80050322008432283490282010401c84d7005a06640188001033e005c01f8197030a05bc11c80fb029e1ba416c831504fe230c64e8044800f00140c880210c8a050426b8001033e0f3402a87550f56120c22a819500a202f400281910c8a0d240a080412172042402380a701b209fc18a82d90dd2053c00340558eea0014000819f079a00fc028cf3b032d0106002819100620fac01082bb0f561ebc3ba876d007e45c40cb403f800200140cf90b914c6029a01cc005005a06640188191006a029c85c8197007a014c0588413079e13d4000819f079a006424981a1093a008432281a906ca02e4022876903be079c0f080911eaa037c8c080570536103455d4035800a0004629819e805b00140188001000a067c29c8551079a0d5c01a819700a602ec01684fb0ee21da41e7841309823f8c92984df032100d60028001033e42e4016c005014e0f340164033832e42e4053402d94c61a0c3bb4017800a088c0fc8044800b001401983cd0afe00b400b8039007e024c03a83b109b60ff405a8c4900b6030c01a814c807f00e40168017000a00cc2bf803f00ea1194096403f80a600b400b800500660f3401f83b109b60ff46248041018200d409c404198a600ca01fc03900661dec04f4039807e00ca002c00507e604ea01ac131006900de7f191ca800b0014019c037005a005c000803301fa008c08180750c3606b201bc02d002e000401980fd09b60ff40118103007202fc83280e718920ec41f94033804600040168103006e06bc00b849d221a04fc37986f71eaa1dd43778033017e0f1c4568ba1129a29248c0805722d60e348b280ff038e035a019c001005a040c011910d0dee1db40198f85035900ce09f802d002e0f3c00084130046040c02988eb007640fc833804f03be13d4028822308b900b6000802d0082281c0ef81f1004600cc01d4041800200b40898041000200b405f805b078e4194073811b017a03f4010831d221a05e41098f570df61bcc37c8111029e1d643ba872308da1ba40b7892901de137c25e840306d900b6016803f0042329c096403f879a08bc2a081b1013900b601f81ed03e2281c08d813901d60adc0a8802c807f015402e90b9140e07fc1278061010207bc01f805e80c3017485c811b00c20394715807e80c3046c02e8a072172010402a824f03fe224402f81711c5603a202fc11b0242023400a804900420334064821902a9017608d805d007e0a840fa813880bb02040598dd301c9015602a8325023601740468021019a429457b86f3216202ca02ec055064a046c1e6813901d6020402d813102a205da02ac3250212046c04681f11fbe03340e9805187e6419c1119220806b010402a402d8e021c5439a80730041005e00b8035005a119408f4017806a00b41e68159002e008201ac02d0a8208bc0a9815908f2238c3808071147a1cd40a68e2b221a030c0708092805b008c000805101fa00d4000805302220ff40468227106600b402781c080a300d4000803900a601dc08840358002040a019c501118d009e01390568057030c85c80d480470004089401f835a03a40c0845505b6264c189400f8796369c0314007856622b2000c00f003e00cc01a814d0002023408b8149187a01440588007025a017c0104007800e104c0e583fd09b600ac0db831f0cfa19fc36f844505ae037401081250f3a0b9c0114035800200cc02e803480bf432c37c8f7d0dee1bbc3798f550df61d6409f803900a6087c32388db07120e3c41d918100ae01ec242817502e60c6c03585e11405017608f805111721c0451e920c806b007c019814c803f007c01a8051800e04ea01ac01f001e03c42018a0707060c94030810921720f440008035018e058c2a89083010208dc127850d043a2d2201ac3832172046c120812c803f003c000801f01e2100c1c190b907a2001c0b88ea91c56059c08d80e8803f1544007838300ca0c840308a07064a42e400081f1049e143427d818f02c6048c10b8b48801f00cc09c8001001e001c52f808d003e053405883850072419407585a9023200d4118812c806b051c532813d0041007e0198001003e04b4007800714be16a408c89590069007e0198007003d00d60a180208067) (ReplayFast.packedGroup 5 0x400180fd045e0f3402980a90e021cd438a9061025e259c067815105b608bc2a080f4801f11e4006c7050f721c1c3e783cd0cd613440ac8bb1079100260c0800300b200140768044800f002c3e28f8480070014001800702ae113c00d83cd001241140028003000e055c0ac801b079a41e2004c00500060d5c018400380420504006804b00360f3400185390c8e0024029800f045e085409980a9015a1c041109001103a1cd4578855d217a090c7c5400f801a000c004804b017a014c00d8539003a191c0078215026601fc11089d3020e2c12007c2ff0112006c000876308da057c0ae816921760b942dd80108013006c29c801d0c8e012c17f80890002002405e800f0356054c3b1846d02be057485d801183260772007c0af0611002600d8539003a00240074003801a000c000802d02e20564008818b015e0b74033801e8023000c01681710996056400d83cd117207a438080fb125e0344016817111721c0438a91d501d100360018145001a006c2a0822f028a0f34009801d001e014c05481010e01003e1e2802a801b006c2a083cd01d200b48ea81710e3a0092005c4fb242d0026011800d079a0044011400380961544112862b0d6e0084093812f0006014c2a8801b079a08bc2a080a90e021c548ea802d001d000e00d83cd0186002c0a8802d08aa08bc00180090369003e06a800f01d50096031813a8047115429c83cd03ae16fc004871d248d00768bc81830f5500460088c928037000400e81ad0036039c0028967033d007629f8001003a00a4088401d804a000400d80e700460f2c00e40238002006c0738023003b04440008005033e0884236804d011206342b090d1017a05140d9846f029e05740818113003a02fc2cb802e8047008c0a080208047008c000801b01ce00140cf81452001008e000801b01ce00140cf80af02060564265805303d20af4850401b840e000400d83cb022200b41c5871b09821e1c010401b8002115400d8111005a008c0818053213a1c0464980111fe9008e000801b022200b485c80bf00b60d64107401b800204d4002819f0072040c01183b5035a0df400d40238002008c00282e1033d00e609a8053040e0752011c023007200940878001040900e6000803b000a067c31581a9020500960118001007600b429f802501ce00e40104025805a000401d82110312010c281800708da009484689cf05b209fc3959100804b00b4000803b04220624236800707d6423408982d9004a1eea016c02d007a05ec0008c53035900f6000802d035a150411783cd000e42e40c5805301521c04381876b0dde04ec1ab803d03ae0d8c83582bd01d1)) (q (ReplayFast.packedGroup 4 0x1c043b58f850011003e007800b000604b41248008801f0ff4273814b0766127400480010aa2274c10283fd09ce00844ed820b0796002429c80e307fa139c00580090aa201a2005c0010006001400580fd012608f4192800d98a6027a005c00b093a00240a58f91016e02bc1d989d30401002e1e580090002000c002819f02d6065c29c811b032a00c422c835724361f0401080cd1bb247f417e800a80130024002800d001e0662008c00500a6016c019400f800a003c053805b0002067c1e681c90041003e001800502d600642498021001e00440ab81590002020c0cf401188220ec40138974801f00840028001000605ac0ca80cd00ea0014000819f0926000c0b58157001e064402481e3002d003e0028157010a065c0ff8014801b002400680ed0006003c3808735000200d407e400f800603b431580930002406407e400d800200240018167035a0034380873523663fc2006c00d0316000480c81ac801b000c27481668013002400680050332000c0b389db0012003400282210331003600880050926000c0b58223009206440078001033e150411783cd18a6029c1dc819700a627dc7f2800d0025003e00080050022067c1178493000605ac1118049032202c462980a72172003c0ab40138372055a008c02100060fbc7c98005047a) (q (ReplayFast.packedGroup 2 0xd5c00490b9032e104c1e784db0022000429c83cd0aa23f8c3b480ba80030004002819f001600040888007a326000e000800301fa000c0068003025a000c00581612172024c0298413079e002429c83cd06ae001c26f8036800f0024001800b02c242e404980210476001a005c005001e00c40ac800b0d5e) (ReplayFast.packedGroup 1 0x1800509d2001c00083cd0016054c79d800700160024380876b1f0a047a003c007000b00340008009000a0f14053400d800a000c00581570062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30627 : (runProg 6 (evenMask 217) (s30627,get4 s30627 0) p30627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h88 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s30627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4644,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u74 Z2162 74),Z5841,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7024,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z190,Z4146,Z190,Z190⟩,⟨Z1329,(R Z4782 u8 8),Z1329,Z1329⟩,⟨(R Z2351 u38 38),(R Z6250 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3258,Z7534,Z3258,Z3258⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4308,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1511,Z5097,Z1511,Z1511⟩,⟨(R u52 Z2557 52),Z6593,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3384,(R Z7771 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4502,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1817,(R Z5399 u56 56),Z1817,Z1817⟩,⟨Z2821,Z6853,Z2821,Z2821⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4010 u8 8) u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1133 88),Z4674,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z2252 108),Z5966,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3116 57),(R (R Z7343 u94 94) u98 98),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z298,Z4194,Z298,Z298⟩,⟨(R u91 Z1385 91),(R Z4838 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R Z6370 u104 104),Z2389,Z2389⟩,⟨(R Z3285 u56 56),Z7565,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z648,Z4360,Z648,Z648⟩,⟨(R u27 Z1559 27),(R Z5154 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,Z6654,Z2632,Z2632⟩,⟨Z3470,(R Z7809 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z911,Z4536,Z911,Z911⟩,⟨(R u101 Z1896 101),Z5462,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,Z6882,Z2857,Z2857⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4054,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1232 88),(R Z4710 u56 56),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2268 108),Z6021,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3172,Z7364,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1402 27),(R Z4886 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R Z6509 u94 94),Z2433,Z2433⟩,⟨Z3305,(R (R Z7710 u94 94) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z687 16),Z4416,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1598 91),(R Z5204 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6768 u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3564⟩,⟨⟨Z934,(R Z4568 u36 36),Z934,Z934⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5573 u56 56),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u121 Z2939 121),Z6953,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4106 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1248 88),(R Z4756 u8 8),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u101 Z2304 101),(R Z6071 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3207 u94 94),(R Z7513 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4276 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,Z5073,Z1470,Z1470⟩,⟨(R u108 Z2473 108),(R Z6550 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3326,(R Z7740 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4460,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5317 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2780,(R Z6830 u94 94),Z2780,Z2780⟩,Z3615⟩,⟨⟨(R u52 Z999 52),Z4604,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u57 Z2070 57),(R Z5749 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2956 57),(R Z6996 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4652,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2193 u44 44),(R Z5848 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3052,Z7029,Z3052,Z3052⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4160,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u74 Z1353 74),(R (R Z4795 u8 8) u56 56),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2367,(R Z6264 u104 104),Z2367,Z2367⟩,⟨Z3263,(R Z7540 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4324,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1515,Z5113,Z1515,Z1515⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6608 u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3390,Z7782,Z3390,Z3390⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4510,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1880 37),Z5411,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2830 u56 56),(R Z6858 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4682,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2256 108),(R Z5992 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3136 121),(R Z7348 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4210,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1390 91),(R Z4846 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,Z6380,Z2404,Z2404⟩,⟨Z3293,(R (R Z7692 u94 94) u98 98),Z3293,Z3293⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨(R u27 Z1566 27),Z5171,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2644 u116 116),Z6715,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3489,(R Z7816 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z920,Z4544,Z920,Z920⟩,⟨(R u101 Z1901 101),Z5487,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u88 Z2894 88),(R Z6922 u98 98),(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1236 88),(R Z4718 u56 56),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2274 108),Z6040,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3179,(R Z7371 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z497 74),Z4248,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1422 91),(R Z4891 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,(R Z6525 u94 94),Z2438,Z2438⟩,⟨Z3309,(R Z7721 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z706,(R Z4430 u36 36),Z706,Z706⟩,⟨(R u16 Z1622 16),Z5216,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2732 101),Z6773,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3572⟩,⟨⟨(R u27 Z954 27),(R (R Z4576 u36 36) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),(R Z5604 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),Z6958,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3816⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,⟨(R u88 Z1252 88),(R Z4762 u8 8),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u101 Z2313 101),Z6079,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,(R Z7519 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z544 91),Z4284,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5083,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u57 Z2499 57),(R Z6564 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3341,(R (R Z7746 u98 98) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z776 u71 71),Z4468,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1765,(R Z5330 u36 36),Z1765,Z1765⟩,⟨Z2791,(R Z6836 u94 94),Z2791,Z2791⟩,Z3632⟩,⟨⟨(R Z1010 u24 24),Z4616,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2112,(R Z5774 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R Z7001 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1102 21),(R Z4659 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2198 108),Z5855,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3094 108),Z7036,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4174 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R Z4807 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,Z6283,Z2376,Z2376⟩,⟨Z3268,(R Z7545 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z621,(R Z4332 u36 36),Z621,Z621⟩,⟨Z1520,(R Z5128 u36 36),Z1520,Z1520⟩,⟨(R Z2592 u98 98),(R Z6619 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3437,Z7789,Z3437,Z3437⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5432,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2843,Z6869,Z2843,Z2843⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u8 8) u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1168 7),Z4690,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u108 Z2260 108),(R Z5998 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3144 121),(R Z7353 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4222,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1394,(R (R Z4863 u8 8) u36 36),Z1394,Z1394⟩,⟨Z2414,(R (R Z6494 u94 94) u98 98),Z2414,Z2414⟩,⟨Z3297,(R (R Z7697 u94 94) u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u16 Z673 16),Z4396,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1580 91),(R Z5179 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2651 52),Z6722,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3512,Z7836,Z3512,Z3512⟩⟩,⟨⟨Z925,Z4552,Z925,Z925⟩,⟨(R u101 Z1939 101),Z5496,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),Z6927,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨(R u88 Z1240 88),Z4726,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u37 Z2281 37),(R Z6058 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3187,(R Z7376 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u74 Z504 74),Z4256,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1426 91),(R Z4895 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2445 16),(R Z6534 u98 98),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3313,(R Z7726 u94 94),Z3313,Z3313⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4442,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨(R u88 Z1650 88),(R Z5271 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,Z6778,Z2753,Z2753⟩,Z3579⟩,⟨⟨(R u91 Z971 91),(R Z4584 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1996 101),Z5688,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2948 57),(R Z6986 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3825⟩⟩,⟨⟨⟨Z174,Z4124,Z174,Z174⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4766 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),Z6084,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R (R Z7523 u98 98) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,Z5088,Z1503,Z1503⟩,⟨(R u121 Z2529 121),(R Z6570 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,(R Z7757 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z783 16),Z4486,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1791,(R Z5373 u36 36),Z1791,Z1791⟩,⟨Z2797,(R (R Z6840 u98 98) u104 104),Z2797,Z2797⟩,Z3639⟩,⟨⟨(R u88 Z1027 88),Z4628,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2138 u44 44),(R Z5780 u36 36),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2980 121),Z7007,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z4666,Z1112,Z1112⟩,⟨Z2207,(R Z5863 u56 56),Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R Z7312 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z289,Z4184,Z289,Z289⟩,⟨(R u91 Z1381 91),(R Z4827 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R Z6358 u94 94),Z2380,Z2380⟩,⟨Z3276,Z7556,Z3276,Z3276⟩⟩,⟨⟨(R Z642 u5 5),Z4352,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1525,Z5137,Z1525,Z1525⟩,⟨(R u52 Z2597 52),(R Z6623 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3446,(R Z7803 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z901,Z4528,Z901,Z901⟩,⟨(R u101 Z1892 101),(R Z5444 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z6875,Z2853,Z2853⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4044 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),Z4702,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2264 108),Z6007,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3158,(R Z7359 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z429 u10 10),Z4230,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1398 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,(R (R Z6501 u94 94) u104 104),Z2429,Z2429⟩,⟨Z3301,(R Z7704 u94 94),Z3301,Z3301⟩⟩,⟨⟨Z680,(R Z4406 u56 56),Z680,Z680⟩,⟨(R u91 Z1591 91),Z5184,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),Z6728,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3522,Z7848,Z3522,Z3522⟩⟩,⟨⟨Z930,(R Z4560 u36 36),Z930,Z930⟩,⟨Z1958,(R Z5545 u36 36),Z1958,Z1958⟩,⟨(R u121 Z2934 121),(R Z6948 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1244 88),(R Z4751 u8 8),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u37 Z2291 37),Z6066,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,Z7389,Z3198,Z3198⟩⟩,⟨⟨(R u74 Z509 74),Z4266,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1447,Z5061,Z1447,Z1447⟩,⟨(R u16 Z2455 16),(R (R Z6539 u98 98) u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3317,(R Z7735 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4450,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5299 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6798 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3603⟩,⟨⟨(R u91 Z980 91),Z4596,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5713 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2952 57),(R Z6991 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3840⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4777 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2336,Z6100,Z2336,Z2336⟩,⟨Z3245,(R Z7529 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z560,(R Z4300 u56 56),Z560,Z560⟩,⟨Z1507,(R Z5092 u36 36),Z1507,Z1507⟩,⟨Z2548,Z6584,Z2548,Z2548⟩,⟨Z3376,(R Z7762 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z790 16),Z4494,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1812,(R (R Z5378 u36 36) u56 56),Z1812,Z1812⟩,⟨Z2803,(R Z6846 u98 98),Z2803,Z2803⟩,Z3645⟩,⟨⟨(R u21 Z1044 21),(R Z4636 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5786 u36 36),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4646,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2170,(R Z5843 u56 56),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7025,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z191,Z4148,Z191,Z191⟩,⟨(R Z1330 u10 10),(R (R Z4789 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2353 u38 38),(R Z6254 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3259,Z7536,Z3259,Z3259⟩⟩,⟨⟨(R u74 Z593 74),Z4310,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1512,Z5099,Z1512,Z1512⟩,⟨Z2560,Z6598,Z2560,Z2560⟩,⟨Z3385,(R Z7773 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4504,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u108 Z1853 108),(R Z5404 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2824,Z6854,Z2824,Z2824⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4012 u8 8) u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1134 88),Z4676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z2253 108),(R Z5985 u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3118 57),(R Z7344 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1387 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R Z6372 u104 104),Z2392,Z2392⟩,⟨(R Z3288 u56 56),(R (R Z7688 u94 94) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z656,Z4362,Z656,Z656⟩,⟨(R u27 Z1560 27),(R Z5155 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,Z6665,Z2639,Z2639⟩,⟨Z3472,(R Z7810 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z913,(R Z4538 u56 56),Z913,Z913⟩,⟨(R u101 Z1897 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z6883,Z2858,Z2858⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1233 88),(R Z4712 u56 56),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2269 108),Z6023,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,Z7367,Z3173,Z3173⟩⟩,⟨⟨(R u65 Z450 65),Z4242,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R Z4887 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R Z6510 u94 94),Z2434,Z2434⟩,⟨Z3306,(R (R Z7711 u94 94) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z691,Z4424,Z691,Z691⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6769 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3568⟩,⟨⟨Z935,(R Z4570 u36 36),Z935,Z935⟩,⟨(R u37 Z1969 37),Z5587,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),Z6954,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1249 88),(R Z4757 u8 8),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u101 Z2307 101),(R Z6072 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3208 u94 94),(R (R Z7514 u94 94) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u27 Z522 27),Z4278,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5076,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6552 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3331,(R (R Z7742 u98 98) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4462,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5321,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2781,(R (R Z6831 u94 94) u104 104),Z2781,Z2781⟩,Z3616⟩,⟨⟨Z1003,(R Z4608 u56 56),Z1003,Z1003⟩,⟨(R u57 Z2076 57),(R Z5758 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2973 121),(R Z6998 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3984 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z4654,Z1095,Z1095⟩,⟨(R Z2194 u44 44),(R Z5849 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u52 Z3070 52),Z7030,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4164,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1355 u94 94),(R Z4796 u8 8),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2368,Z6270,Z2368,Z2368⟩,⟨Z3264,(R Z7541 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4326,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1516,Z5115,Z1516,Z1516⟩,⟨(R Z2589 u116 116),(R Z6610 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3403,Z7784,Z3403,Z3403⟩⟩,⟨⟨(R u65 Z859 65),Z4512,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1882 37),(R Z5412 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2837,(R Z6860 u104 104),Z2837,Z2837⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨(R u108 Z2257 108),Z5993,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3137 121),(R Z7350 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4212,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1391 91),(R Z4847 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,Z6384,Z2406,Z2406⟩,⟨Z3294,(R (R Z7694 u94 94) u98 98),Z3294,Z3294⟩⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨(R u27 Z1570 27),(R Z5174 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2645 u116 116),Z6717,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3491,(R Z7817 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z922,Z4546,Z922,Z922⟩,⟨(R u101 Z1902 101),(R Z5490 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u88 Z2900 88),Z6923,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3742⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4082 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 Z1237 88),(R Z4720 u56 56),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u108 Z2275 108),Z6045,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3180,(R Z7372 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z498 74),Z4250,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1423 91),(R Z4892 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2439 16),(R Z6529 u94 94),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3310,(R Z7722 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u74 Z715 74),(R Z4432 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u16 Z1625 16),Z5221,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u101 Z2734 101),Z6774,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3574⟩,⟨⟨(R u91 Z964 91),(R Z4578 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5606,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u121 Z2945 121),(R (R Z6982 u94 94) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3817⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4116,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1253 88),(R Z4763 u8 8),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u101 Z2316 101),Z6080,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,(R Z7520 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z546 91),Z4286,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R Z5084 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6566 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,(R (R Z7747 u98 98) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z778 16),Z4470,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1786 u36 36),Z5334,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2792,(R Z6837 u94 94),Z2792,Z2792⟩,Z3633⟩,⟨⟨(R u88 Z1016 88),Z4622,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2117,(R (R Z5775 u36 36) u56 56),Z2117,Z2117⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3992 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1103 21),(R Z4660 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z2201 108),Z5856,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3097 108),(R Z7309 u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4176 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R Z4810 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z6285,Z2377,Z2377⟩,⟨Z3270,Z7552,Z3270,Z3270⟩⟩,⟨⟨Z628,Z4342,Z628,Z628⟩,⟨Z1521,Z5131,Z1521,Z1521⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6620 u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3441,Z7790,Z3441,Z3441⟩⟩,⟨⟨Z894,Z4522,Z894,Z894⟩,⟨(R u101 Z1889 101),(R Z5433 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2847,Z6871,Z2847,Z2847⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4038 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1181 88),Z4692,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2261 108),(R Z6000 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3149 121),(R (R Z7354 u98 98) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z406,Z4224,Z406,Z406⟩,⟨(R u27 Z1395 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2417,(R (R Z6496 u94 94) u98 98),Z2417,Z2417⟩,⟨Z3298,(R Z7699 u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z674 16),Z4398,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1584 91),Z5180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2656 52),(R Z6723 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3517,Z7840,Z3517,Z3517⟩⟩,⟨⟨Z926,(R Z4554 u36 36),Z926,Z926⟩,⟨(R u101 Z1940 101),Z5497,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),Z6929,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1241 88),Z4728,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u37 Z2284 37),(R Z6059 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3192,Z7383,Z3192,Z3192⟩⟩,⟨⟨(R u74 Z506 74),Z4258,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1427 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,(R Z6535 u98 98),Z2449,Z2449⟩,⟨Z3314,(R Z7731 u94 94),Z3314,Z3314⟩⟩,⟨⟨(R u16 Z728 16),Z4444,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5273 u36 36) u56 56),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2758,(R Z6795 u94 94),Z2758,Z2758⟩,Z3591⟩,⟨⟨(R u91 Z973 91),(R Z4586 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1998 101),Z5693,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),(R Z6987 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3830⟩⟩,⟨⟨⟨Z175,Z4126,Z175,Z175⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,Z6092,Z2325,Z2325⟩,⟨Z3237,(R Z7525 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z555 91),Z4294,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,Z5089,Z1504,Z1504⟩,⟨Z2537,(R Z6572 u104 104),Z2537,Z2537⟩,⟨Z3372,(R Z7758 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z784 16),Z4488,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1797,(R Z5375 u36 36),Z1797,Z1797⟩,⟨Z2800,(R Z6842 u98 98),Z2800,Z2800⟩,Z3641⟩,⟨⟨Z1029,Z4630,Z1029,Z1029⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z5783 u36 36) u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2981 121),Z7008,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z4668,Z1113,Z1113⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨(R u57 Z3110 57),Z7315,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z294,Z4186,Z294,Z294⟩,⟨(R u91 Z1382 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,Z6365,Z2381,Z2381⟩,⟨Z3277,Z7558,Z3277,Z3277⟩⟩,⟨⟨(R Z643 u5 5),(R Z4354 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1526,Z5146,Z1526,Z1526⟩,⟨(R u52 Z2600 52),(R Z6624 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3447,(R Z7805 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z906,Z4530,Z906,Z906⟩,⟨(R u101 Z1893 101),Z5451,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,Z6876,Z2854,Z2854⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1229 88),Z4704,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2265 108),Z6008,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3160,(R Z7360 u98 98),Z3160,Z3160⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4232,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1399 27),(R Z4881 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R (R Z6502 u94 94) u104 104),Z2430,Z2430⟩,⟨Z3302,(R (R Z7706 u94 94) u104 104),Z3302,Z3302⟩⟩,⟨⟨Z681,(R Z4408 u56 56),Z681,Z681⟩,⟨(R u91 Z1592 91),(R Z5187 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2706 37),Z6729,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3524⟩,⟨⟨Z931,(R Z4562 u36 36),Z931,Z931⟩,⟨(R u37 Z1959 37),(R Z5546 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R Z6949 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1245 88),(R Z4752 u8 8),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u37 Z2294 37),Z6068,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3201,Z7390,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z510 74),Z4270,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u21 Z1455 21),Z5065,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2462 108),(R (R Z6540 u98 98) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3319,(R Z7736 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z739 7),Z4452,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5307 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6800,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3604⟩,⟨⟨(R u91 Z982 91),Z4598,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2953 57),(R Z6992 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3841⟩⟩,⟨⟨⟨Z187,Z4140,Z187,Z187⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4778 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z6237,Z2341,Z2341⟩,⟨Z3246,(R Z7530 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z565,Z4302,Z565,Z565⟩,⟨Z1508,Z5093,Z1508,Z1508⟩,⟨(R u52 Z2553 52),Z6589,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3378,(R Z7766 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z793 16),Z4496,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1813,(R Z5379 u36 36),Z1813,Z1813⟩,⟨Z2804,(R Z6847 u98 98),Z2804,Z2804⟩,Z3649⟩,⟨⟨(R u21 Z1046 21),Z4638,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z2155 108),(R Z5787 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7014 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3978 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4648,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2181,Z5845,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7026,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z192,(R Z4150 u36 36),Z192,Z192⟩,⟨(R Z1331 u10 10),(R Z4793 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2354 u38 38),Z6258,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,Z7537,Z3260,Z3260⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4312,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1513,Z5100,Z1513,Z1513⟩,⟨Z2574,Z6600,Z2574,Z2574⟩,⟨Z3386,(R Z7774 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4506,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5408 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R Z2827 u56 56),Z6855,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4022 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1137 88),(R Z4678 u56 56),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z2254 108),(R Z5986 u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3123 57),(R (R Z7345 u94 94) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4198,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1388 91),(R Z4842 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6377,Z2401,Z2401⟩,⟨Z3291,(R (R (R Z7689 u94 94) u98 98) u104 104),Z3291,Z3291⟩⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R u27 Z1564 27),Z5159,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2641 u116 116),Z6678,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3475,(R Z7811 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z914,(R Z4540 u56 56),Z914,Z914⟩,⟨(R u101 Z1898 101),(R Z5470 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2887,Z6918,Z2887,Z2887⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1234 88),(R Z4714 u56 56),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2272 108),Z6026,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3174,Z7368,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z488 74),Z4244,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1404 27),(R Z4889 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R Z6512 u94 94),Z2435,Z2435⟩,⟨Z3307,(R Z7718 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u74 Z702 74),Z4426,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u16 Z1616 16),Z5214,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6770,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3569⟩,⟨⟨(R u27 Z941 27),(R Z4572 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),(R Z5594 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),Z6956,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1250 88),(R (R Z4758 u8 8) u36 36),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u101 Z2310 101),Z6077,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3209 u94 94),(R Z7516 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5078 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u57 Z2490 57),(R Z6561 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,(R (R Z7743 u98 98) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4464,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5322,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2784,(R Z6833 u94 94),Z2784,Z2784⟩,Z3619⟩,⟨⟨(R u52 Z1005 52),Z4610,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2096 121),(R (R Z5770 u36 36) u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),(R Z6999 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3986 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1100 21),Z4656,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2195 u44 44),(R Z5853 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3075 u44 44),Z7034,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z247,Z4166,Z247,Z247⟩,⟨(R u27 Z1365 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2371,Z6281,Z2371,Z2371⟩,⟨Z3265,(R Z7543 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u108 Z611 108),Z4328,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1517,Z5116,Z1517,Z1517⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6617 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3432,Z7785,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z866 65),(R Z4514 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1883 37),(R Z5421 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2839,(R Z6861 u104 104),Z2839,Z2839⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4686,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u108 Z2258 108),Z5994,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3138 121),(R Z7351 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4214 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1392 91),(R Z4857 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,Z6390,Z2407,Z2407⟩,⟨Z3295,(R (R Z7695 u94 94) u98 98),Z3295,Z3295⟩⟩,⟨⟨Z670,(R Z4384 u36 36),Z670,Z670⟩,⟨(R u27 Z1571 27),Z5177,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,(R Z6720 u94 94),Z2646,Z2646⟩,⟨Z3495,Z7834,Z3495,Z3495⟩⟩,⟨⟨Z923,Z4548,Z923,Z923⟩,⟨(R u101 Z1903 101),Z5493,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6924 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1238 88),Z4722,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2276,Z6047,Z2276,Z2276⟩,⟨Z3181,(R Z7374 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z499 74),Z4252,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1424 91),(R Z4893 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R Z6531 u94 94),Z2443,Z2443⟩,⟨Z3311,(R Z7724 u94 94),Z3311,Z3311⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4434,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1628 u24 24),Z5257,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u101 Z2738 101),Z6776,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3575⟩,⟨⟨(R u91 Z967 91),(R Z4580 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5659 u56 56),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2946,(R Z6983 u94 94),Z2946,Z2946⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4118,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1254,(R (R Z4764 u8 8) u56 56),Z1254,Z1254⟩,⟨(R u101 Z2317 101),Z6081,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3220,(R Z7521 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,Z5085,Z1501,Z1501⟩,⟨(R u121 Z2519 121),(R Z6568 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3352,(R Z7754 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z780 16),Z4472,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1787 u36 36),Z5357,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2794,(R Z6838 u94 94),Z2794,Z2794⟩,Z3635⟩,⟨⟨(R u88 Z1021 88),Z4624,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2122,(R Z5776 u36 36),Z2122,Z2122⟩,⟨(R u121 Z2978 121),Z7004,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3994 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1104 21),Z4662,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2203 108),(R Z5857 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),(R Z7310 u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4178,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1379 91),(R Z4823 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,Z6288,Z2378,Z2378⟩,⟨Z3271,Z7554,Z3271,Z3271⟩⟩,⟨⟨(R Z639 u5 5),Z4346,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1523,Z5132,Z1523,Z1523⟩,⟨Z2594,(R Z6621 u104 104),Z2594,Z2594⟩,⟨Z3443,Z7795,Z3443,Z3443⟩⟩,⟨⟨Z896,Z4524,Z896,Z896⟩,⟨(R u101 Z1890 101),Z5441,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,Z6872,Z2850,Z2850⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4040 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1183 88),(R Z4696 u56 56),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2262 108),Z6005,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3150 121),(R Z7356 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4226,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1396 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z6497 u94 94),Z2418,Z2418⟩,⟨Z3299,(R Z7700 u94 94),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z675 16),Z4400,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2662 52),Z6725,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3519,Z7841,Z3519,Z3519⟩⟩,⟨⟨Z927,(R Z4556 u36 36),Z927,Z927⟩,⟨(R u101 Z1941 101),Z5506,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),Z6930,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1242 88),Z4730,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u37 Z2285 37),(R Z6060 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z507 74),Z4262,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1429 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2450 16),(R Z6536 u98 98),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3315,(R Z7732 u94 94),Z3315,Z3315⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4446,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2771,(R Z6796 u98 98),Z2771,Z2771⟩,Z3598⟩,⟨⟨(R u91 Z977 91),(R Z4588 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5696,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R Z6989 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3833⟩⟩,⟨⟨⟨Z176,Z4130,Z176,Z176⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4772 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2329,Z6093,Z2329,Z2329⟩,⟨Z3239,(R Z7526 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z557 91),Z4296,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,Z5090,Z1505,Z1505⟩,⟨Z2541,Z6580,Z2541,Z2541⟩,⟨Z3373,(R Z7760 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z787 16),Z4490,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1799,(R Z5376 u36 36),Z1799,Z1799⟩,⟨Z2801,(R Z6843 u98 98),Z2801,Z2801⟩,Z3642⟩,⟨⟨(R u88 Z1032 88),Z4632,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z5784 u36 36) u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2982 121),(R Z7010 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z4670,Z1114,Z1114⟩,⟨Z2222,Z5956,Z2222,Z2222⟩,⟨(R u57 Z3111 57),Z7317,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z295,Z4188,Z295,Z295⟩,⟨(R u91 Z1383 91),(R Z4831 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z6366,Z2382,Z2382⟩,⟨Z3280,Z7559,Z3280,Z3280⟩⟩,⟨⟨(R Z644 u5 5),(R Z4356 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1554 27),(R Z5152 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2601 52),(R Z6626 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3449,(R Z7806 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨(R u101 Z1894 101),Z5452,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z6877,Z2855,Z2855⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1230 88),Z4706,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2266 108),Z6010,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3161,(R Z7361 u98 98),Z3161,Z3161⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4234,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1400 27),(R Z4883 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,(R (R Z6503 u94 94) u104 104),Z2431,Z2431⟩,⟨Z3303,(R (R Z7707 u94 94) u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u16 Z685 16),Z4410,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1596 91),(R Z5188 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2708 37),Z6730,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3525⟩,⟨⟨Z932,(R Z4564 u36 36),Z932,Z932⟩,⟨(R u37 Z1960 37),(R Z5548 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),Z6950,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4102,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1246 88),(R Z4753 u8 8),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u37 Z2296 37),(R Z6069 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3205,Z7395,Z3205,Z3205⟩⟩,⟨⟨(R u74 Z511 74),Z4272,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u21 Z1461 21),Z5066,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2464,(R Z6545 u98 98),Z2464,Z2464⟩,⟨Z3321,(R Z7738 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z763,(R Z4454 u56 56),Z763,Z763⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5309 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2778 u38 38),Z6801,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩,⟨⟨Z985,Z4600,Z985,Z985⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5737,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2954 57),(R (R Z6993 u98 98) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3854⟩⟩,⟨⟨⟨Z188,Z4142,Z188,Z188⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4780 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,Z6238,Z2342,Z2342⟩,⟨Z3251,(R Z7531 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z570 16),Z4304,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1509,Z5095,Z1509,Z1509⟩,⟨(R u52 Z2554 52),Z6590,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3380,(R Z7767 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z796 16),(R Z4498 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1814,(R Z5380 u36 36),Z1814,Z1814⟩,⟨Z2805,(R Z6848 u104 104),Z2805,Z2805⟩,Z3661⟩,⟨⟨(R u21 Z1051 21),Z4640,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z5819 u56 56),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3980 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4650,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2188,(R Z5847 u56 56),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7028,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z193,(R Z4152 u36 36),Z193,Z193⟩,⟨(R u74 Z1347 74),(R Z4794 u8 8),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2355 u38 38),(R Z6262 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3262,Z7538,Z3262,Z3262⟩⟩,⟨⟨(R u74 Z605 74),Z4320,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1514,Z5109,Z1514,Z1514⟩,⟨Z2585,(R Z6606 u104 104),Z2585,Z2585⟩,⟨Z3388,(R Z7775 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z830,Z4508,Z830,Z830⟩,⟨(R u37 Z1879 37),Z5410,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2829 u56 56),(R Z6857 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4024 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z4680 u56 56),Z1140,Z1140⟩,⟨(R u108 Z2255 108),(R Z5990 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3132 121),(R Z7347 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4206,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1389 91),(R Z4843 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,Z6378,Z2403,Z2403⟩,⟨Z3292,(R (R Z7691 u94 94) u98 98),Z3292,Z3292⟩⟩,⟨⟨Z665,Z4366,Z665,Z665⟩,⟨(R u27 Z1565 27),Z5165,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2642 u116 116),Z6701,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3488,(R Z7815 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z918,Z4542,Z918,Z918⟩,⟨(R u101 Z1899 101),Z5481,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u88 Z2889 88),(R Z6921 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3735⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4078,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1235 88),(R Z4716 u56 56),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2273 108),Z6038,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3178,Z7369,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z491 74),Z4246,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1421 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z6514 u94 94),Z2437,Z2437⟩,⟨Z3308,(R Z7720 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u74 Z704 74),Z4428,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u16 Z1618 16),Z5215,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2729 101),(R Z6771 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3570⟩,⟨⟨(R u27 Z945 27),(R (R Z4574 u36 36) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5596,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u121 Z2942 121),Z6957,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3814⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4112,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u88 Z1251 88),(R Z4760 u8 8),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u101 Z2311 101),Z6078,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3210 u94 94),(R Z7517 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u91 Z541 91),Z4282,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1496 u94 94),Z5082,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2493 57),(R Z6562 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3339,(R (R Z7745 u98 98) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4466,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R Z1737 u38 38),(R Z5323 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,(R Z6834 u94 94),Z2790,Z2790⟩,Z3620⟩,⟨⟨(R u52 Z1009 52),Z4612,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2106 121),(R Z5771 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R Z7000 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3988 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1101 21),(R Z4658 u56 56),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2197 108),Z5854,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3090 108),Z7035,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4168,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1372 27),(R Z4806 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2374,Z6282,Z2374,Z2374⟩,⟨Z3267,(R Z7544 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z618,(R Z4330 u36 36),Z618,Z618⟩,⟨Z1518,Z5127,Z1518,Z1518⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6618 u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3433,Z7786,Z3433,Z3433⟩⟩,⟨⟨(R Z878 u85 85),(R Z4516 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),Z5431,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,(R Z6862 u104 104),Z2841,Z2841⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4034 u8 8) u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4688,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u108 Z2259 108),(R Z5997 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3142 121),(R Z7352 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4216 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u91 Z1393 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2408,Z6393,Z2408,Z2408⟩,⟨Z3296,(R (R Z7696 u94 94) u98 98),Z3296,Z3296⟩⟩,⟨⟨Z671,Z4394,Z671,Z671⟩,⟨(R u27 Z1572 27),Z5178,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2649 52),(R Z6721 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3496,Z7835,Z3496,Z3496⟩⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R u101 Z1904 101),Z5494,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2929 57),Z6926,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3745⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4088,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u88 Z1239 88),Z4724,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u37 Z2278 37),(R Z6057 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3186,(R Z7375 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z501 74),Z4254,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1425 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2444 16),(R Z6533 u98 98),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3312,(R Z7725 u94 94),Z3312,Z3312⟩⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨(R u88 Z1641 88),(R Z5264 u56 56),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u101 Z2740 101),Z6777,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3578⟩,⟨⟨(R u91 Z970 91),(R Z4582 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1995 101),Z5661,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2947 57),(R (R Z6984 u94 94) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4120,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4765 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z6082,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,(R Z7522 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z550 91),Z4290,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,Z5086,Z1502,Z1502⟩,⟨(R u121 Z2525 121),(R Z6569 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3353,(R Z7756 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z781 16),(R Z4476 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1788 u36 36),Z5361,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,(R Z6839 u98 98),Z2796,Z2796⟩,Z3637⟩,⟨⟨(R u88 Z1026 88),Z4626,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2134,(R (R Z5779 u36 36) u56 56),Z2134,Z2134⟩,⟨(R u121 Z2979 121),Z7006,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1105 21),Z4664,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2205 108),(R Z5858 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,Z7311,Z3105,Z3105⟩⟩,⟨⟨Z287,Z4180,Z287,Z287⟩,⟨(R u91 Z1380 91),(R Z4826 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R Z6357 u94 94),Z2379,Z2379⟩,⟨Z3274,Z7555,Z3274,Z3274⟩⟩,⟨⟨(R Z640 u5 5),Z4348,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1524,Z5135,Z1524,Z1524⟩,⟨(R u52 Z2595 52),(R Z6622 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3445,Z7796,Z3445,Z3445⟩⟩,⟨⟨Z898,Z4526,Z898,Z898⟩,⟨(R u101 Z1891 101),Z5443,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2852,Z6873,Z2852,Z2852⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4042 u8 8),Z35,Z35⟩,⟨(R (R Z1200 u71 71) u85 85),Z4700,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2263 108),Z6006,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,(R Z7357 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u1 Z424 1),Z4228,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1397 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,(R Z6498 u94 94),Z2427,Z2427⟩,⟨Z3300,(R Z7702 u94 94),Z3300,Z3300⟩⟩,⟨⟨Z679,Z4402,Z679,Z679⟩,⟨(R u91 Z1586 91),(R Z5183 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2700,Z6726,Z2700,Z2700⟩,⟨Z3521,Z7846,Z3521,Z3521⟩⟩,⟨⟨Z929,(R Z4558 u36 36),Z929,Z929⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5532 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2933 121),Z6931,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1243 88),Z4732,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u37 Z2287 37),(R Z6062 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3196,Z7386,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z508 74),Z4264,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1430 91),Z5059,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2451 16),(R (R Z6538 u98 98) u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3316,(R (R Z7733 u98 98) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4448,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5297,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6797,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3599⟩,⟨⟨(R u91 Z979 91),Z4592,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5700,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2951 57),(R Z6990 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3835⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4774 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,Z6095,Z2335,Z2335⟩,⟨Z3240,(R Z7528 u98 98),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z558 91),(R Z4298 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,Z5091,Z1506,Z1506⟩,⟨(R u52 Z2544 52),Z6582,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3375,(R Z7761 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z789 16),Z4492,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1801,(R Z5377 u36 36),Z1801,Z1801⟩,⟨Z2802,(R Z6845 u98 98),Z2802,Z2802⟩,Z3644⟩,⟨⟨(R Z1039 u116 116),(R Z4634 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2144 108),(R (R Z5785 u36 36) u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2998,(R Z7011 u104 104),Z2998,Z2998⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4008 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z4672,Z1115,Z1115⟩,⟨(R u108 Z2251 108),Z5965,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3112 57),Z7318,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z296,Z4190,Z296,Z296⟩,⟨(R u91 Z1384 91),(R Z4836 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R Z6369 u104 104),Z2388,Z2388⟩,⟨Z3283,Z7560,Z3283,Z3283⟩⟩,⟨⟨Z647,Z4358,Z647,Z647⟩,⟨(R u27 Z1558 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2604 52),(R Z6628 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3469,(R Z7807 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z908,Z4534,Z908,Z908⟩,⟨(R u101 Z1895 101),(R Z5454 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,Z6881,Z2856,Z2856⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1231 88),Z4708,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2267 108),Z6018,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3169,(R Z7362 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4238 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1401 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R (R Z6504 u94 94) u104 104),Z2432,Z2432⟩,⟨Z3304,(R (R Z7709 u94 94) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z686 16),Z4412,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1597 91),Z5190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6765,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3563⟩,⟨⟨Z933,(R Z4566 u36 36),Z933,Z933⟩,⟨(R u37 Z1961 37),(R Z5568 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2938 121),(R Z6951 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1247 88),(R Z4754 u8 8),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2299,(R Z6070 u104 104),Z2299,Z2299⟩,⟨(R Z3206 u94 94),(R (R Z7512 u94 94) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z512,(R Z4274 u36 36),Z512,Z512⟩,⟨(R u21 Z1467 21),Z5072,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2467 108),(R Z6546 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3322,(R Z7739 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z766,(R Z4456 u56 56),Z766,Z766⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5312,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6829 u94 94) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3614⟩,⟨⟨Z989,Z4602,Z989,Z989⟩,⟨(R u57 Z2067 57),(R Z5748 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R Z6995 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3858⟩⟩,⟨⟨⟨Z189,Z4144,Z189,Z189⟩,⟨Z1307,(R Z4781 u8 8),Z1307,Z1307⟩,⟨Z2345,(R Z6249 u94 94),Z2345,Z2345⟩,⟨Z3257,Z7533,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z582 16),Z4306,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1510,Z5096,Z1510,Z1510⟩,⟨(R u52 Z2555 52),Z6591,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3382,(R Z7770 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4500 u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1815,(R Z5381 u36 36),Z1815,Z1815⟩,⟨Z2806,Z6850,Z2806,Z2806⟩,Z3663⟩,⟨⟨(R u21 Z1057 21),Z4642,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5829,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7022,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30627 ok30627)
