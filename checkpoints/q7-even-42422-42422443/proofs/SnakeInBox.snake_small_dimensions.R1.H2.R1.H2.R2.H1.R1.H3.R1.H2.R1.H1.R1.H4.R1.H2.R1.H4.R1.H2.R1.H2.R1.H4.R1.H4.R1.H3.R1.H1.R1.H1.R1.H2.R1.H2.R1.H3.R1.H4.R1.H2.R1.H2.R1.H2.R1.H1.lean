import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s34268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552508028) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 98965711093812) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 891811141637423112) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 882783600880680974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 40134926082057) (lf 810740301231980584) (lf 40134926082057) (lf 40134926082057)) (node (lf 7516569640) (lf 94569275555880) (lf 7516569640) (lf 7516569640)) (node (lf 5704818709) (lf 891811142845382682) (lf 5704818709) (lf 5704818709)) (node (lf 16980549861) (lf 8781541976481743814682) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 963872584167505978) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 783720904437121064) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 936857582130823238) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204578824383) (lf 936856483223175236) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2080595983) (lf 125357412712548) (lf 2080595983) (lf 2080595983)) (node (lf 4228341791) (lf 1026916379263565870) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845)) (lf 3359063))) (node (node (node (lf 1335431) (lf 1135014318682636312) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 138548129792072) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 135798813884424) (lf 1925315) (lf 1925315)) (node (lf 70926084202605) (lf 7231817312605183361044) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269899) (lf 107214062059566) (lf 1269899) (lf 1269899)) (node (lf 64325524299813) (lf 136350985846904) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248573974) (lf 936838887815667748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756623476) (lf 7305793448880598712356) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 2080563219) (lf 1026927930309902400) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479638) (lf 1062963868517138483) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023611969) (lf 1071965571556163654) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122608365592719) (lf 1135043458626453624) (lf 122608365592719) (lf 122608365592719)) (node (lf 532541) (lf 1026926274868215872) (lf 532541) (lf 532541)) (node (lf 131407143297191) (lf 8781532959386884407304) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 565253) (lf 10470121544) (lf 565253) (lf 565253)) (node (lf 3892690978) (lf 1144052853481914492) (lf 3892690978) (lf 3892690978)) (node (lf 7449862223) (lf 1112511163281424398) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987))) (node (node (lf 9731948680) (lf 878300895061114926) (lf 9731948680) (lf 9731948680)) (node (lf 9002857884217955877012) (lf 1008911880117026880) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 999902477677985843) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 999889285820432420) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410069) (lf 13087146056) (lf 3825410069) (lf 3825410069)) (node (lf 68174016389172) (lf 864790096044884020) (lf 68174016389172) (lf 68174016389172)) (node (lf 15101321425) (lf 135804585246814) (lf 15101321425) (lf 15101321425)) (lf 3358983)) (node (node (lf 1335331) (lf 105563586428992) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 1116998268758130752) (lf 1614019) (lf 1614019)) (node (lf 893035) (lf 1071931486695702536) (lf 893035) (lf 893035)) (lf 3441021))) (node (node (node (lf 1543626759) (lf 138551552606332) (lf 1543626759) (lf 1543626759)) (node (lf 7449600047) (lf 864774698855563288) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1062930883168067604) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 8781650059574266019860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 878307492533633076) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 1144050655263965304) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 936856480001851443) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 8781587031169715273788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 49481915785234) (lf 117657073221718) (lf 49481915785234) (lf 49481915785234)) (node (lf 103915996946589) (lf 123156845953120) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 6051198663690790535176) (lf 64328745918533) (lf 64328745918533)) (lf 3473717)) (node (node (lf 95119098552483) (lf 92368641327144) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151028807) (lf 1117015860944175200) (lf 56630151028807) (lf 56630151028807)) (node (lf 61579966890084) (lf 7674584203072756809742) (lf 61579966890084) (lf 61579966890084)) (lf 13087637648)))) (node (node (node (node (lf 548871) (lf 107212853936152) (lf 548871) (lf 548871)) (node (lf 3154436131) (lf 102264245977146) (lf 3154436131) (lf 3154436131)) (node (lf 1477224663142154248) (lf 1112503466297262088) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 69826438291503) (lf 8781541969884674048014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 324281165013917702) (lf 107213658587176) (lf 324281165013917702) (lf 324281165013917702)) (node (lf 434227) (lf 1134999475544096808) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 1062934182441615386) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 8781587012478017601562) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 107214866874426) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 94569275195432) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451359) (lf 1062958370958917683) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148555360443547838) (lf 8781713136357328388164) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375596055) (lf 1144039662764933220) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 1135002771931070510) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 8781388844198808289288) (lf 130307497435301) (lf 130307497435301)) (lf 3539287))) (node (node (node (lf 1597579) (lf 107212988186654) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 1035951069262037088) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173263921290) (lf 693632411363393550) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8657969263) (lf 693635715065659412) (lf 8657969263) (lf 8657969263))) (node (node (lf 42884040613894) (lf 107215270019136) (lf 42884040613894) (lf 42884040613894)) (node (lf 103916265447589) (lf 95667981516846) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 999889283538378788) (lf 14967038151) (lf 14967038151)) (node (lf 16712114361) (lf 8781532974780047196196) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671562903) (lf 107215269527616) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 1008898683024703528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530088606) (lf 1071971072536854608) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889525345) (lf 8781713142954398154832) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 999903581552459918) (lf 1144052856904466556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1056833) (lf 1135012667535720512) (lf 1056833) (lf 1056833)) (node (lf 16711999657) (lf 8707754990291166740488) (lf 16711999657) (lf 16711999657)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 117658214293590) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 783712107270357016) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 1071955127135223822) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 8781532965983954173972) (lf 2007267) (lf 2007267))) (node (node (lf 13959831688) (lf 954870335063883822) (lf 13959831688) (lf 13959831688)) (node (lf 417815) (lf 1135012669683630144) (lf 417815) (lf 417815)) (node (lf 136354475983060) (lf 1062952878165819452) (lf 136354475983060) (lf 136354475983060)) (node (lf 17114816699) (lf 7305793462074738245692) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893333) (lf 139647305891912) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 102266124697658) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778806307) (lf 129750962987116) (lf 6778806307) (lf 6778806307)) (lf 3391763)) (node (node (lf 11208532131) (lf 123155772473440) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 876643) (lf 8191020979543525720078) (lf 876643) (lf 876643)) (lf 3408255))) (node (node (node (lf 79187223900077411688054791) (lf 878304192522305566) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 131403384938639) (lf 83570400493592) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1071938082557026324) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 1071938083765469204) (lf 8121131093) (lf 8121131093))) (node (node (lf 29138736029715) (lf 963877534721294388) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023575) (lf 756691603649003550) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 999906881429028932) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703804) (lf 999902479959965756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043492070650799079562) (lf 1144031962425442390) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084401006900703232156) (lf 138550008840304) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426148) (lf 8707529810309797806088) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473719)) (node (node (lf 99517413531813) (lf 105564660170816) (lf 99517413531813) (lf 99517413531813)) (node (lf 3763523143490488295490) (lf 9372063005305799114848) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 139104127639781) (lf 7231970431693979353102) (lf 139104127639781) (lf 139104127639781)) (lf 107215269789760)))) (node (node (node (node (lf 297256268312133636) (lf 864774700667502616) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 11342766215) (lf 105562780860480) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 1062924286098300936) (lf 876623) (lf 876623)) (node (lf 140203773485287) (lf 8781587005880947834894) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 92918464454789) (lf 92368305782824) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482931) (lf 102266125385786) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 98416626499610) (lf 16443416725) (lf 16443416725)) (node (lf 1040503) (lf 999883788262293530) (lf 1040503) (lf 1040503))) (node (node (lf 7822122132367603810436) (lf 107215269199936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 8264925063722461151272) (lf 16711622825) (lf 16711622825)) (node (lf 3542202753600629358622) (lf 1071965574978715718) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 70927023841393) (lf 8707800060372300988486) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 52228882915343) (lf 1144040762276560998) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 864790092018352180) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 8191201120230085984264) (lf 61029808136231) (lf 61029808136231)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 13087637660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1144037460319125600) (lf 92919941079177) (lf 92919941079177)) (node (lf 129756332400836) (lf 882803942785318926) (lf 129756332400836) (lf 129756332400836)) (node (lf 7584194641) (lf 738671711339446292) (lf 7584194641) (lf 7584194641))) (node (node (lf 96217938927759) (lf 11543863408) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 864790094971142196) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 98417297588260) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615723) (lf 8707755005684329529380) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 1134999473396514856) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 114361222824016) (lf 794719) (lf 794719)) (node (lf 70926621089857) (lf 1062971566440939614) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6509813785) (lf 864774701003046936) (lf 6509813785) (lf 6509813785)) (node (lf 12953567420) (lf 963875880890449984) (lf 12953567420) (lf 12953567420)) (node (lf 15436906664) (lf 8707800026287440527368) (lf 15436906664) (lf 15436906664)) (lf 3539315))) (node (node (node (lf 13221666949) (lf 125357413072996) (lf 13221666949) (lf 13221666949)) (node (lf 129754989961380) (lf 85772108431384) (lf 129754989961380) (lf 129754989961380)) (node (lf 61579094270030) (lf 738671706172063764) (lf 61579094270030) (lf 61579094270030)) (node (lf 2023635) (lf 8707754996888236507156) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 95666840666158) (lf 5570207763) (lf 5570207763)) (node (lf 1564857) (lf 139648446742600) (lf 1564857) (lf 1564857)) (node (lf 136354475983000) (lf 1071960077420576828) (lf 136354475983000) (lf 136354475983000)) (node (lf 2072701) (lf 8781532987974186729532) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 1035944471856726100) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 105564659908672) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 6051171642093026263048) (lf 15369789603) (lf 15369789603)) (lf 3490073)) (node (node (lf 29139809902627) (lf 138548935262332) (lf 29139809902627) (lf 29139809902627)) (node (lf 450406146856468484) (lf 1135030259721961544) (lf 450406146856468484) (lf 450406146856468484)) (node (lf 16846266603) (lf 7231817309306648477710) (lf 16846266603) (lf 16846266603)) (lf 107212585435160))) (node (node (node (lf 13355786375) (lf 963877533244899358) (lf 13355786375) (lf 13355786375)) (node (lf 130853629116558) (lf 9298167903037351002136) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134419) (lf 98416223846420) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 7305793443383040573466) (lf 8389566517) (lf 8389566517))) (node (node (lf 234200376172232708) (lf 1035935128759353396) (lf 234200376172232708) (lf 234200376172232708)) (node (lf 3825639465) (lf 7084333437505344225310) (lf 3825639465) (lf 3825639465)) (node (lf 8389353557) (lf 1112518863486812228) (lf 8389353557) (lf 8389353557)) (node (lf 139104597409980) (lf 7674737355146901635140) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 103914386186389) (lf 123158389456992) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298010295745849426076) (lf 1144052855360962684) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 7231817306008113594376) (lf 15906676963) (lf 15906676963)) (lf 3391803)) (node (node (lf 125906229502117) (lf 136350985748600) (lf 125906229502117) (lf 125906229502117)) (node (lf 3763523143490421145606) (lf 1144052852273938544) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1135037413930598604) (lf 8707709957593427836942) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 123158389719136)))) (node (node (node (node (lf 1335429) (lf 83572212760600) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 116557896908872) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 1071955126732570632) (lf 1794253) (lf 1794253)) (node (lf 131407344877742) (lf 999877191192526862) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 756688309476966532) (lf 1134999474403246120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482805) (lf 123156846313568) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1112496871106445348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 7674692301558441803812) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957885309060) (lf 963877535526600768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 67624193466427) (lf 8265006128515753967656) (lf 67624193466427) (lf 67624193466427)) (node (lf 140202833862871) (lf 999913472794427443) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808609) (lf 8781650087062056714310) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 105014032031887) (lf 138551552344176) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 102262098165818) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 7305793433487435923464) (lf 15504007367) (lf 15504007367)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 107214464581684) (lf 2483101701) (lf 2483101701)) (node (lf 12416524453) (lf 138548129792112) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 936847138313863182) (lf 5436465167) (lf 5436465167)) (node (lf 958547) (lf 8191201126827155750932) (lf 958547) (lf 958547))) (node (node (lf 783705509597364358) (lf 138550008963196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 102265051283514) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150809) (lf 936852081955274803) (lf 14430150809) (lf 14430150809)) (node (lf 8523833403) (lf 8707800041680603316260) (lf 8523833403) (lf 8523833403))) (node (node (lf 1253401) (lf 117660831105096) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 864786797510000686) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 1071978769118249054) (lf 8657838161) (lf 8657838161)) (lf 4759827490548327645248)) (node (node (lf 6442696728) (lf 92369446895656) (lf 6442696728) (lf 6442696728)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8781650052977196253192) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 1006706695) (lf 13087506544) (lf 1006706695) (lf 1006706695)) (node (lf 516143) (lf 94568201125912) (lf 516143) (lf 516143)) (node (lf 123159329734800) (lf 936847138716516372) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056371) (lf 8707800032884510294036) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1135002772938129454) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 136349911810160) (lf 1564851) (lf 1564851)) (node (lf 745555) (lf 135802303545404) (lf 745555) (lf 745555)) (node (lf 8658067565) (lf 8707755018878469062716) (lf 8658067565) (lf 8658067565))) (node (node (lf 50031738740763) (lf 1117009268907638868) (lf 50031738740763) (lf 50031738740763)) (node (lf 139101174472885) (lf 123156845822024) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 8190993954647226564616) (lf 1876069) (lf 1876069)) (lf 3408169)) (node (node (lf 450388552724029474) (lf 86871083188254) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 1026932878448541828) (lf 139646433361992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722712165) (lf 8781343811501069385742) (lf 62129722712165) (lf 62129722712165)) (lf 107212988088350))) (node (node (node (lf 13355901063) (lf 1134993976845107230) (lf 13355901063) (lf 13355901063)) (node (lf 7583686697) (lf 9298275989428408090648) (lf 7583686697) (lf 7583686697)) (node (lf 5704933445) (lf 846761396367941658) (lf 5704933445) (lf 5704933445)) (node (lf 16980582645) (lf 882790197950447642) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657363) (lf 1135014320561684532) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 1008893184392626206) (lf 4362543129) (lf 4362543129)) (node (lf 8322285658) (lf 107760730431556) (lf 8322285658) (lf 8322285658)) (node (lf 115457138711704186634616894) (lf 891820486949388356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103364630364308) (lf 1135030264486920288) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 8707556831907562078216) (lf 125909316706469) (lf 125909316706469)) (lf 3457353)) (node (node (lf 8412490009117514285188) (lf 864786795630952494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 693629112828510216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413527748780) (lf 7674728318260832927758) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 13087408240))))) (node (node (node (node (node (lf 286725) (lf 139647641542782) (lf 286725) (lf 286725)) (node (lf 2751782947) (lf 1135006071808557108) (lf 2751782947) (lf 2751782947)) (node (lf 44535120437257) (lf 936823494652878856) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 7674737325460087685134) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 180157179838382084) (lf 878300894658461736) (lf 180157179838382084) (lf 180157179838382084)) (node (lf 7516717102) (lf 783718704608559144) (lf 7516717102) (lf 7516717102)) (node (lf 7852433429) (lf 936833390257528858) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 891797397205205018) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 963877535123947578) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 864785697729937448) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034719) (lf 1112503470458011718) (lf 53332690034719) (lf 53332690034719)) (node (lf 140203773386943) (lf 8707863109667572662340) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 1117018065000661092) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 1035923578652524590) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813)) (lf 3408215))) (node (node (node (lf 1597575) (lf 1143997877564981272) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1008922874427998292) (lf 2751782949) (lf 2751782949)) (node (lf 1925339) (lf 666610813599121422) (lf 1925339) (lf 1925339)) (node (lf 62129856946257) (lf 7674539170375017906196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 107214464712756) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 138550009102460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038163) (lf 936847139790258212) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710259515448) (lf 7674728330355460833316) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838725143) (lf 1035933476740448320) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 9371810772940340330536) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 1062963873282097232) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889590897) (lf 8707863116264642429008) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 855771350710796430) (lf 1144050654123114616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575997) (lf 1035933474257174592) (lf 8657575997) (lf 8657575997)) (node (lf 9076870067985174806694) (lf 882780302345797640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 13087506504) (lf 2483200005) (lf 2483200005)) (node (lf 7113916450) (lf 711654513232298008) (lf 7113916450) (lf 7113916450)) (node (lf 6375989263) (lf 1062947927880466446) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 7674728321559367811092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 114358941237384) (lf 864786795295408174) (lf 114358941237384) (lf 114358941237384)) (node (lf 466995) (lf 1026926278626541632) (lf 466995) (lf 466995)) (node (lf 15101239449) (lf 999902483382517820) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 8781713118765142343716) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410057) (lf 136348770959432) (lf 3825410057) (lf 3825410057)) (node (lf 106115557187765) (lf 98967589814324) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101313232) (lf 1071986465699643500) (lf 15101313232) (lf 15101313232)) (lf 3383707)) (node (node (lf 303139) (lf 10470162504) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1135012667536048192) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 5682263785514463297550) (lf 7449960547) (lf 7449960547)) (lf 3539325))) (node (node (node (lf 2617368583) (lf 139648446849150) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 9298023787849274884120) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1062947928283119636) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 999880489727410196) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 107214463893556) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 1144052854287220860) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 936856486645727300) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 936852085176664124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102815008792731) (lf 117660831318102) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971885) (lf 1117015864433901664) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 7305577260705321746440) (lf 59930162274341) (lf 59930162274341)) (lf 3522869)) (node (node (lf 99517145063587) (lf 1134999474738790440) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 1135030259722092640) (lf 56630687899719) (lf 56630687899719)) (node (lf 68177238007914) (lf 8191093037137563779086) (lf 68177238007914) (lf 68177238007914)) (lf 107214061830190)))) (node (node (node (node (lf 286739) (lf 878294296514854936) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 1135009370343440442) (lf 6912598055) (lf 6912598055)) (node (lf 1477224663142137864) (lf 999873890375589896) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 4649083970763082219598) (lf 891790800135438350) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 324281165013917700) (lf 954870334661230632) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 483379) (lf 1144006674798854184) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 1071941381091909658) (lf 14295916693) (lf 14295916693)) (node (lf 16443416757) (lf 936833393478991898) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 1135009370007896122) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 1135001675372658728) (lf 12953526425) (lf 12953526425)) (node (lf 52232641437727) (lf 1062958375723958342) (lf 52232641437727) (lf 52232641437727)) (node (lf 1148553160883421374) (lf 1062957272789778500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112399) (lf 126456924340326) (lf 4228112399) (lf 4228112399)) (node (lf 12953575583) (lf 1144009971320029230) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 738665114269679624) (lf 134705543946405) (lf 134705543946405)) (lf 3514795))) (node (node (node (lf 1335443) (lf 92369446854696) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 123154966904928) (lf 2751766537) (lf 2751766537)) (node (lf 14027432133) (lf 806229005224329230) (lf 14027432133) (lf 14027432133)) (node (lf 7584211025) (lf 7674584206371291693076) (lf 7584211025) (lf 7584211025))) (node (node (lf 42884040736783) (lf 13087637576) (lf 42884040736783) (lf 42884040736783)) (node (lf 103916265447573) (lf 1135002774078980142) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 1062947929356861476) (lf 14967038103) (lf 14967038103)) (node (lf 16712114361) (lf 882795695508586532) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893319) (lf 1116998270033264704) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 9150593959243499175976) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 1071971068510322768) (lf 1843297) (lf 1843297)) (node (lf 70926889525313) (lf 1062963869859545168) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 999903581552427150) (lf 85772108693528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115624304824) (lf 1144019866924679232) (lf 106115624304824) (lf 106115624304824)) (node (lf 16711983273) (lf 8781541966586139164680) (lf 16711983273) (lf 16711983273)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 117660831678550) (lf 11074084997) (lf 11074084997)) (node (lf 12617883812) (lf 864776900563173400) (lf 12617883812) (lf 12617883812)) (node (lf 62128917192777) (lf 98415821193230) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 882786899415564308) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 516135) (lf 1144019868938387520) (lf 516135) (lf 516135)) (node (lf 123159665344664) (lf 1062952874139287612) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846250171) (lf 7674728343549600366652) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 139651063988296) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665309) (lf 1135009372222488634) (lf 103916399665309) (lf 103916399665309)) (node (lf 7181492323) (lf 135805524770924) (lf 7181492323) (lf 7181492323)) (lf 3490067)) (node (node (lf 15235063971) (lf 125354795728996) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 9372081002112122585152) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007723) (lf 8707529813608332689422) (lf 1007723) (lf 1007723)) (lf 3441023))) (node (node (node (lf 9597689991) (lf 864777999202385950) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 954846691403137048) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 1071955127537877012) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 7674584209669826576410) (lf 8121131061) (lf 8121131061))) (node (node (lf 46730922074131) (lf 1008913530995081268) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361316282518) (lf 8264898036627138740254) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 1062957271447273523) (lf 16846119067) (lf 16846119067)) (node (lf 139105000128700) (lf 8781713131959281877052) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8043618172539944263818) (lf 1144031966183538774) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401697964) (lf 139649520484464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134568224772871192612) (lf 8781316786604770230280) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506487)) (node (node (lf 125905692598437) (lf 11543904328) (lf 125905692598437) (lf 125905692598437)) (node (lf 3173191301036161646598) (lf 9372081019704308629600) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 139104127639725) (lf 7305757407988951777294) (lf 139104127639725) (lf 139104127639725)) (lf 13087408200)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 1116998270368809024) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1062947927477813256) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 936826796409225230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 92919001391241) (lf 107213658914856) (lf 92919001391241) (lf 92919001391241)) (node (lf 1532083) (lf 105564660269120) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 135800021843994) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974951) (lf 8781713113267584204826) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309074) (lf 954868683447631936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 864783492264230952) (lf 16711622809) (lf 16711622809)) (node (lf 4649011904371877330974) (lf 108863664685126) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 70927023841377) (lf 8781587036667273412678) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86441664369572064459407374) (lf 136348770959472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325179) (lf 98963563282484) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 8707709954294892953608) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381))) (node (node (node (lf 1089541) (lf 95667981738030) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 125353990160484) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 891790796242968590) (lf 5436465223) (lf 5436465223)) (node (lf 8657969233) (lf 7231970434992514236436) (lf 8657969233) (lf 8657969233))) (node (node (lf 96217938911367) (lf 13087637616) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 98966516400180) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798001593970114710) (lf 90168544387108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 8781541981979301953572) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429708439) (lf 1144019867797536832) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 1144006672785473576) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 135803645722704) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 1071978765695696990) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6510092319) (lf 1008889889079164952) (lf 6510092319) (lf 6510092319)) (node (lf 12953567416) (lf 8412724209487914467392) (lf 12953567416) (lf 12953567416)) (node (lf 136354878750888) (lf 8781587002582412951560) (lf 136354878750888) (lf 136354878750888)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 126454307315814) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961380) (lf 711652308840333336) (lf 129754989961380) (lf 129754989961380)) (node (lf 61579094270024) (lf 882803943187972116) (lf 61579094270024) (lf 61579094270024)) (node (lf 2023603) (lf 8781541973183208931348) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 107214061568046) (lf 1812127763) (lf 1812127763)) (node (lf 1515687) (lf 116558702444628) (lf 1515687) (lf 1515687)) (node (lf 136354475966616) (lf 103362683437107) (lf 136354475966616) (lf 136354475966616)) (node (lf 8658067579) (lf 882808889648119868) (lf 8658067579) (lf 8658067579))) (node (node (lf 12416393353) (lf 1035944475614822484) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021021) (lf 1116998272247857216) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 7231763262812585050120) (lf 15772475619) (lf 15772475619)) (lf 3522841)) (node (node (lf 55528894275619) (lf 139648446890110) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 126451354222664) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943843) (lf 7674539167076483022862) (lf 16040943843) (lf 16040943843)) (lf 10470162571))) (node (node (node (lf 10134610055) (lf 1035935127282958366) (lf 10134610055) (lf 10134610055)) (node (lf 130854635823246) (lf 1116976278525575192) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698569875) (lf 81372451364884) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 7674728324857902694426) (lf 7852564565) (lf 7852564565))) (node (node (lf 378315564248088580) (lf 98965375549492) (lf 378315564248088580) (lf 378315564248088580)) (node (lf 3825639449) (lf 783713204097630238) (lf 3825639449) (lf 3825639449)) (node (lf 8389402709) (lf 1071964475467087940) (lf 8389402709) (lf 8389402709)) (node (lf 2089087) (lf 8191246189211708604484) (lf 2089087) (lf 2089087))) (node (node (lf 103364630364308) (lf 1117015862219309152) (lf 103364630364308) (lf 103364630364308)) (node (lf 9298023808193998979228) (lf 810743595270570030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789637) (lf 7305604282303086018568) (lf 15369789637) (lf 15369789637)) (lf 3522875)) (node (node (lf 125905692565637) (lf 138550009004156) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121538) (lf 9372081032898448162936) (lf 126458200121538) (lf 126458200121538)) (node (lf 1135037413930598572) (lf 8781496933888400261134) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 126456924602470)))) (node (node (node (node (lf 1597573) (lf 107212585173016) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 123154966773832) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 74775381041160) (lf 1925325) (lf 1925325)) (node (lf 139654017663150) (lf 8781713106670514438158) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 756688309946753158) (lf 1135014319756378152) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 33538930286629) (lf 125355869569124) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672326) (lf 891802890870874148) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023655) (lf 8191201135623248773156) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1008911878976176192) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 8412580081105698816040) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 999913478498795600) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808577) (lf 999907977518104646) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606218076303) (lf 139647305891952) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 102265051504698) (lf 4630585349) (lf 4630585349)) (node (lf 11342749833) (lf 139647641436272) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 936826795805245454) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 8707709960891962720276) (lf 958515) (lf 958515))) (node (node (lf 783713206245908618) (lf 138551552737404) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 1135009371148746810) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950551) (lf 936852088599216188) (lf 16711950551) (lf 16711950551)) (node (lf 8255266875) (lf 8781587017975575740452) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910037) (lf 123158389325896) (lf 1677910037) (lf 1677910037)) (node (lf 35188466204724) (lf 95669054930990) (lf 35188466204724) (lf 35188466204724)) (node (lf 794705) (lf 1071978765091717214) (lf 794705) (lf 794705)) (lf 3416479)) (node (node (lf 6442975262) (lf 11544002704) (lf 6442975262) (lf 6442975262)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 999873892657643528) (lf 7449976939) (lf 7449976939)) (lf 3539321))) (node (node (node (lf 1543577607) (lf 136349911965816) (lf 1543577607) (lf 1543577607)) (node (lf 385039) (lf 94568201453592) (lf 385039) (lf 385039)) (node (lf 14027423888) (lf 936830094340128788) (lf 14027423888) (lf 14027423888)) (node (lf 1859795) (lf 8781587009179482718228) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 138548935098480) (lf 1466535) (lf 1466535)) (node (lf 1007707) (lf 891820483057057843) (lf 1007707) (lf 1007707)) (node (lf 8658067517) (lf 891816088902877244) (lf 8658067517) (lf 8658067517))) (node (node (lf 31887850692626) (lf 1135023667417153620) (lf 31887850692626) (lf 31887850692626)) (node (lf 106115557073053) (lf 11543642184) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 8707502788712033533960) (lf 59930162520133) (lf 59930162520133)) (lf 3457321)) (node (node (lf 450381955452911620) (lf 94569275457576) (lf 450381955452911620) (lf 450381955452911620)) (node (lf 1026937276495052932) (lf 1135043453861691464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930667) (lf 693632416530776078) (lf 68727060930667) (lf 68727060930667)) (lf 92368641548328))) (node (node (node (lf 13356032135) (lf 1135014319085289502) (lf 13356032135) (lf 13356032135)) (node (lf 7583834159) (lf 94568604467230) (lf 7583834159) (lf 7583834159)) (node (lf 5704933397) (lf 846775146571595802) (lf 5704933397) (lf 5704933397)) (node (lf 16712114405) (lf 7674737332057157451802) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 1144021519816441908) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 86868935376926) (lf 3825541145) (lf 3825541145)) (node (lf 8322236500) (lf 135802840416324) (lf 8322236500) (lf 8322236500)) (node (lf 115457138711701987074490430) (lf 8191291225207982391364) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12617752724) (lf 1144037459983581280) (lf 12617752724) (lf 12617752724)) (node (lf 4362592287) (lf 9150449847353957941294) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8781343808202534502408) (lf 16443613413) (lf 16443613413)) (lf 3490121)) (node (node (lf 8412526037914533249156) (lf 95667176210478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 738665109102297096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 8191237152325639897102) (lf 1957999) (lf 1957999)) (lf 136349106659448))))) (node (node (node (node (node (lf 155655) (lf 139651064135806) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 864793392700719162) (lf 3154452519) (lf 3154452519)) (node (lf 1477224663142154308) (lf 936847137911209992) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826572574767) (lf 8191246159524894654478) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 324272367914237956) (lf 864783496760524840) (lf 324272367914237956) (lf 324272367914237956)) (node (lf 61576946499624) (lf 864783497901375528) (lf 61576946499624) (lf 61576946499624)) (node (lf 64327135043605) (lf 1062934181702950938) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 8191291202118238208026) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 1035935129162006586) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 94569274867752) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 999907975236206643) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678942) (lf 8781650085962545086532) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375596059) (lf 1135032463510175844) (lf 6375596059) (lf 6375596059)) (node (lf 8523341871) (lf 95665028399150) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 8191093033839028895752) (lf 15369543845) (lf 15369543845)) (lf 3473751))) (node (node (node (lf 1204363) (lf 1144021517937393688) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1008923973939626070) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794187) (lf 806225706689396750) (lf 1794187) (lf 1794187)) (node (lf 7584211053) (lf 8191048004439824875540) (lf 7584211053) (lf 7584211053))) (node (node (lf 25290780827654) (lf 107214867365946) (lf 25290780827654) (lf 25290780827654)) (node (lf 93091568025198314593337364) (lf 139649520730238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 936838890433151012) (lf 14430134471) (lf 14430134471)) (node (lf 1693419988264583224) (lf 8191237164420267802660) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3172975101862547177478) (lf 1035935129564659776) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 138001394393243) (lf 1008898681950765096) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621479582) (lf 1062963869255565392) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889590881) (lf 8781650092559614853200) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 999886538786652302) (lf 1144050657881211000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575997) (lf 105560633049152) (lf 8657575997) (lf 8657575997)) (node (lf 16711999717) (lf 7674737322161552801800) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 116558702665812) (lf 4630683653) (lf 4630683653)) (node (lf 7114014766) (lf 756690509506084888) (lf 7114014766) (lf 7114014766)) (node (lf 7449731087) (lf 1112518859862933518) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 8191237155624174780436) (lf 2023669) (lf 2023669))) (node (node (lf 114358941237384) (lf 878307492130979886) (lf 114358941237384) (lf 114358941237384)) (node (lf 516147) (lf 105563586166848) (lf 516147) (lf 516147)) (node (lf 16711852185) (lf 1112511166368432188) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 1062939680603734052) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330428896601853558792) (lf 136352529055816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187757) (lf 1135006073687605300) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 129750962896947) (lf 6913040483) (lf 6913040483)) (lf 3424519)) (node (node (lf 319523) (lf 116558702706772) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1144019866925006912) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 7231790287708884205582) (lf 8255299691) (lf 8255299691)) (lf 3359103))) (node (node (node (lf 4764852231) (lf 139651064234110) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 9371810764144247308312) (lf 4228243471) (lf 4228243471)) (node (lf 5704933395) (lf 1062930883906732052) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 8781713109969049321492) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 954862086377865268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 6420223629252828135454) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 936856482619195460) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 8707863105269526151228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073901723) (lf 1135024763170685014) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905971869) (lf 1144037462198173792) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328208785445) (lf 7674512142180183867400) (lf 64328208785445) (lf 64328208785445)) (lf 3359031)) (node (node (lf 99517413499043) (lf 95669055520814) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655336967) (lf 1144037459111051360) (lf 47833655336967) (lf 47833655336967)) (node (lf 68177036656740) (lf 8707601871202370748430) (lf 68177036656740) (lf 68177036656740)) (lf 98965711314996)))) (node (node (node (node (lf 548883) (lf 94568201674776) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 105562780532800) (lf 11342766243) (lf 11342766243)) (node (lf 647235) (lf 999897532694511624) (lf 647235) (lf 647235)) (node (lf 4132570630350539702318) (lf 8191291195521168441358) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 92918464454791) (lf 1008898684836642856) (lf 92918464454791) (lf 92918464454791)) (node (lf 417827) (lf 95669055619118) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 1071955127940530202) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040562678857908) (lf 8707863086577828479002) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136348821) (lf 1144021520219095098) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 1144008874627416104) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 1062958371697426502) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 1071964472044535876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375596047) (lf 1135033563021803622) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 1008901981559586862) (lf 17114341567) (lf 17114341567)) (node (lf 9003074083391570215076) (lf 7305757404690416893960) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461))) (node (node (node (lf 1597587) (lf 11544002699) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 1117015862554853472) (lf 3825541129) (lf 3825541129)) (node (lf 15906513101) (lf 738668407637180430) (lf 15906513101) (lf 15906513101)) (node (lf 70926084186193) (lf 8707601874500905631764) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87420906365063) (lf 123156846174304) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 1144009973333737518) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 1071946878650048548) (lf 14430036119) (lf 14430036119)) (node (lf 2039993) (lf 7674737337554715590692) (lf 2039993) (lf 2039993))) (node (node (lf 10671546515) (lf 1116999922857476160) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 9298167911833444024360) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 1112519963803762768) (lf 6510338129) (lf 6510338129)) (node (lf 70926889394241) (lf 1071971069114302544) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140077751713934) (lf 756688309945958424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 954868681635692608) (lf 106115624304824) (lf 106115624304824)) (node (lf 16644882660) (lf 891787501600555016) (lf 16644882660) (lf 16644882660)) (lf 3473779))) (node (node (node (lf 13221568645) (lf 123158389817440) (lf 13221568645) (lf 13221568645)) (node (lf 15839109284) (lf 85772108103704) (lf 15839109284) (lf 15839109284)) (node (lf 52781994590280) (lf 78073916481550) (lf 52781994590280) (lf 52781994590280)) (node (lf 2007219) (lf 7674737328758622568468) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1035923581135798318) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123072213014) (lf 123155772080200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227672) (lf 1112518862949941308) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 8191237177614407335996) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 963886881576763476) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021045) (lf 105564659580992) (lf 139100906021045) (lf 139100906021045)) (node (lf 3911169165770642440226) (lf 130853897240686) (lf 3911169165770642440226) (lf 3911169165770642440226)) (lf 3375385)) (node (node (lf 1017911383462019235) (lf 10470162544) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 378341955748773892) (lf 123152819290184) (lf 378341955748773892) (lf 378341955748773892)) (node (lf 16040960235) (lf 8781316789903305113614) (lf 16040960235) (lf 16040960235)) (lf 3473791))) (node (node (node (lf 10134560903) (lf 878307491057238046) (lf 10134560903) (lf 10134560903)) (node (lf 104465350049934) (lf 1008889886931681304) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 1071938083161489428) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 738675009874329626) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801122323) (lf 1026927929504596020) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 756691606333358110) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 1062957276212330564) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000063164) (lf 1062952874743267388) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8043618171440365453450) (lf 1026943873429831776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 1135043457082949752) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604253569890156580) (lf 666607520231620616) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522871)) (node (node (lf 125906229469349) (lf 123156846215264) (lf 125906229469349) (lf 125906229469349)) (node (lf 3763487111394867298310) (lf 1135043453861691504) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 139104127590573) (lf 7674692289463813898254) (lf 139104127590573) (lf 139104127590573)) (lf 117660831580246)))) (node (node (node (node (lf 1138821) (lf 107212584845336) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 1135012668878323776) (lf 11745419427) (lf 11745419427)) (node (lf 58280156708930) (lf 1062924286836965384) (lf 58280156708930) (lf 58280156708930)) (node (lf 140203773452463) (lf 8707863079980758712334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 684626317392527492) (lf 1116985075893731368) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466531) (lf 11544002632) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 846766893926080548) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 1062934183045595162) (lf 974935) (lf 974935))) (node (node (lf 7822230218758660702340) (lf 954870336271843392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405299277976) (lf 7822284270745919422504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 4649007398023202455582) (lf 108860242059334) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 70927023841345) (lf 936857582734803014) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 87421577519247) (lf 136352529055856) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 864793387868880954) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012120989734) (lf 8781496930589865377800) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506533))) (node (node (node (lf 73733) (lf 107214061928494) (lf 73733) (lf 73733)) (node (lf 11342766217) (lf 126453501788262) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 891811142040076302) (lf 6376005711) (lf 6376005711)) (node (lf 13577380161132323242064) (lf 7305757411287486660628) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6420178585566483398790) (lf 136350985707640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 1135006072613863476) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255893) (lf 135800692932644) (lf 15101255893) (lf 15101255893)) (node (lf 8389615675) (lf 891802894763343908) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1144021520621748288) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 9298275998224501112872) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 1062971569863491678) (lf 6510338129) (lf 6510338129)) (node (lf 70926084087873) (lf 1071986462277091436) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6510092313) (lf 83572548304920) (lf 6510092313) (lf 6510092313)) (node (lf 12953551032) (lf 1008911877164236864) (lf 12953551032) (lf 12953551032)) (node (lf 16644882600) (lf 936823497874341896) (lf 16644882600) (lf 16644882600)) (lf 3408249))) (node (node (node (lf 882795696851320965) (lf 126456924700774) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1433647) (lf 774711505085333528) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 891794098066341908) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 891794098670321684) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1116988374428614702) (lf 5570256915) (lf 5570256915)) (node (lf 1515671) (lf 123155772211296) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 103366106546236) (lf 1794139) (lf 1794139)) (node (lf 8389615725) (lf 7674737350748855124028) (lf 8389615725) (lf 8389615725))) (node (node (lf 828746454143238280) (lf 116557561593940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557138605) (lf 1135012670757371968) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 7305550239107557474312) (lf 15504007331) (lf 15504007331)) (lf 3440927)) (node (node (lf 55528894308389) (lf 94568604368926) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839618) (lf 136347495825480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16846282987) (lf 8191048001141289992206) (lf 16846282987) (lf 16846282987)) (lf 10470162499))) (node (node (node (lf 11208351879) (lf 86870747643934) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1134990677303492632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 135799619190804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 8191237158922709663770) (lf 7852564533) (lf 7852564533))) (node (node (lf 378330957410877444) (lf 107214464221236) (lf 378330957410877444) (lf 378330957410877444)) (node (lf 8120639541) (lf 864777994706092062) (lf 8120639541) (lf 8120639541)) (node (lf 68176164110420) (lf 107760730013747) (lf 68176164110420) (lf 68176164110420)) (node (lf 70927023726687) (lf 8707755023276515573828) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10537353364) (lf 1117015865977405536) (lf 10537353364) (lf 10537353364)) (node (lf 1564735) (lf 837765193034842158) (lf 1564735) (lf 1564735)) (node (lf 15369789605) (lf 7674539163777948139528) (lf 15369789605) (lf 15369789605)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 139649520631934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661100425350) (lf 639585917299965960) (lf 117661100425350) (lf 117661100425350)) (node (lf 1067481769849749676) (lf 846754803861651470) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 9664815216)))) (node (node (node (node (lf 1138823) (lf 1116976279800709144) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 125353990062152) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 98415418540040) (lf 1679499) (lf 1679499)) (node (lf 139654017630382) (lf 1062927585975828494) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 756688309946753156) (lf 1144006673658003496) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339638464533) (lf 126455381196902) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 891811143516471332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 8707709969688055742500) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 4228341787) (lf 864783494948585512) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612319) (lf 999913474472263760) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023743073) (lf 8781713137456840015942) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122608365592731) (lf 139651063988336) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592317) (lf 963875879145504832) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 8191237149027105013768) (lf 16040911015) (lf 16040911015)) (lf 3375473))) (node (node (node (lf 172037) (lf 105563586388032) (lf 172037) (lf 172037)) (node (lf 12416524425) (lf 1135043455203901560) (lf 12416524425) (lf 12416524425)) (node (lf 7449731143) (lf 1112503466699915278) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 8781496937186935144468) (lf 1007667) (lf 1007667))) (node (node (lf 783713206178758790) (lf 139649520590974) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 105563585839168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 936852084572684348) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 936838891037130788) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910025) (lf 125357412614216) (lf 1677910025) (lf 1677910025)) (node (lf 68174016389178) (lf 95669055258670) (lf 68174016389178) (lf 68174016389178)) (node (lf 1056865) (lf 122057804218462) (lf 1056865) (lf 1056865)) (lf 3514795)) (node (node (lf 52780853346328) (lf 95667981778990) (lf 52780853346328) (lf 52780853346328)) (node (lf 680003) (lf 1026926275673751616) (lf 680003) (lf 680003)) (node (lf 7315742819) (lf 8781713103371979554824) (lf 7315742819) (lf 7315742819)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 136352529350776) (lf 2617319431) (lf 2617319431)) (node (lf 909359) (lf 783709902878392344) (lf 909359) (lf 909359)) (node (lf 123159329734800) (lf 1112503467102568468) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 936830094944108564) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1144021519413788718) (lf 14161191059) (lf 14161191059)) (node (lf 1466519) (lf 139648446742640) (lf 1466519) (lf 1466519)) (node (lf 745499) (lf 891820490371940420) (lf 745499) (lf 745499)) (node (lf 8389566573) (lf 8191291220809935880252) (lf 8389566573) (lf 8389566573))) (node (node (lf 49480036737042) (lf 1144030862913814612) (lf 49480036737042) (lf 49480036737042)) (node (lf 139101174472877) (lf 139649520484424) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 8781289765007005958152) (lf 59930162520101) (lf 59930162520101)) (lf 3375413)) (node (node (lf 450388552522678276) (lf 864783497096069160) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 8412670172895966150788) (lf 1144050653250650184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478821) (lf 7231862345302922264590) (lf 68726792478821) (lf 68726792478821)) (lf 11543904395))) (node (node (node (lf 1122313) (lf 107213927809064) (lf 1122313) (lf 1122313)) (node (lf 7583834153) (lf 864778000343236638) (lf 7583834153) (lf 7583834153)) (node (lf 46734814781461) (lf 882803943590625306) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 8191246166121964421146) (lf 16712114389) (lf 16712114389))) (node (node (lf 117108257235091) (lf 864793392365174842) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639529) (lf 963857189192777758) (lf 8120639529) (lf 8120639529)) (node (lf 8322285652) (lf 936857579513495603) (lf 8322285652) (lf 8322285652)) (node (lf 115457101795695841518534718) (lf 8707800059272789360708) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 9298023799943902789678) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 693629117995892744) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 8412526040113556504708) (lf 837768496401563700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 882803942382665736) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 8707745986390446866446) (lf 62129856929895) (lf 62129856929895)) (lf 136352529252472))))) (node (node (node (node (node (lf 286727) (lf 85772108652568) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1008908580776837178) (lf 6912548903) (lf 6912548903)) (node (lf 1477220814650114056) (lf 936823497270362120) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324271) (lf 8707754993589701623822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 324281164007260164) (lf 878307491728326696) (lf 324281164007260164) (lf 324281164007260164)) (node (lf 7516717096) (lf 92369446633512) (lf 7516717096) (lf 7516717096)) (node (lf 12544308434414017740820) (lf 1062947928685772826) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 8707800036183045177370) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 102263910432826) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622837) (lf 1008900885806055464) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 999907980940656710) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 999906878006476868) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080563215) (lf 1144039659006836836) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 1116988373153153070) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 8707601867903835865096) (lf 134706081079493) (lf 134706081079493)) (lf 3490135))) (node (node (node (lf 1335435) (lf 86871888715806) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 1026943870007279712) (lf 2751782921) (lf 2751782921)) (node (lf 1925259) (lf 1112470481350590478) (lf 1925259) (lf 1925259)) (node (lf 70926084202577) (lf 8781343814799604269076) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 42882966872070) (lf 105564660129856) (lf 42882966872070) (lf 42882966872070)) (node (lf 93091568007182266614972436) (lf 864786796436258862) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134423) (lf 1112503468176310308) (lf 14430134423) (lf 14430134423)) (node (lf 2040053) (lf 8707745998485074772004) (lf 2040053) (lf 2040053))) (node (node (lf 10268893331) (lf 105562445316160) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610971) (lf 92366493515816) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144037465621446814) (lf 1112518864292118608) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590849) (lf 999913475076243536) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999903581552459926) (lf 1144052853146370172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532537) (lf 1116998268757803072) (lf 532537) (lf 532537)) (node (lf 15504023721) (lf 8191246156226359771144) (lf 15504023721) (lf 15504023721)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 116561320050772) (lf 4630814725) (lf 4630814725)) (node (lf 7114014754) (lf 94568470216728) (lf 7114014754) (lf 7114014754)) (node (lf 1712209) (lf 1071934784022142990) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 8707745989688981749780) (lf 2056437) (lf 2056437))) (node (node (lf 13959831694) (lf 107214061240366) (lf 13959831694) (lf 13959831694)) (node (lf 417831) (lf 1116998271174115392) (lf 417831) (lf 417831)) (node (lf 16711950489) (lf 1062952873400696883) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 1071946879858491428) (lf 17114816731) (lf 17114816731))) (node (node (lf 84122774184073) (lf 138551552344136) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472891) (lf 864793394579767354) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181475939) (lf 129754385612908) (lf 7181475939) (lf 7181475939)) (lf 3522823)) (node (node (lf 811043) (lf 117658214334550) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 9298276011418640646208) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 7674512145478718750734) (lf 909419) (lf 909419)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 878300893987373086) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 1008889885857742872) (lf 7449468943) (lf 7449468943)) (node (lf 3320801289020732096530) (lf 1112518860265586708) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 8121131109) (lf 1062930884510711828) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 7084306415907579953182) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 1112503470323793988) (lf 14967070875) (lf 14967070875)) (node (lf 139105000128748) (lf 8781650081564498575420) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6862900449933387776138) (lf 1135024766928781398) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905906333) (lf 136350985551984) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382426180) (lf 8191020976244990836744) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408183)) (node (node (lf 125905692565667) (lf 98967590404148) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359175) (lf 9298276029010826690656) (lf 56629748359175) (lf 56629748359175)) (node (lf 68177238007908) (lf 738668412804562958) (lf 68177238007908) (lf 68177238007908)) (lf 105562781081664)))) (node (node (node (node (lf 548899) (lf 878300893584719896) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 1008911879311720512) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 999873892053663752) (lf 745551) (lf 745551)) (node (lf 4649083970763082022958) (lf 8707800029585975410702) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 84122371432581) (lf 1008913530189774888) (lf 84122371432581) (lf 84122371432581)) (node (lf 417811) (lf 98967590502452) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 1112519960179884058) (lf 14295802005) (lf 14295802005)) (node (lf 991351) (lf 8781650062872800903194) (lf 991351) (lf 991351))) (node (node (lf 6641530511650192507012) (lf 105562444988480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 783718698971414568) (lf 12416524441) (lf 12416524441)) (node (lf 4649011904371877396558) (lf 1112518863621029958) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 70927023841401) (lf 8191291226307494019142) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6375858207) (lf 1144040758518464614) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 864790089333997620) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 7674692286165279014920) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 1597603) (lf 11544002627) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 1135030261064368224) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906480325) (lf 846754799298174990) (lf 15906480325) (lf 15906480325)) (node (lf 8657969261) (lf 8781388850795878055956) (lf 8657969261) (lf 8657969261))) (node (node (lf 96216999387271) (lf 123158389948512) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025301) (lf 837768497206870068) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631495) (lf 1071955128611618852) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 8191246171619522560036) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429642899) (lf 1135012668542779456) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 1116985074618597416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 114357799878707) (lf 8657838175) (lf 8657838175)) (node (lf 70926621089889) (lf 8781713150650979549278) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 4362330137) (lf 94568201715736) (lf 4362330137) (lf 4362330137)) (node (lf 106115624304824) (lf 9371900858127027437632) (lf 106115624304824) (lf 106115624304824)) (node (lf 136354878750888) (lf 8191291192222633558024) (lf 136354878750888) (lf 136354878750888)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 125354795688036) (lf 11074183301) (lf 11074183301)) (node (lf 15839232173) (lf 1008892088639291416) (lf 15839232173) (lf 15839232173)) (node (lf 61578087612488) (lf 135799216537614) (lf 61578087612488) (lf 61578087612488)) (node (lf 2056439) (lf 8191246162823429537812) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1035935128356700206) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 10469900360) (lf 1515699) (lf 1515699)) (node (lf 136353804877976) (lf 1071960072789655603) (lf 136353804877976) (lf 136353804877976)) (node (lf 9372081034554964132026) (lf 8707746011679214305340) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268876937) (lf 1008922877850550356) (lf 10268876937) (lf 10268876937)) (node (lf 103916399599773) (lf 1008911881190768704) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 5682236760618164142088) (lf 15504023779) (lf 15504023779)) (lf 3408153)) (node (node (lf 1351717) (lf 136349912006776) (lf 1351717) (lf 1351717)) (node (lf 450399549786701828) (lf 1117015860944044104) (lf 450399549786701828) (lf 450399549786701828)) (node (lf 15906726115) (lf 666610818766503950) (lf 15906726115) (lf 15906726115)) (lf 3506559))) (node (node (node (lf 11208302727) (lf 963857191004717086) (lf 11208302727) (lf 11208302727)) (node (lf 130854635823270) (lf 9150593950447406153752) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 1112519959777230868) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7674692296060883664922) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 1035926879670681652) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 94568603779102) (lf 4362543157) (lf 4362543157)) (node (lf 8389402715) (lf 1062957272185798724) (lf 8389402715) (lf 8389402715)) (node (lf 1139548161054703804) (lf 1071960073998024764) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043618172539877081226) (lf 123154631360608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401632412) (lf 1144050656337707128) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382180388) (lf 6051225685288554807304) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359035)) (node (node (lf 99517413499013) (lf 11543904368) (lf 99517413499013) (lf 99517413499013)) (node (lf 3763523140191886262278) (lf 1144050653250650224) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 139104127393965) (lf 8191201123528620867598) (lf 139104127393965) (lf 139104127393965)) (lf 123154967126112)))) (node (node (node (node (lf 1204357) (lf 1035911486507892760) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1144019868133081152) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 1112518859460280328) (lf 1679555) (lf 1679555)) (node (lf 139654017663206) (lf 8781650056275731136526) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 756683911430455428) (lf 1116999921246863400) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466515) (lf 116559776546900) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 882803944261713956) (lf 52232641470535) (lf 52232641470535)) (node (lf 2040055) (lf 1071941382300352538) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957683957892) (lf 963875882702389312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 7896071247040891846696) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 135802974634054) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808625) (lf 8707863110767084290118) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 122606218076311) (lf 138547794247792) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 864793390553235514) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 846751505326768136) (lf 16040911075) (lf 16040911075)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 98966516621364) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 136349106503792) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 936826793187762190) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 7674692292762348781588) (lf 958563) (lf 958563))) (node (node (lf 711647915559436422) (lf 136352529481848) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 864793393506025530) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868629) (lf 882808893070671932) (lf 16711868629) (lf 16711868629)) (node (lf 8523833451) (lf 8191291207615796346916) (lf 8523833451) (lf 8523833451))) (node (node (lf 7895918115861830975622) (lf 116561319460936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 9372080988917983051816) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 1112518865231642718) (lf 8657838175) (lf 8657838175)) (lf 4759827492747350900800)) (node (node (lf 4295213080) (lf 86871888756766) (lf 4295213080) (lf 4295213080)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 16644866216) (lf 8707863076682223829000) (lf 16644866216) (lf 16644866216)) (lf 3449251))) (node (node (node (lf 1105927) (lf 10470121584) (lf 1105927) (lf 1105927)) (node (lf 385063) (lf 864785696656195608) (lf 385063) (lf 385063)) (node (lf 15034097868) (lf 936830091722645524) (lf 15034097868) (lf 15034097868)) (node (lf 2056403) (lf 8191291198819703324692) (lf 2056403) (lf 2056403))) (node (node (lf 82814444134824463330082835) (lf 1116999921649516590) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2023609) (lf 1117015863360159840) (lf 2023609) (lf 2023609)) (node (lf 778331) (lf 103362683920444) (lf 778331) (lf 778331)) (node (lf 8658067573) (lf 8191246184813662093372) (lf 8658067573) (lf 8658067573))) (node (node (lf 1269787) (lf 116561319690324) (lf 1269787) (lf 1269787)) (node (lf 106115557138589) (lf 1144019870012129344) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 7674485120582419595272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375401)) (node (node (lf 234209173339127812) (lf 1008893187614048286) (lf 234209173339127812) (lf 234209173339127812)) (node (lf 954875284410613892) (lf 138546787516488) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941613) (lf 8707556835206096961550) (lf 1941613) (lf 1941613)) (lf 13087506576))) (node (node (node (lf 13355835527) (lf 107212987826206) (lf 13355835527) (lf 13355835527)) (node (lf 4362461225) (lf 1143997876692451352) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 738675004706947098) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8707745992987516633114) (lf 7852433461) (lf 7852433461))) (node (node (lf 378330957612228612) (lf 1135006071473012788) (lf 378330957612228612) (lf 378330957612228612)) (node (lf 4362543145) (lf 864777997390446622) (lf 4362543145) (lf 4362543145)) (node (lf 6443188308) (lf 107764153057348) (lf 6443188308) (lf 6443188308)) (node (lf 115457138711704186634747966) (lf 8781541999571487998020) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12617752730) (lf 1135030260728823904) (lf 12617752730) (lf 12617752730)) (node (lf 4362592315) (lf 864786790799114286) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 8191047997842755108872) (lf 130307497681093) (lf 130307497681093)) (lf 3375433)) (node (node (lf 8412526040113757855906) (lf 810743600102408238) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457193447558) (lf 806222407751811080) (lf 126457193447558) (lf 126457193447558)) (node (lf 1135037413930401964) (lf 7305793436785970806798) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 9664593987)))) (node (node (node (node (lf 1204359) (lf 1134990678310223896) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9664593992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 74775381598216) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983726) (lf 1071934785230585870) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171595) (lf 1144021519011135528) (lf 1171595) (lf 1171595)) (node (lf 33538661720085) (lf 11544002672) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1112497970618089508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 846766898489557028) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1026926277485690944) (lf 5838675991) (lf 5838675991)) (node (lf 8254873627) (lf 9150449844055423057960) (lf 8254873627) (lf 8254873627)) (node (lf 140202699579551) (lf 1112511167710609488) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743041) (lf 1062958372301406278) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122606218043535) (lf 1135043454868357240) (lf 122606218043535) (lf 122606218043535)) (node (lf 532543) (lf 1008911876090298432) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959)) (lf 3408241))) (node (node (node (lf 303109) (lf 107215269888064) (lf 303109) (lf 303109)) (node (lf 828755251310133384) (lf 1144050654458658936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302181903) (lf 999897533097164814) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 846758102396534804) (lf 811091) (lf 811091))) (node (node (lf 114908697059465) (lf 139651064365182) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002839869819446395028) (lf 954868684588482624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868569) (lf 1112503469786923068) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 8781650068370359042084) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677893641) (lf 126456924258376) (lf 1677893641) (lf 1677893641)) (node (lf 68173815038004) (lf 837768498280611892) (lf 68173815038004) (lf 68173815038004)) (node (lf 8657838161) (lf 122054381592670) (lf 8657838161) (lf 8657838161)) (lf 3547567)) (node (node (lf 6442975256) (lf 98966516662324) (lf 6442975256) (lf 6442975256)) (node (lf 811075) (lf 1035933474928508992) (lf 811075) (lf 811075)) (node (lf 8255283307) (lf 1062924287440945160) (lf 8255283307) (lf 8255283307)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 138548935221372) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 864774696171208728) (lf 7449468967) (lf 7449468967)) (node (lf 15034097808) (lf 999897533499818004) (lf 15034097808) (lf 15034097808)) (node (lf 1728691) (lf 8707863083279293595668) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 864790093830291508) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 1135043456009207928) (lf 1564839) (lf 1564839)) (node (lf 6376087635) (lf 891820486345408580) (lf 6376087635) (lf 6376087635)) (node (lf 8389500989) (lf 8707800054874742849596) (lf 8389500989) (lf 8389500989))) (node (node (lf 49481915809819) (lf 1144030866671910996) (lf 49481915809819) (lf 49481915809819)) (node (lf 139101174472861) (lf 116559776186452) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 639585922467348488) (lf 55531981545509) (lf 55531981545509)) (lf 3391797)) (node (node (lf 450388552724029444) (lf 1008898685172187176) (lf 450388552724029444) (lf 450388552724029444)) (node (lf 1630279) (lf 1144052852273938504) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 7305649321597894688782) (lf 68727060930661) (lf 68727060930661)) (lf 11543904323))) (node (node (node (lf 22541666164743) (lf 878297596123529256) (lf 22541666164743) (lf 22541666164743)) (node (lf 4295344168) (lf 1008893188419354654) (lf 4295344168) (lf 4295344168)) (node (lf 7852433477) (lf 891797393312735258) (lf 7852433477) (lf 7852433477)) (node (lf 16712114357) (lf 8707755000186771390490) (lf 16712114357) (lf 16712114357))) (node (node (lf 117108525670547) (lf 107214866546746) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639513) (lf 1008893185466564638) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 936857586157355078) (lf 1826911) (lf 1826911)) (node (lf 140204578824415) (lf 8781587035567761784900) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2080595991) (lf 125353654616164) (lf 2080595991) (lf 2080595991)) (node (lf 4228341807) (lf 1008901980485648430) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 8412526040113757855876) (lf 864790094165835828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 1112496869227397128) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574827) (lf 8781532962685419290638) (lf 69826572574827) (lf 69826572574827)) (lf 138548129915004))))))
set_option maxRecDepth 524288 in
private def p34268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c43141ad8fa625940d680a10eca15043cb8329110a18fc0bb882a8c7f0d7c41543298fa625940d687650a82146c27f85190f2e0ca4406863f1f992036050880782ea20f231fc86f004a005414c810f06ce229a194c6bd100e0ca431f4807814220340bb8806901b0d74406463f8c7e1a0c375835f105918fe35e8699071a1c1c2fd889905fa009400a887906be0d64088883710660a2433586150c7e214a43cc6bd0d1e02840bb86eb0cc61a943d987430f0221147a38848906702840ba835910651e5e04f801d002a1cc47cb87f48ecb1af434c8f870e120dd41c98399072e1d9443c879710221cc440c4879910a1cc44484797823a0bfc3cb86810dce17b44538731116121be41e836511bd1e5e347886f0e6223f44618797123d21be347890711a225fc3cbc28b040a199c43c476590d61cc443a463f8d1e081c35287b30e861d943c08797059a164c31f849d12020e0443748f78f8e1eca0d6c1ad0fa622e645c87270e46249a45cc9970e6224ba3adc7a50eb506b63e981ad11721c8c45848d98142027c28d81a49133028442fc2930d920cba0d6c1ad06b61f4c41dc85f0e46215a419c83705fe1a3c144866b106620ec413820506fe047443cc2cd0eca1d0c3d986a4835b1f4c43c81ad11321c8c4484879903e1c8c40c41ad8fa60e3447b81ad06020eb2194c11f023a21ba0d6c8d9040a0ca408f811d10f21c8c4b081ad10e923de04f826d05a60eb246cc8d10e462362194c2fd06521a3c050890b05160dfc16687650e861ecc0bb885705fa1a3c39188f70cd61a924b2c7d312ca3f3c4568fcb0d7a3f1c7eac91b0e6225ba7e3c35d0dda1bac3428fc692cb1f4c397871913361f4c7ea8fce90f3047c08e8965035a21e27eacfd50fa61cbc05088b106ba3f340bc8856905b0d744164fd58fa63f4e399872f124d3f461cc84a30a4525de7e8897b0e1e25da7e8c7250e32269a7e7cfcf12de1c944cb4fcf8e461cbc4bb490b92161c8c4834fcd804a005435e86eb0d061a1408a4fcb92de1c5c4bd4fc99f561ee2160c29105810ca6050829306513f1e0138015049617b40fd4fc58d4a0a8c7e1c8950f6906a60d489770e4e246a0d4c7250e6624ba0d2c1a505c206a27dec6550dcd3ede3758491022906b61cc81ac9f5f1a143754fad8d7a1baa7ccc38d07650ca61c38328835b028404f813303591e6e3d2879a8f4f1d0c3d386429f273e343a64f818e9e22563df875e911b1b2438447e78e861d9416647dd8f8e1e5a3e9cf930fa622543ee888d0fce1f6a3d1c7a50f45223634b84c7097e223439a8729110a22641c686bd1f021c223f3c7e7013e3eda3f3c41d013e3ebc22b47dd813e227438e888d098e3efc06087da8fa73e4c7d687d31f32027c3ee8f950fce3f0c38f8fbd12353f0e04f897b1f7b131c7dbcfbf01853e5639a871d12651f9e3f3871f10051f763ee84c71f2a200c38e87ee8fbb3efc3ee47ff86be05da3eec09f018a200c38887ff0fba0ec24a1c5f50dcd207632c82ea8fa73ef47df87d31f6e3eb47c9881d1286027c06287ee92871ca43568fbf071a027c1d680c50ffe1f761ae87dc903b3efc34c897309a2207426985b50b6e250c394868708d2153c2258081133e30147e0c6bd0cc13efe00e801501313ef67db8fbb871a3d8a7c0c4250142027c0148027003a00542918f8103451f4e7db838d1ec61f4a3fdc689057d1f4e00e801501323edc7d6809f01861fec1c686ad09820ebc7dd809f01861f4a7ddc0a1004a00541ab811502e93ee61fe8c009f6f3eb47c98f951f6709f43f34fb192561cd44b94fad9f26107422d8fb10b6e3ecc7d6892b0e56267c35e8681116b1b9c2f688b49f5b027c00e8015071a3d8c7d64fb39f263ec42da85b70a9e1a6c20e845708b6109c014801d13461c7c4958fb3097a0c2c1fa83b305be0e2430d85a29f6b07d42c64fb3813e007400a8fac9f63107422b845b013e3ebe00e8015098e3eb604c80c09f571cf43a841ad8a3e06b279fc2931e7d3ea614986990d9219827d3c2d90cc10aee14882ba857f0a4415f4fa586c6093a7d1c2b103f53e8635e86e69f3f007400a8f9d829e026279fc6c91e7d3e6e1b3885a9f333e543fd4f97813203127cac09f018d3e4e20e809f003a00544c98f930132025c2638457018d3e4e04f80c10fe93e4639089269f1f17042f14f8d8f8e1e02139c6bd0e0d09c613882df04e51bc60e4821e85730a4415c46ed8de2191c37643b585260ca21d8c3b505a20ec27c5cbbb17ca1cc45f44f8997822fb438a8bee9f0f0e343844f8589520fd2250c69509410fde1e183f69f070a5c0968f409f0304a40938523084a00c27bfc09f01713df604f80b70172025c04a8133072a0c3c7a04f7b8772158c02383ce9ef3085c10a86189eef1a043304f758b9a10a27b9c4e30cc13dc62e685f49edf098c0544f6d89ce10a27b5c03f03b53da6023822b07fe017c0434f678b8e09741214f65862208fa7b1c30b07653d8624e8f5f8c861e0c7aec7bf0f513d6e31285e09eb317042f04f57859a1d747aac7c70ec93d4e09f81b89ea301940544f4f8476025a7a6c42d08b53d2e1cc86bd1e893d2620882429e8f118c24e4f458d32146c3844f4381f204040184f418d36084c1754f3f87260cba79ec6990c2a3cee10d85a29e7315142b44f378a8a164a350c68f0d41) (ReplayFast.packedGroup 6 0xec2082c10502e91f160ba88268eff12f4294476f871a1d4618683b286430a2c190474385aa0b440d1473d8f8e1f12374c4e10322057231fc2e1076518e6067815c8a1b0d64087446189ba0572213c43f00ca029a1fdc015003a0ca60a78094854b03bc3ff41ad8f8e1dba0d4c39504d900a619480290352249c0d684c10986264c40c871b13363d2c0d78874835b02840d68175035a00a419481a9124e039c4aa80a102ee18fc1b284c711e6264c1778677054906b6014885683531cf442b4029865206a4213841d013e118401484c10d060fec34c86bd071a1bac373882d04e60d740d64029835211841848f9908c206a401485ab07f71cf41fd885a805306a423083290e7a00a41fdc71710c500a6213809f0a1a185c1fd8271106612ec21386170e7a213c420886300522122286c73d0b52216a1fdc4c70b5900a6014801d092a0fec20e801507ba1cf401285ad098e04443a8863907c618042864639919a23bc4a888170c0a03bc1e58e488a1b3bdc1e5884488c31ba419481a9084e1074014801d002a11844358f4b12661c5c49585a9098212ec2d5890f07ea0f5c49186171226245c48f83e30c020f2c77b44618dd20ca40d48427084a107404f8029004e009400e801502fa118449585a9098212ec2d5890f07ea0f5c4918913122e1d0c48f83e3126614a41e5850d1de51186374832903521c5c49986bd08c2130c34186e70dd6109c20e8025002a203431c88790bea0d8c08746398bda229a230c6bd0d32109c212841d005200944898461122e11d4091863909fe1d8c17a88df0d0a1bac37383630bea0a4439dc5710cc118e64898461122e118c0148025084a11d4334868f0142208c3f285a70d0a247c48788df07960bd435287b50e761dfc24380e7100d118633486bd0d321a3c25e8519121e2044384866510460bfc170859b0b4e1a94259891f0f6a11841e5873b0efe121c0738638903f3f0c3ff46e9865206a4398881f0dd120ce050863f106521e6213841d014205dc373883b86ce17d240fc6bd103e1a042d588b490471af434c84271075207e2138425013e00a40138025003a1d0c2d4881f1f0a166c332481f903e192479e8822906705d442d481f8d7a207a411c27b11a9207e213841d0dd61b9c7cd85f48fcb1af434c87090cca0b643c0c5970cc11d0e35e85ad0cf2130425d8475103d1ba638f8731065206a4213841d0052007400a89a30b52131c26084bb0b560f644a483f70c2e263c411895d12d2261c34985450ce6118c1f1811f0796127c77b87810c421d0c3c6856686530ca43f281a9065220cc34b86790b5200a421380270b56155c04f86e90c320e5c416432986520d7443c88b0910b107422b4879865210741af845710f12206319862f0c523ca243cc1a90612027c1d980c7071a1fbc38e886290df0a24401c66b1005214e2548522907b0e2c1d9482d841e09b2401c68f05ea3f123e9c23f05be0eca374c6bd0e0e3e9c35e84250cca3f4438343298352109c212841d013e00a401380250fa60ca418886790b56115c41e86e912de20b440188b08dd3107422b86e9100620b448d871f12f520f633c86970b521af440f8475094620ee384866510570e5c30c480384960eb41c688028dd3107421385f50dd222b435e871d11790ca60d48833061220ec19489730e3a20ac4d14329835220cc1848328907706a4419830913260ca64158328906720cc4b789930e66249a419cfb110661cbc48d48338e621ccc4b747d3814205dc3e947e5905a246c3f2897a905b3e547c8899a9007027c11d80c50fde200c38e87f48fa71a0c7d687d290570e341d6481f8d3216a42d585570cc20b6416d870704da18623e9c3b110c61f4c48d87e58e3e25ba3e9c71d10ad0ca67e5872f0e32266a0d6c6190b4e17d20d4c7d303523f4c19441a98fa60ca40d481ad1f761c641d8835d11791d8e34786691e8e1a9447b8780865306a419481ad0fa61d8c7e5830b071a0ebc1ae88ac8ec71f4c1948fd48ebf0b347aa8756835306b43e9832903523eec4bb4329835a1f4c050832902ea130c0738103029e1d7c334866b11c91d7e40f809f054a03043f242a585121a3c05086a50f6a1cec3af82a5066205da39fc73f0ec5207e17e82f511011ffe14482a4865306b42618845097a21243e9866910560bf434788410d4a1ecc3a18781065220ea3b2c07d02a9199634c86bd0e09126e1ac83b08653118c347832907c6214c34d849b104e048c7a384ff0a1a218c35e8f87107a1cc442b449b8142027c0d281290a36068c431838b0e3620f2194c0a1013e127c24d812309fe069441341ad8fa606b41948665103e02840ba88628ccb1f4c0d683290eca2594012801501ce20b444e89a70e4e199449988330ffe0bfc34784b5129225a4040811f0d4a20de7e48144906702840128015021e05dc1ad88bc905b1f4c194881f8e2e1c3c4cb47ff82221e5e1ab83b08ecb207c387882286530ca43e9873d035a218c38b88568ea30a441ac83010d0a0af239ec0a10ffd18e6050863902f220f231cc0ef10dd0ca60d689650fa60ca4073863f0c721cc438d899a8c7324cc4088639110918fe0508025002a044408a836502ed18e617f868f0142027c25a890f122e020408f81450e9a1d443a1873d0f021ee43528639093a13fc28681a510d50ca640680a102ea)) (q (ReplayFast.packedGroup 6 0x1c121483384b63d423e3c0590f7f096c05447b780d63df21e7c041079d0276219809c8f63012442247af8d2620ca3d6c6931e6d165634985948b271a4c2c943cd87720f321e8c3b907a11eae1dc83ce893b1a5424e47a58d2a3d1a351c68f0d451a9634786a4893f1a5424f46f98d221be237dc6910df51bf634886fc8def1a4437b43f187760fc21f4c3bb07d10fbe1dd83ee87db0eec1f642a385120a8a153c289054d0fae1dd83ea8f230a4c48f477592c210cc4ae47478eea1d1a3b9c7750ee51d4e3ba87528ed31edc3b447458f6e1d123c5c7b70f21035e3c580d68f0f1e2c3c3477b8f161dea3c9c7a50f251de63d287788f531efc3d447418f7e1d023c7c7bf0f1d1dc63df877080d31f1c03446438f62190a3b5c7af0c851da63d586428ecf1eb432142cd8ed60b323a5c76905991d263b382cc81af1d2c06b47418e92035a034c74100d11d163a280688e8f1d1c0344f51887e3d4240bc3c1102d09ce34c8272904f0f044134f878d323e1a0b5c0a102d5059e050816682db02840b6416f814205ba1f9c3c307e502d604f80b4817b027c05e47058d321c12197c293065d0cb6149832c8e1b1a6438647078d321c1a0b4c0a102d111d61e2847487af0f041eb470b8d321c2a072c29701c90af614882bc9e771a6c79d45a38d36168a1fcc3c307f10fd61e183f48aaf0f1c2ab43d587820f521eec3c107b90f6e1e083da87b30f041ec41cd852a073205dc09f017502de04f80b689671a742594ff18ae616043304fef8dea183a7f6c1d101e13f960368fe49fd715647f4c2211fcf163c2d84fe580de0baa7f1c3fd089d3f2e24a813909950276200844e8137026c009809c933f1b7c27c432b80be2272044c0890656267c76f862f1dc53d7616686431eba1d9a4cfc089086618c476c432b81120cac4cf8fcb08763c8c3178f2683ff08e417541f783fe00640fb40b9813e01d413480b89fc311ac2764fdf832a0baa7eec00b02c125864b0843b087a3c924cfc433086a18c478b432b81120cac7e584330dda267c12789f29faf08f41754f9784aa09fa3b6c2cd0eea1db2195c0891f9610cc21e8fd707420ec4064832b03363e5a195c06b0762027c46f826904d6093c54988a902ee05ec273804901b600c40b78295065619542ea81cd085210c4247858507b53f6e01581149fb316dc2da854f0b453f5e4408f2c9fab012c11d81fe9f973f2c7888fcf8c663c7a7e5c62f0c623c524aac24f03fd022e1e0842b07ad0226044843f12aa022c6f884110bc61b646fa4fc9813e139c0cd8fc881172554044808b08763b9420885e30db23ba247ec3a90db22852045c08b0112255447e80bf1f9e364c7e58fd38a82115a7e5c0350856115476783b11f953f3e2a084110bc63f3c22b4fd18782014c1ec4fcf817e10ac22a83b11f9a01047e586d91b2d3f2e02f83ff1f953f3636c8ed29f972f345d281b50109234605088d09f9305a400f80b69f8f1b1c3844fc59046186a453c035114d3eee43e88a904ee22827d8c6df14293eb62078fa78db63e6e29e84f892ab0e844aa4f9782ee25927cac53d177125561d889549f230a6408a4f5585a609ba4cfc6df133d230e00988c2934711a4330408b811210cc0458edf0822178c21989a31dbd269e29e8ee293471b6477147a98f52190a4cfc6db1e55266e01081f8918700840fa408b811210ec2198411011621d4791408b811210fc2198411011621d4707408b811210cc1d0808b0742093c1d886ed0dbe2d5244cc25502fa237a045c28304aa237c0be819b1d0e103c44c40899186266c76c86d91db5000604580010111266e46186db1e3e1b7c4614997819e05824c9c20f04dd263e149832a930f027c03580bf016d25fe2ea85d30cc1237e04f88de92f70e840dd4977849e07e24b9c3c1009a0f624b7c17d037525a60fd82ad05d525961278a9292c3257478984411e1d257621b84351e3125561278b5091cb097414148c3918623924a8c559053207f24a4c17d1267096c052492f827e00dc06780f0925700b4214492782720442491c7030a49247e361832a92370f1c33048c391860e8414184110bc6096c703491786160eaa489c52f09f1243e08a890b8532077a483c2ad02292406207863891fb093c4f748c39186239645e8ed891ab095412148c391ca10441d088d502fa230c2f181bb0a6e3c7a47bc47709f523ce23b811491cb104447988f702fa066c1d0809f11ca104420785e305060a1c1a081b71e2239fc12a829902ba18e40658e5111fa36a403580bf017123f609c822b1d62013c0bb810e91ef0e8446ac8bd11a923ce2f18ed891df0ea40dd48e58a76233246fc0bb017a01ac06448d5813e3b64141828704aa088405e8013004201ac6d4822b1d620d0414c824f03e9234606d84e702d1233620784f8918710442f18f16917b10442f148b98d3a1a6429448b588ee2122458c419115b1a7434c8520914f057400280868d531aa4330489d806a021a44cc31b02bd22460268098911b01c41fb4879891e044243ac6df0bc521ae20b841d10c70a5c14a803090b708ac0eb48578b360fda427c5391e0d212602083cc908b08f40a680989067081c79b482d8a76114a413c05307b5208e34c839311191c2634c8708902f01341ed4811917224ac4cf872b132520360e18f6a900f170420a47e586be) (ReplayFast.packedGroup 6 0x41be0c284e102b93fb67f68010a06705444834fdf87da0fbc21d849c943309ac46f48499b1e21247b48e98909339bc26e81771b1e00d402f808502720ee4424847720b638dc0198ded009e0444064801f019605740be80b680c7363c01a805f010a04e41dc884908ee416c71b87ab006637b465d8cbf1dbe3dec74c8063009e12544bb80db022a0ab47ef8edd0336139c294816f14320e4c800c07300ea0baa7efc5310876135c27c85dd082928660198ded136f032405b49778772416c71b8edf1ef63a64027803500be021409c832b04421eac2ac884908ee05dc088802b12ed22d60cc8fde8f9f4204214406387be02241f54033806632e465e88331daa0f0c03142098cfe1ab415d41d183860042019cd8f00b2428476e820900663b541e184a91f0a0fcc00f81d102fa428c80041d18952139c0b78f470a5100ce0198d8f006a32e465e81d11c6e08141ff8ecb0dfb014414e420580b2021c0428059087e029c0c3814304090a762179032840b428421f8f5107d6029c102818b03621db43c4849d0f4a136427b42099b1e01648508edd0146030c737817709ba060484c815f0fae26dc0ae9001014a3b54069844506fe12a477089c709421e1c3e78f8500f2068c381831f0dfa274a019c0331daa0f0c65c8cbd0412018e0388f851dba110c0c6853109ae42842888513015606e40dd84f700c601841c282f908c61db43c4849e841300cc76a8d8f00b2428476e84a907e6166c837410d838642c2019cedf00ca10fc051810d000600cc01a803d008200fc6c78e371d963a640a79035091e429c20c801f022205dc858816f02fa029a086cedf00ca10fc05190991cde3d4405390a102fa061c0c58edd09ce22d41048e3701b64014024814f02de0a742188ecb143211dc08683d10ab2158c74c90a7047642de01081fa9433053c02480db09ce426c08a829914323a642b181c303b928660518cbb197e429c15b802304ce3b844e1c97f1ed90a760a7804900fa32ec65c8cbd197e0f2424783db022a1a2414e849507d60fc4105840b0b0a1ddc15d82ed0fcd0a7626785290b560c1c1c98fe51121082676f88b5213239bc03290a11dba139c21f80a702fa028c073817b02d2007c06582091d96120480780f30ac604e48538e9884133b7c073817b13863d4403283bb213239bc8508edd09ce10fc053817d02d2032c0088209002e22d403e818b030e32e465e83c908161ddc3f3814101e203cc14e84771d3216141ed49c38146031c4e148b5a13239bc03290a11dba139c21f80a70316061c0be8f510776028c65c8cbd1b1e030c0e88e3701b605bc85b8ecb07fe22d450c50b7862e014424783db0b0a3a640e190aea16b0c5c859c1c1215d42b60a8814905d528661f583ed010a42b450c41d18146030c6c790991cde01948508edd09ce10fc053817d077632e4073813f02f6020c0b489ab0196037c0aa801101e21ab40e888039006273a858c317215f170412350ad8f4a082c0a190ab8eda1e22854c0491f39429e02580c70129429603d82eaa14711142cd8ee0a143110c84e490183022404053509f819e03ca84ec18d014d426e2518474a133019421f90978302029a84ac2670155424e2e68f6d81423db2848c0590109423e09f8084863b0c7418f8f5c81d3070c0eb80e9002142362cd85b0a1170ee482d5053885e414a844c0cb02d1421e7c28edca10b043c3458110a1070e241d650818ba241fe2e78660a0fb043c088868b057541ee1f6825520f3163c30c44f58da213d280dc5c70386406a83bc4d708824172485c4770796242c08941198232075a83ac3c1085e10a2839c443123d41c6110808690f3014443c506f9ff63b822c4c42f0b1141b62e690028323110c0c8506b81ba11d2834c02b03f13dbe2228f6e8b1316247e8506784560caa08cc2990227046400b8112a0cb08ac44e506389d21982830c05f006a0fb43ccc32b0f560f342a282070b2619cc3cc878f0ad1417e1c78790a0bb171c20a505b890221220c8c191014d41661e083d907ae10a42bb858708d613943305057890203ca82ac1c31ecd414e2be8972a0a31734827c59b0c2e18641cb826d04320fda826c8571dc1412e36885f08e7715ec39d50499dc2171c823c3c307723e1476e904588824022821c5690f261d9a7a4cf49123d41063cd874a9ff711147fd503f8ba2173c81ec489091a198281dc4dd02c140e626b84f6a06f15fc0fc5035809a40ce24783d691ab1a0c375413191aa3dfa096c2eb025a04c4018503181de020a2f3c6d90c5e179a817c5dd09f540b600f8094a057070c12150298b360fca813c6d90c5e178a812c4b907e9408e25483f2a043003c121501f87fe0f3280ec58512e53ff60e58ffca037099c12150198c3e149c2c79017892a0fc280ac0772027095405e501189ba057a2c5c41309f115e62bc858b0cc1403e24083d0a01b11ec24b80d108cd402e2cb8fa8801b1374006815ca013135c20a500788ee13da006c00d0829265e26e8996a00b036c0b450038b361862800cd8f1fff01640534ffd8aea165c2ab4ffb80b23dba7fcc07701793fde12d80aa9feb096c1224ff3847602627bec5251e8f1b241c9898e9e6f098c7a846e983221ba453dc005014d056676f824f0b8220bc5488a7b02b210524b0c07710ad257603b80b6923f016405448458152))) (q (q (ReplayFast.packedGroup 6 0xfb423f85451ec141f6288849507e9416612d8240a09b096c824c5c10485411e11d81fa8f6f01c41fb87b707e93d6e0388dec9dc301c442b4edf8db214f427e46a385ea1a8a76ac2e504dd39be0228cbb80be32ea71bc0771bdb0f0c7c243938d920e4c3834cbf872205b265dc3ff211d289650d8a2507c628a2424c17d037115de27584e903c715dc2c3866082b3085c2aa81cc80c7158c765403383c605640198ded00c601ac0e18f67209905660318159009200cc6f6806b1976036c0a78849013202f4110825503c600fc0e7824b0386090412181db062e16e42e0855902de3b7c20c85f49977078c0318049039e00cc6f6806b197632fc737817709ba053c04c87b120fa032c06c815d1d3205f40e18f672091269e110829903ad05660ac81e3007e38dc0e7824b20aa0dfc7708edf0b9a120480785590be61b444d384fc9d9716ec7ad437f8386158c2e08f6b1eb209e4121415983c632fc65d80331bda018c0ac8ecb1daa05ec0ab83bb039e01f404f829d1dbe094c0448a9508161ddc0d6837e909300cc6f6806300d632ec65f8195033221247ebce99027202621bfc1c30b82091c121841506fe136c190429d809a0f04217897307ae15dc81f829d20793b7624084f69d3308d47eb4d8f82a6052c17541599c6e078c01f8e6f02e6033c0ac8d8f1d951d062e085e482b3033c03180331bda027c65d8cbf009a056421783d720de3b7481f905883c700cc6f680631d321d04843904701b6012c03583c3013e00c40a78f8501323b740f1853109ae401c08a5087806637b43a083c300c63a640358e371f0a3b7429884d709ee11dc24090bf1d95411e8238063029e00cc6f680631d32012c0358ff2a08f1d047378e37019e00cc6f683c300c601ac83790869f3b0c1415e474180c63a6402580331bda01ac3a08ecb208e3e7402080631d32012c0198ded00d638dc0bd900f0ab208ec04c81391092416c0b38169017a13ac1c7898ea1130f2c490505b8056032c0fd829901e1411e8238e98a09302f41358ee0a08f1d04765904700c6012c0198ded00d63e7611d8f9ca08f01047378e37019e363e26e84810c7213dc65ec1b101e532e6134826b05d52b360cf8a4d83420baa3a0ced50776018c02580331bda01ac04f83c10b123b7c3a08089149a036c01881c12162170420a84d509ae05bc0cd8edc949b018c02580331bda01ac0bd8e37007a42fc23b858512e6106411d80990272212484480f28e831624737817702b238dc2478063006637b4035814f104e22440f6811282b313740198ded132e18e418b817d01120562257c53120710a762758428840705f405e410d81ba12bc23a40639b1e00cc6f6820300c63b2c1ff8ed507860a72031c20300c6363c0198ded0782043476a829d80ee3e141fa8edd092a14c426b829d02fa1444220904c853b00cc5668dec821b00d40198ded00be1d045268e37091e014406d83d707b60a7420c85591dbe243c424810d02dd243e09c8081121d293601a8977827e08ac041490787ae0f642b9903c909305f40cd81b90a623b723a0c05f077600d4737817721761d0471b805107b615640e880cb0016045c14c81dc8e83017c1dd813f019e3fb4041420380c6363c01a80331bda32e465e82031d960f343d58f7b08fe11e42af87411daa0f0c03b8f8507ea215c76e84951dc214c426b9047088213e42e2850f0f4e1bd43c1c7bd0dc11d060318d8f04063da47654203806a00cc6f6809f0782080c76a80771f0a0fd476e853109ae25dc27b8e3708ee014414e83d707b63b7c20c85590e82036c01881c1216a07740b7829902fa04543a5c13903711d0673781772179080e0e7803500be0cac8478085044238dc09c848f00a20a741ed8581040605dc06d811505760c1c267849507de163c2da420384a22a52031cd8f006a00cc6f68cbb197232f465f8e991092055c5268ecb07721e0c009802100ae01dc03980751daa0ffc1958063079a1eac82d8085044211fc23c85591c6e04f40a181fb0e820ab400882eb040615241ba85690f261d2a3c1ce99149a3b2c6c7878307fe3b5442b90488f073a645268ecb077221246c78035006637b404f8cbb197e0f3482d84771c6e036c02787831daa0f0c7c283f500623b7425681c90a62241c566c0c912b9241e02780db02fa06640dc82eb0272241a3c1ce99149a3b2c1dc8d8f20b638dc027884901b600d43d583cd08f211fc0ab80331bda027c65c805f010a04f403187410022070401880c90fd51d0606b87410f2a1e0c2b485451fbd018e2eb8062949b363c42485891dbe014c01a8585104e0f6423b848f083205ec71b813f01e6032c00590b102d925de073813f02f6293425e8acc9093363c0198ded12ee162476590c100ee3b541ff8848a18325dc2c48ecb1cde13746c790c107fe3b541e18f8507ea215c76e84951dc214c40c284410a2143064bb85891d960ee40bb8e6f1b1e00d41e6884320b611dc71b804f217a3b747c288491da925de6c780331bda430476590c300ee3b541ff8976a1873b7c86183ff1daa215c77085bb208d430e1dc81771cde00d41e689771086416c23b8ed51c6e3e1402790bd1db943067378d8f006a42ec85fc585104d42f626e8531030a41bc31c81b90196249c71b50bb88ee123c71b90b9827e427a853c18509c218e2851c2d1034d) (ReplayFast.packedGroup 6 0x47ce20991e18bc2070c86882792091261e03589872396466282fc35120bd3f0e8f08fc30d4547c606d8166a3df12ac29146138c2610a28f6c6750ffd042634581091f3947ae10586030f5947a61848f98a3cf06b43ae51e5871e09b28f1c6710ffd478633582a2a3bf1a1415d51dd8e7a43da8edc6b506411be61cb870a8d5f1c5435786f8a3b30e3c19751d7871e186a7eec2450482104c7ee51d5872e43ba8e9c6b90df1473e2ac83ce82bb473c0ae51d187160eba183c307057941ee21f907aa39f103c05351cd8e7a1d5a8e5c39522354726024832882c313740b051c7861e0baa8e2c35b07611cde1d186db0e6d470e14082f70505470604081b1173d46fe1158286a37b0c8c13751bb8a7a46e61d49164a36f10f482e51b58ffe19dc33884fa80bb016c02e51b392c23c228d8c05b027a020a8d7c077006146b6154823903e946ae21c87bea35314ec2284e2f89ba0c6c0b0800b1c5d187e210861ea34f0c241d951978746465a880c5c722014696187823ea34710dc22851a1827206fa0c3c061030e029a8cfc14f0135266e009899aa33b10f41f6519b9eb63c0a8ccc06b1efd465e36d833ca32b0e6430d4161863605828c9c2b103e946460b888d0a31f03640a38114a31b14b48c5c43508a1462621b84351e09438e20c90e2a30f16ec2f1518585160e043b6517d86ba1bb20c5c18b1ffd45a621b862308a124ae05084eb064a24aa7e8c42b1fa117162dd85c5208541ee032907b0151440e18d8161001642ba86bc3a1050d41f62a084589f0b14c426b899e9c5f057c120817d21ad31be21583d498db135c29890a1031a015c83e43ed80be0fb23dbc4110bc101fe8be8e5b082201fc729843b1cc215048768e65204e39a2206c5630bc101fe8be8e5b082231ac6378e610886373403f80bf0f6e01340258e491c5e10342168e650ac6461c2f2440d9cc2110c6e6917d1cb602fc8be845b1cb501fe03f847718de398420784f70a5e39a203fcd6b18de39842218dcd00ee14c47c28e49081a06ec29881bf088637340be81850312063c05e825500fe0f3c040827e98d315fc2f9407f881e13dc23c83cb00fd10361d48e6880ff103c27b84f90cde00d42068c6918da06fc0a19103044e08ac03f87e7059a1d243c680d7002215243d486d50ad1440e01a91029f0b103c29884f922fa396c21583d50afa461c7324c6fa30a39948be8e5b0a8245a423b845722fa396c1e18f850042004c254854118d631bc20c842b0a46148472483990082429435684d1061e0c141e890b10ab207ec71751878db239a28b4c3c31f0a01e425485411eb645a4265831302a946168be8e5b23071504876518181c611d28bec4331ca610e46e68077088e10d46f6917ca2ff09ec0dd517d9cae10dc730517b82461e92852c079214945e63978b50a2ef024c1878154a2eb066c0b751738dea182a8b8c53f0a6e3c8a8b7c14f09a545b602f83ff0109017602e87e6a2d700ac00c81149fb7013c7ed81fca2d312a426451678c66114a8b2c13f037d458e03b83f4a2c31a943c787b4925724ac0b6515f880611328aec013216d456e21b862b089d4566027811522af00ac0fd515587620c528a9c04d07b9454612d827e957f292c55880ef157d453e21c844ca29b1a0c373514b8a36041e1cc870a81fb041c07e8030941327b422589ea940328045088333141145265488a8f06662a4a5a5c59b0c3209b45a3c07707ed2d165a38b55168a0ccc5a54b47a2922d1c19b8b40a2930cd419c8b3ea28304248a051478256049c0185145880600ec0425143887202a2374c4430dd104be0978030a2831a2c15f513f80b2029289ec73f0c8544ee21c80aa95372a7c54d85df15451a8e33586a2a27319c4370513780820f3289ac433089d44ce21191318d361a6430b512f80720164043512d809e043a1e7c3b9079d44ae7f28098a253005c0098136a24f0f0c7ad8f8500ee0302892c63108a1448e2f0855907b5448631285e2a23f05f4291511d872a09ba88dc095012e083c6c743eb80ca0faa88cc4dd0c71445e1fe90d4829b053488ac2ab021d444e02f83eaa2230ee40208481082a40bc1e8510f8bae09323adc75b0ecd3e0604c84bf07e90a9e1538f81028917e6103822e8be717cc20d85f8a21b14647c3510b89ce05aa884c03110c6085417551078d7e1b042144385870a1bda882c013004207f2881c27f010e095402b80bca203097412250ff8cd61a9287ec6b9064143ee1ab83aea1f301dc7bf50f78d5e1bda87ac42b12e543ce318809ca1e317342fb50ef8d7a1c22876c42d08ad244e26b89128ee314b426b850e8eb31dc43ac50eb88ea41fa874c693210d439e23a9080a1cb17342f8508780be135c8434cbf997e4012871c4230be9438621990d4a1bf137427b50dd8d2e16ba83fc5f90bea1afc83f50db8afa3dc286cc4230be1435e12a80baa1ab14ec22650d380be423e01a908ea1a3070c0ed50cf8886063405550cd84b63dbc865c007209143262cf82eaa18f007c04c50c589ce06aa7fac3171fe9430e2458660a183173430d48d183362342101c255040542f609c8114a177067c05b50b5800a020a0f1c4e509c6078a858c0470ac60f42256c4ad07e9249e01d83cd124e0212843c4db09b200ec1ff83eb010a047c843492788ee249a3c1c7a70f05421e1e687ab07d6)) (q (ReplayFast.packedGroup 6 0x464c66982c9058e175c20183fd0e8a01a43e0874d1dc60b24161863d0c76051429d8193037e0ea437042c58eaa156414482c520b23b8c6508c57056205c454742c58ab2334c32082c9051e18f416382c505160a3402083b90022015c3d5840307fa1d143a387cb0f12127c9188f67048210442098eef04aa02f40be819b1a0a144428a85330ded404e145828d20260902697cd9700652336145828d23521044123475599a617cc3688755032600cc1458289067d1d562f986d10eaa34bc81d8ee31906315c0b888d1122634623aac6d119a6064e29d81930806233486a41939dc640ec16482c3058e0b141dc853b232613e487d84d70e8a01a43aa874d032605140dc52458b7248c2921c4a50cc1490600d802f03e948fe15481f6a47b036c0b742bb8d120aea1b9c69d02660baa0b1c36b02c60dca86ec69b21b93fbe2208feea4770ff489a51d3856207da8e0c4370c4f189c8d45117835e4702153c2f3054d074601f81d0a1f710cc88b500d8776403276dc0371db538fe01c8e3e87d710fc1f54fc385ea3f0a0a6c0490299153618090fa877f0efc2a640d7851e035a233c3bd08cd463e024918e8d5f0df435743838706474a87fc2f521fd43f61c190fca137138c84d523983420e5c05e5199817e46628a0c30522813ff62e98ffc988f334c623523785160a3491ac5c7048d48ce51f8a170e4e29027c0c5b10b6e3e042d1523185160a34123522f825206aa916c3a9050548ae18083b2a453189430652278476026a912c0c11e9944560a891149a0b215c682503b851e0a2c81d5193851e0a340208010905720ac30b4ee380823b8a8a2c04f2325403e020900ea0b30a34144803f03b93bbe2ac828d051201040ee857f19593ba624090b09dc70a3c144848101e93b6e14782891d3f04fc0784e3f851a0a2442d4df5851a0a2401f81d69b2f0a2c1448cd787420cea669c28b051a4162510c05f2289261e219840107d9200e05f8986840b08146cb8a211dc6200c71f83291bea334c7778ee110663b6a669ca211dc608146cb88031c7e0ca46fa844504c63d440558edb031a335a194c049017e01ac1944803a44a3a7c1028d9710063b6c7ad8ee91dc23bbc5108ee31da6334c05f8df49da711047695225840a365c4018edb1dc23bbc7ad8ee9088201c45108ee3009608ec04b80bf1bea3b4e0c690949007288477182051b2e200c05f8ed29ddb163c80b8522900708146cb880304763a7c7768cd31c7d3bb61028d9700920ca40358ed3906637d2669ccd31da62884771848121623bb4216907d08be3ba4295903899a7288490e8ee2900708146cb8a211dc6026c0a788031da6414c90f89c584a605ec4dd4803840a365c04d814f1c7e00f466981390902403c0bd80f7138a26e426281d510054886324867b0b4616c28fccd8f0131288651082051b2e47e476d83fd08663b4c8298eed240b18c48d451f9840a365c7708eef0c5610dc8fc8450944314ec51051f9840a365c29a8cd79eb63ba266ad0cb0f7d287630c844304aa247a128c0571bd908161288ed3040a00cc2018a1d22b63bba50ec2511da60814019840321aa10e42198df512c23b6a278c435240108161288ed323f244dc66b8eed09e2158466a85bb040a37d450e9120a3f3094476984f107fe0f2c76d82051bea01dc2578ded1dd113c666b8eed04a23b4c01d8cd50b760ee41e785e507a20ffc76d82051bea13c403b84151bda47e266bc2511da610b466a83b908ae150483b8ee89537135c27c4a1d84a23b4c1dc8cd319ae11e427884f31536110421e8a1ca3f31104774491b878a246a66aceef23f23bb421682511da6115c66a82051bea258476d8f6920c210ec2a08ee8a3f30944769803b0b8233541e791370ab211dc1028df512c23b6c02f832b010a088409c85b10b1e0fbc90b84951dd215042654cd584a23b4c1ff8edb12c2481254dc4f9082a17742a386b10f0528862268439086a10cc6fa8a1d9dd238dc76d425199aa3bb451082510c4a3bbc54d922084a309448fc8a1d224e3b6a8fccee923f237d4911c4430f8d47e65108a1d1db6487c4b08e9f1dde08ac879c25d0501288666a8eed006618c45108a1d1db601f41288e37018928868c68ee8943b017c66a8eed006a43cc771842b243e3a7c1158a9b01063bbc765855907b2014409f8e3e84a3487401982511db633547768631231a3ba46f684a900ee40a48fc8df484a34874019840119aa287412889ea943b100466a8eed0b0a28743768a210bbe20b2910ce9f243f16147e8521d8856116a90dc4b507e9486625a83f2a42f0eec26b921588761052909c6190c3a0e642ea8f4499b31bcc30b4cd5885e0f0466c8cd50afa0f541ec903f002a17c488388d4a423135c27d520f885e15f41ec520d88ee482e217857d07a9482623b90dea40f110c6365205840a37d2901c04d07ad480629a844c87d70ffc1f551ff831a110c8fec53123f7135c288420580b24284774820523f33fec77751f382d605bc06d817a840b08148f98ed323ef10ac7e94205806a01646698cd7010a04e410285411db612a422b84cb085611dc89b8ed2a3eb10e486a51f387fe3b6c818c4a920512a6e54d803f23e610ac22b852b09ee11dc1eb801300a2013442b8e3f1b2e3b6c115805f2062077a54dc5d70dda073c129842b0ab20f64028817b1535) (q (ReplayFast.packedGroup 6 0xfa40ea909aa427484c97acfcf1059484e89a863324264b5e2788f30a42744d4319843302ae01ac04f92f5049a4bdc89b844d08ee14ac909814f02ea2a52909c06b0132134c26592130d2e12ac46f826b1d31484e11e81a1033e02c496b8f4124254b5e11e81a1033e4b5a97bc8ab10c54bd60358ff304760f3c2ac92f3a1ba351c88952f19aea0ffc4b08e7a8d5319842c186a8a5df0c6c88052ed862e1b441b652eb89220adc08a52e98c2a16ba973c5bb0c194b9624a817d23f54b8e26e8edc98f301dc63c90f8a5c325846d445278d3a1a6429346a985d607fc35485aea5bf16ec90b5297a52e1e1296ec6ad05d54b6e2e185c4a5b30aa412752d7846a3a641b992d58d2e1342969c38904dd4b462dd9044a59f258475652cd8772421c20a52cb805644b2964c5bb087a1052963c38d0e154b160428087027208848ac40dd89160372961c00700ae3dfc960c25520914afe0109274a57b128c33052bb8d960cb284dc2072521037606e909aa57308ac7e152a3a5463cba510ca21000208ac75852a5a54a3ac295bc7a904ad4ad60e585568c7718ec7fc52b398ee163c1fb52b18c6618ac79a52af844207ea956c47722b14aae95292a992c23c7a953c5c90b96410a952c43300be0fb4043822725214a8e4b08f16a543215c76c529f9c6e36e294ec1fb0056045a94dc3a111c93f8e2198fe3253318cc6df52978f2615a263ccc7904360fda94ac04f24e94a4e1589158a5233ce43d687dd0f194a3e0dc80cb21794a3603591c8949b32e405e8d0514994a2e1b081fa9fe7012c7f94ed585c23b52944c3391f854a1e0e09048a50b037c0185283875214fc0de528185220a540fd527f886e10cc78e527d8c6648b293dc58f18ed063e1cf818f037508de11b823105d5126606588f284af095c12c8748824b0334033813b0932049293cc25524d549de0b8816ca4eb07e40fd82b1049d49ce0fd85591eb149c609482eaa4df09ac8fc4147828e036409b526d830a25ea935c5c12055440e26e9102a19343241fb5269871e09ba933c62b18ed33060258237198149960be9014a4c710dc92a5261a4b20ffc78980631d590dfe1bf8d82a4bf158c8f0c5c123c1497601d813f019e415a161c19b058605ba92dc5c1242d49666c180631b65495e21e92558c4a16ec12e85e30c1e1834140828323861abc8e685f8a4a7434413c902aa4a314fc6d6524f84aa43e2926c53d1e29492e3178db4a49316ec20a52479e220ffc6d85245801603d2378c8b50b3a1bc291ec26b246f068405e5113a226464e46f826b223b09a46c75113847601ac0d080b11a0a363a85dc3a90a6e06ea838c0db20d305c40885063846a16742da46f1916a02c43785013815e00c20ffc23303fd3bbe06f816e9beb08ec6974d978b821902697c06b0096026411d806b199e09a4682c59d0de1333e0a98d8f116a2862660c2ad03e932b61d48f2a89c30614270851099531bd45e24c9b81b605c48964c95890212ba645c4e72479320e12e8c7f8b761894220860c98f3257488e90f898ef171c12e860c98a30ea41434c478a7a30de1d281ba9867027c035804b10c530be7938e5d214e3a2a616c01720d130a662c8c05027e0002611c05720e2266a071c16f052e038c8404c0b82f648f40bb4bfb80e642ea5fcc4dd09f12fd60cd8b3f817a007c0b74ab98832108c2fb43f98d361a7403b83f89567137426b8d76952314b429c8dba91a310cc21a8da6919b146c28f84cc8eab01cc0cf84ab01b2052409b474d8d360fe23a3c43d22251d166b28d75214e36ba320c4e1082918f609c8221000103c609f908f000a03c2164c4dd09ae3a120afc4e1030a057a123c297052605b20c9c43700fd01a60c9806919a60a2c14682891b2e30bc1248c2d1bea41641238241246e38fc13c8559082216e413b8c4717ea3b846198fe3186e10b42f8835d06c62e420c9c04107720a34147801100ae0a2c0c9903b24623d9c1208411082616e412a80bd02fa365c63c819b199e0b24660419380820ee4146828f00d2004402b863d0516092481d92311ece090420884130b7209548cc80bd02fa19040cd81931c7e2fe2320c2550c8238fc6568ca9059314c4164861a8c832fec6058df50a6209dc0dd463d8c7a34bc02083b9051a0a3c008805724621044145828d0482404c29d91a902fa45fa31ec069051a092481d863d0326320c87d8f671c7e31fc6458ee117f118f6771806904920a2c14682890c7a315c6508171048237d413b827915662ae41a18ac48c7b01041dc828d051e004402b863d080638fc02f84f1193637b4654463d919a0104146828b05123d9c12082790c7a075c5fd463d851a0a2413c81d7195a43ec7708c9a85931bcc289406999a601a46cb8c2f051240ec7718c29184605c41648a8f056230b482c85590be50b0e00f80b6832740ec63b4069832601a431e855920b2365c161463d885a49142fa434d8a8214920c9c34d0ab241640c9834d0afe3b8c1a6855920b201a42168c5102e2234465484d70a6213e436892310b7217da31dc2550509145606d8171009e0ac408b434d85160a242f982c906a60d9459f42c985160a24547834d15210b1e05f8f4c858b13ac8314193a076064a161c57f1929064e2bf8c7680d31d540c98d2f1b2e01a20c9c75506620b14034903b190501a62ac83cf0772) (ReplayFast.packedGroup 6 0x47840358ff31d7929360be90bb11dd140e21d8d96801b0104076807d011e00347f68a4d1bea237c12a925f0a0537d604780ed001a3fb4526807d039e37d4792877524a937d646f82550b2237d42ac8d0c9beb08ec025814b029e01ac04f85b10d36086c79d865b0cba0f1c0e58d8f006207e40fd838f01ca093c1b0910a949b052c0a9806b017a02dc12a826b04d2024c2c89129149a37d2894cd1f1a36363a526c06b1499140e75d85031d593fb603580bd04aa16440358ff31beb23bc6fa4fe3a4d638aa6fac0411687478475e48ef8ac63af22c8c62f2459003602080ed00fa023c0be8591027206dc5a183a107520034792877500c64952006c08f0066053c0be806b013e066c0d088ef1c9a396c71185bb087a0032477c04100fa3434667856311dd333e2ac804b04764a046674d0d9d963cb2667c23b009604e42ac85b120b61a6c6c781c903f607e4018829906c2210c656c3cb01ed2d0e09c817d036e0ea47938d331a623f8c92f8ebc949b34cc6988a4c94433c940318eb691df3aec92b8eac8b2301ac7f9804101da023c2c888ef00d63fcc0cf81a11442497c3574a2180d63fcc854925f1c5516460358ff3008203b4047859111df497c75b46af9946329c74c4591833601ac7f9817d0082497c88c8e6a8a0716ec312843d00c6183c89091c30506183414086af0b22473411742a985520baa23eccad09fe11f479481bf0a06417223ec1b922e23caa076c08f01da3ca447788df144208ec23e4a2184aa023c0358f29008242a472c8a210272171c121800b20ad2886047848580d6121479448ef80d623bc09c848491df05f451044859fe611f682a8eb881db03b4242808f08fa3ae4035804111de434411090a9192a3962477c3cb095d121604784ff1a4e348c02087ab11de053c72c90a71d0e333c134848511bd23be23e8eb911de237c12a826b049a2d0a477c4ff090b05f4242489986c2094a242cf2b22e223ba23ecd271a4601ac7f98df5029e3a1c8538e5881db023c7888d271a463c8c65680ed027206dc0be919281db023c65688991a4e348c7f18eb91a4a348403580411a1a237c12a826b04d2070c81582410b96172413f82210452088c85480991cb203b41e885590b6e1ab417584ab225103b602083b9079611f424281dd0c8603bc07681b71fda019c8c24d0d9a4e348c035817d033e066c0d08e991d0e42a488c8e589133023c6938d231fc63ae402087ab1a1a095413582691b1e093444c8b4395de29640d78a9504fe2d340ea854d16853436047889911bd288665681b69133349c691806b033e068474c90a9211639621f4d2931cb102462ff850e811f023c1fe8403012218ac31883e925c236f21f4c3e9012218ac31886331e6a01ac42b43e9812218c4319808f07fa3c7a048c08f0806288404880c907d201dc1fb90f912c2163c12a840d231a4a7a206c43725cd0fa6048808f1442100c1fe83e908a210448138dac87d30ff420192508123288404883e912c23d6c8c68899082210dc2068ebe913346347ad84510a7e22640318ec091332584224cf5b1e650fa604881cf011e01ac7ad8a21080646344b08ff3027222649318f3281230fa404880411442023c1fe918d24be3aba1f4c091011e0ff48c6806b1fe604e444c8f1a81230104510925f09fe288404783fd0122112468683e922d111260358ff3029e04e404783fd1442010404891a9082211240c985e1079606e4079817d00164b0446f527f87961782048c06b01223ad429f911387520a0c12a896f017902460358ff30272024444cc3a9250622641414a21811e0ff42018a211b5238dc684d18d1b6d28868898d09144210dc8898d09144201ac9594a21a31a2882684c08f07fa444c93f8d08a227023c1fe89611a12112488983a91e3d444e1418255213725bc46f4fe380d60d2c8898ff29a13114429f8f1e8c7b134c31e85b6811f34240474d0d9d6638dc75f4a219c6e3cba047c08f1a1a28841ef8961213618ac71b84f1254528867f18a210c563b0c78e8f691b793f8e51086331fc617ec02091370f5619cc9528f6925513f8e94c8a21a26a114c6d48eb1144206d48df4d0d9a1a4ac40478d0d21363f8a909c30105d5426e71b909a9fc7073c93f8fe30c563c748308dbc9fc749fc2274d0d811e258468686330bf6073c02091370f5619cc9558fe31b51343691d92f4811f023c7ad8d0d0c62456c2278453086a258429f8f329a1b3434958808f1eb6343484dd15b089e3d3e21a8f2e9a1b2584047c08f1a1318c45a4d137089e114c27988bc87d314fc75a409180d63fcc1a58d131a2e444a047c08f0122456c78e4091811e4ac489a408fa5ea0244035808f069609344f5408f8866023c226917125ad023e219806b0082027c1f4824d089a1eac89a85590c662d240a7814b22ee023c86e85b125ee16746678e949693296474a819b03622bba1f4c06b00823fcc11d87ab226a156431992f2812301ac04880b9016e3dfc1ca83e91a16343c6c784f11e2e2fec504ce9901350fa60358433226a1134295834b049a28221a5c04b1e9d05ce35684d08123055c2fd9213009601240478091049a2a545828a59226e0f3c0b982fb0ce60fa46848d0d1d6239442af822303aa11f409d831d16860d2c5a443e9a26e19cc23b8433226a113413e852b169a132c1ab84951686))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba526c4432011288650c86810b6d28662db85b50a9e16324eac31b1fb915d62c185750cc123be0a8849109a522660c290ba8eb71b647cd4745a0de061494746b3890235aa320c049100518361588c9a877f071c1df45c580d602fc1a542b78d4e0adc248868c83eb0a640fa45618ab24ab208cc0070231156e115800089bf0a6419d448588ea25fa075c531153502d62738bf4811f053c7f940899ed6002c230400d801a02240648c7912c2022604480eb001a023c05a925924c23dec7568ca1194a3aec2dd843d259902d6047800d011203ac24280b51e261894765825d1ece156414080070016070411084df252a393226fc041027e423c1e580f2816b023c006808901d61214064804107fe017c07683cf226e08842ac847709be013c93a92c5038200840f282b1055a4b0405a89e504ee47444f444df87fe010402f80850772170491884df07da43a420a44df887a04fc03f4485839e0ee46038c031b4a36cc2dd843d25923b2c89086b30ac2156c312825d18ee495414091c30bf2137c3ad447d89a6122c25943158d5a0c521bfc6d90bc506f62e0902681db0ffc19540eb801a032405c80eb01da039c0de823f05da1ab41848303019209344f889e913ce19ac35287b5112a0e843ff41bd81da023c006808901d60104064837f003e004c02b81bd08fa0ffc7568563045642c40418477121d11f603980570026007c02080b9226e3dec44e8085124e11dc6518ca70272045444c847d016609ac4ea82eb035e0c044f4447d93ca09dc3cb89e886ff023c006808901d603247bf837f049a09544ed822b0b223af2076c0eb0112023c00680c9017211f47bf80ed06fe093412a823f1fc60c3c09f89ae88fb03ac0208089011e015c0de847d07fe39344bb8eac88fb01047bd8085027e38aa0dec08f001a0dfa076c04101923dfc1bf824d04aa276c7f1822b19763ab2075c089011e003406483b901da03ac0de848507fe340c67f847d00e607fc13585c488fb33fc6818239017202dc7bf88b504aa0e54978904903fe002c3aa906f1e1d06f607580ed011e00340448041019202e40de83ff1a0633fc23e801f004201cc94a855907a211dc28182eb04d6023c07681bd07fe340c00680c9017233fc044804101d611f4039801f00424a542ac83d108ee140c17585c591be05f40d08f0f21763c52281c04f206511f63208f7e837b03ac047800d011211f42ac85c481d703b4047800d0112010406480eb044206f41ff8e4d027e020c02b8502837b08e406480b9181230140de88df016e09ac03981fe837b301460481bd116a067c3a240eb81da023c006808901d60ffc726813f0c1a190612a85911e29183646f817d036e0ea478a4503827e02dc7bf817d04aa170482481b7000e002c04180f304fa49fa075c0410192359407580130042140c2e2d24b1eb1140e2ac83cb03f636d414c859101ea095406788df1aea05f40cd90bb1b5d03ae0758f7e81db023c006808901920ee41e7855901da11f4110848525862272242c239019202e46048c051b4a121403981ff04d6237c45a81a11aea140c6d7450788761902242cc05181202e405b8f7f116a09541ca90491aea0bac005906f0eaa36ba23ec04f01924afc0278f7f24ea095494340ed8112023c00683cf0ab2010406480ed1aca393419582211cba16441d482551efe004c0108c2303f628341f4c355076103b6044808f001a0f3c06480ed019202e402b807307d2088411c889d185230240de8a1903fd0fa602b8559211e008400981fb0522266c03980c9017203ac46f92d9037b302445a82eb03421d12076cf7f04aa4124003908f01d709542c88db48113003404792471b623c440448f291b6234946908041087a3da489b919d0e8e1eac2a284630ce6171496640899e223da475c805f00820ee42fd913708ee0cac04287ab20c2088411381390ab219cc21d808925220fbc231811f093a1e143c985690a92004407583e8801b003403583f70b1e3d6c047804112c203b40de800d00d6023c076847d029e054c1fb89610b1e3d6c1e18c33090a141c2dd862508823b2c3068c2f2029141e2cf83f91cb6429c74488b51ff209542c88f2c890b3c9412e85911e4d11f6020806b07ee25842c78f5b1fe606f6510925f19063aea076c00d12c23d6c04783b91e463ca422080ed027211f2076c08f12c21212006c0ed011e010400681bd199e23bc5268041011e03b400681bd199e23bc0a7813900d60ee4025823b0a0e15647658f2d0a6e1dd61d481be8a0f13fc3ba81390b62163c57e905b1cb616ec283862522e52bf604f85091e76237a284c3c7039600c2283c5b10b1e13fc3ba8f2d1e2a16dc2dd86252592182c25f85070a122bf2477c14f00d602f412a859111de2d0c0a784ff1a5d23be2c884ff1a5e23ba667c08f1fd929365268ecb23c23aea526c5631d764b7c75648ef8b2223ba0dec00d01da023c0be8d97027206f45268d0d001a023c0768d97149a053c2b18c2f192a38aa617c559047616c42c7806b008205f409c81bd029e13fc047809f036e0e840198c2f0332333c6418e5a949b01040be8139037a053c27f8a4d225205f409c81bd168544a60a78d2e949b13fc6978a4c837b14dc1d481bc9a5f08ec6998d311a5e30ba6cbc06b1fe6003402080ed011e29346cb4df5852204526cbc17d2176) (ReplayFast.packedGroup 6 0x13d623b84f499ab096c66a5347801a03129a2c00f1ecd442e605910a853b028414e534384ba48b29a0c3b909ba105299fd07303360b0c03a926901754cf62dd862510e94cee1b386eca657066c292532588ee12ba821c3ff226d151e2a385dd0d62410a8d1c62b23454c6e03580bc8b17162c2f252898e4e4a225f4d31b264a2edc38f8be8a64b1c7439a8bc8a6371cc43978717177504ae02782b103f904a6094812b016d4c663878a148aaf173c2ab52738c5a0812904c53922cd46be7bf8395016d42de02590b70131438628b8428a1b7100487047758a7a1dd2823c15519c540e61c683870d9d318e0258c629a2310e448f4caf80761eaa655c4390f8d327611582809903027c14a8297078646ba63ecd131dc23532631c295052215fc8234b4b885e436a4d6c52d2071056e110857d0b61055622382db05b20b3c16e8b4b1a22027c006815b19da0f0498880c91826318c431805300a232ac11f8c6702aa08ac09f89ac98c72d2c0ad8d11088e003467693111826015c03b8d0b0802434c98d8c6282b72d2c2238d11001a0a54148863102b631f49888c97009608ec9394c7d888e03243188b4b1a22003404f8c7d078601dc87c83f710c609542c78281081a2584657805319e531f622380c902b618c4688829318fa300464e918d1a0e0b0c2c28c81104e14ec9044c018c624a8a0adc631254649e4688844702b6032487c81cf0c62300414383a91a2531f65a584471a22003498c913519b9056e93c81cf0c622d2c2238d11001a0b641678293052201ac988918d19d202f40be819b18fa09347c7815b0da24cac65b5311813e4c42688cd1116964cec6218631231a30fc81892a3186934466889324a677096c992533983661142992cb4b264a0a0c29d83a918964cce21c845096974cec5a5933d1a2309749994b4b813e4cec99c8b4b088e34448d4533da6764ce493e8d4d262b10dc8d452ab84920daa688c43708664c546888cf300ee43e495580c8a6774cec2e68b4b20054cee99c91a9086610e45a584471a2630d429f83a921354ce65a586330c5635342e690031a2610cc87d8cf720a643542008c1ca62b14ec87d8d112672457c60c8071262a12bc64a8477261231aa99cc439086a312403b931496972d2c36893390a7613e420791a89697095493e853b05b60b6413785cd266a4ce499d8b4b19ba10cc228533b85b60b64137826d21f625846895339a67218cc16d82d904de10d4219933a96970b6c16c8b4aa67734f48188d12a67314ec31982db05b209bc136844d12c2344c1fe840119ee414c60e53378456434299ac42f0afa17c2999c25b18914cc61fe932fa26a4cb63198204a6570ecc1b54fd5849215fc7ea52478806491a994c631264f10e48d453258c6618c46a353238bda1632990c3a1115128161d0883e93ff292c0d88ac0866f27fc5028337142932be60c822b195d3006600822b19394c7e20984faa54710cc8d450c58386010c951424785b20b74149829702ce4314123531d8b4a133a987c293052e05f40c0818d18fa4c3c674531b80a20a4414b8035091e045409c8084a6333ee45fe840119b93ee62018fb8a62f1b4427c53159bda34e2989c54309950b0e27382c2a62301ac955530f89ce05ba986cac9066e2ada985c62d23514c26024814f1be949de2a184d2864b036c1929276a60f005c0b753058a623ada981c6890cc14c0629e8f26a5ff14c479352fd8b0a4bee028848f07b54be60cd92f78a4a4bd625a8528a5e7066c05e52f189ce066c29152e78b1e08842d752e18da213f296fc31702dd4b660e1926b215e095418b8b3ea5af0d4c2f952cd89ce066c0b442fb81960344066816f0f521d240be82f705f606da965c3172587066c64552bf863639ca956c0db24ed4aae1e0804d10c54aa60be8638a54b013440152a3853e0772633cc6718c60baa266c69d09994a7e0ba89baa5330aec8ef85f2a52b088404d481d8c9e20723c8c791076a45223c8ca8f02da2a4c3c8833915454a4e4e689c10e3e274a947d2071b6d4a1e1b08114a5070c5c120527f830229ee53d8460a4eb137427d43f580e20fd2931cee11e59442670b8ee11c090866884821905d54986339847925b5496626d84f8a4af19e43755235862e48d2090c6db1225035e09080d6a4ab10dc70b4b438b8e2d0a925d0311c35491e0208feca46315044295213979a1cac5cf51e784aa40aa8e8c6db09f945ce26b9172a39b086c2d750eba1c643aa8cec18108c1464e0a7860ca30f037433051738dea143a8b8c38d0c35453e03890a89beb0a5c6fa500582e24012894d1e7064143a634d86970b6941ce0cd80b6a0c3060431c4553878e154c2144969809e4a04010807312d1416e2a0845e96b314f45ac50338522484a80ac22103ed3fb621c90911ffe06c48a74d0580ea34120adc31b215e002c0ad4fe39fc63c541ff8db49fc70ff42018dac9b2f13ac4c781669a5f13540b74c8f99fe0ffc6024c8d991a323c1754d25904605ba690c4430829188636c86209a1b166c42b9029211a16d425285830d5a25fc41590a4999f008400c80949977195c3734ca18d021b9a64dc6990c39320e12a858f0819308e1588c22985f106422d4c2989ae3642611d2cb228918863109186981310e42274c03a0e63ada5fac5bb0c4617825a1c44515fb099c4224a9b858a)) (q (ReplayFast.packedGroup 6 0x3ec072532d95be1c8c3878adca5d707240fc52c98afe16da7e6c6d907992b8e36d8fcd07992b7e56d8adf0e2e2b8a873c5f71572439a819c3890d36086c8194103820605ea072c2bd0c960392952c6df0b154a8631886251dfd46663019290952f2a6455184f3152d0846108919884eb083c05882749d9f3a6476752739d3244aa927d2170bb603aa901d3570409447e20a80a709aa447a8efc82b21dd471e03580b9012a025c8d78129238d46ae0f48df0a333083401850bd8a6212bc0df8477217945ce3628704a2d308ec8cf515f877241da897c68b03f93dd604f8f7483bf0d7c37641d98072020a001c1df00060762746ce8d031a375a2a8c5510399195632386550b19449e0e681590aa216b288dc3e31b55444616f82d1047d1f3e1e081e30f9d41e62738c8b200a3df2812c5cd20e93a6e74d9028a01b06140dc4fe98b921da2429c4e710a53e268438dec97eb158c5fa4eeb8b32155a773c42d08b93b6626b844322213b3e04d809700de363a305c41b0c153b3613580bc9d3b13ac2748ff09c7709a445a4df18606477a6c9c1e904112fae38f8bea955b2ab413c8adc8d4719ac40f86a29a471c6c38f8b2e9a0b331c7c493511789333606490f899970134664c0710131331e379935291df08cc68246ab8d5623ba15bc583056d141e1dd85068313013c975412583120492662c4d7201932fe06d8cbe98db4c44952410d89c604321dfc5c9077d051e0368146938b0554691490f8072243a485c04712150c76145831c8c4f1b142144497a2961be405d43cd892e3bac63686270066332c66389c5017e364c10283a90c5214f48df8e9d243e3b3c1e68ed91c6e458c04e8495088245ca1e6c43d0799271663686270066333466489c51b2637c49a48ecf18da08141d883a90a7a06ec506817d07fe33126f8ccc9199a189c0198c6d138a364c71d813f0eea08124e2c641138a200a24bcc6d0c4e00cc6668cc9092e364c0359199017e4724135911b138b012c4e244978c4e00cc63689611db2125c22b842b1d9e0ffc10283b10dda2e7629e921317a1125e313803318da258476c8ccb198e150410283b10dda02741d48df11d9e0ffc5d28ba90dae1c8c5d384bb1ed22e741e784970a8e485a6f8c627006608141d483b12692487c0bd8253152531b67668df10c4e00cc636809d0a823b9c21f8ed9224e117a773c6270066150420d84191dce05f491885231db212540328f511e6e0fc412a90791dd53b9e7ff84271b263d6c76c4c6d8886063463684271db13b366f88ee7013a06347664ee78c4e00cc83e8df1224e20cc76c4ee5845600d476bcf6b000e020a766d0bb040937be026858504760f6c0fb81091121189e6f78ecd1be238dc04e843500ee0f7c95086271dd53b366f78ecd1dd610e43134ecda06240a404e8e9b892a47fa6f7ced908664cb48d44d918b0a205a662c95d1db1188e21c915e881b188c2064c8387764b2231dc4f708ee448a04ec09d198a3b340268c830c7600cc8d4853b081e104427b8477240610bc8918ee499073314766809d0c7600cc3188c82998b4db4773809d0c7600cc77093311dad330e038823b0b0a224481288169907414c7724c0982723fca4c3c071069502764c38def013e02747728d910c7600cc6628cc3181210042018ed71d9a0f0c217920b207e10a423b84d526ca13da604c63b006630249978ed6981318ec01989871bde456c4b08ee68c4f189c10249878146261c31d80c4946b08ac897409d8c7600cc939809c8c171754483409d930e18ec0628d910066027476b807710ae2d1c773858f086e16ec89091690c161c4c10249879b2218ec01989871d9a28d40068cab1bdd28d66c88a351dae18ec019932d013928d66c889871d9a18ec019932d0c7600cc2018a35181237ba51ad0f904aa175c31d8033080644dc2278281079e19cc21b822b044e4a44773859b1469261e6c889870c7600cc04e8ed71d363b946418ee710ae258402b91ab1bdd320e31d8033013a3b5c7fd8def00ee43e464183f69d374b6c2c48ee71d363fec1158281249e37ba4c3c63b006618ac3188ee71dca15f496d8ed700be10044c38fe911394b6e42b90878026483a809c82b04d938e630b882b1f8d0f361dd803b07fe0f343d58f69210e11e423f92db082918ee31d8ed726de364410283b1037a0ea47728775027204fc71c8f4d26920304766809f07fe3da489b80ed079e2af45d289111d3611dc110855902ee09e4027915901b62d345bb81e5202518ee9b78d910c7608841158e9b26d24d9c7728f4d0afe16dc06084bb22c54da69b484568c77081431d81bd1dc918ee102936f1e9a43b429580c1075225840dd8ee702fa18a431d5371875208129b7d3671dca4db47738f4d1dc202fc76b88331bdd4db610293438c524d0a890c5bb22414dae1ff907aa6d310b47729367837a08129a4c051269142562229094a6cb14e4102536387fa44da9b0c6d90dbe08129afc62f1ca140b600b902ca5174a2c0fc535d8d023ef42c6535b802e007c04b53598042006404b53578db2244a9aad3511f122fce9a88bf2a6a74d547c4935126a54d5638b871f0e222f1a13ac39504e92fce3958bf2a6a31cc438d9350a6a71c5c3878bc2a6a31c9c5f8534f8e2e1c7c5a9534d96a22da438a8b6aa69701041e85349891e022a192c4eb0649) (q (ReplayFast.packedGroup 6 0x164a434c17f030613741d381b3236a13dc5fc875d0e7e19bc35887e70f86081c37085db0501219e433886d10d221ec23082ef0ce2478c35d80d522793e8e101841f005a4f9c1e0820307863be47d18e4b078a05f40cd81951e0e12cc21d884b06c214c425791fb037203bc1f188f0909721541f1884a9f47107c1e283c302e240148c88855032a0f8c259884a940b0f0c1e088331df1113e1e083c31df2113c4198e00889f3f1412683c11e160f0c77c8203140a3e8c6d185c51e0210cc318844e9f470f041e18ef9005e006c02f908f0656392c1108fa2940b17041e08a051e1a33ec1e18ef919ee080c210841f078e0f142ac85830bc2246c31886190c2e3c0412a8fa90dfe17148248f071b46001c283908f1cf24ab47254fc5878228147868cfb07863be467b82030842105c1e293cb04924eb475585f10e761bfc78388331c02419c6d184f1058e3c02502c3c104062814785824920aa3aaa502c3c1140a368c67d83c31df233dc00d86251f8a380489a88031e013f161e083c31df210f466a4a0587820f0c77c8203006a017c833908f010a3aac72581390c1a092473c8f0b09ba320a26fc73b0be1080e50283b122a2081420b83a10fd220fc10180bf09be221c049891108ae42f413f82551f8a08ec7e98de702f638649d884ae9f8b081420b84570a5625ec0be8421083e01948508f371fa6302c7e28f32a17b0f0470093e50a823c1a26fca05040a0e849fa8203876208141d0883f0fd2107c20b801b005a030448884570a56080c4bd81bf02fa02047e9817b181636ec18b84df2179080e1d0802304fe080c4bd5151a7da28141e1820507620e843f493f10182382c8a893f5882e006c011822108ae026429591a0a7e328141e1820507620e8441f87e9017e36b49fa93f927e2093a9fcc3c30742108401180bd0c32186c462817d1fe209e44bd81b7110e14ac09c85a909a14fd61e383c31e424fd446282790c06221c49293f78426168a9fac3c31e42189478f8421082e0f1c12a8f3b04fe249411586011d6a24d42bf839704e617c29f9c3c3082e36b47e992231e354fc6210841f082e02c4125857f27e12816502820507420ec406387e8940b2814102802307620e843f480c927e602f40be81b702723fcc12553f38046095413f8221215205ea9f8c5f120be302a502c205076228123e9c3090fa54fbe78f83ff1b7d0b0634582c0a113422448a48a391520ccc45153ed840a0ec41d08928a763006c016847707964ec291dc00d1c1648ec70e507b884241ea986c41708ad0576005800702b9161e21785868c7f0b5431f4abba61a0ccc19c8abaa7d700b49f3c169069e05ba9f2c43b00ca42720aec18102b92d8e9f293e716ca1c5c5b153e984b637fa9f3c71d0e5e2dba9f2cb6716d61c645b053e393de276c13c89e4a7c3078c21783d8a4e30c3c93853df8d7a0d7c46a53dd8712245a9edc6c30ddd4f5e46d872711ad4a16050806d250920de17f883727ad4cae273932aa7b30e2c1c480baa7af19a43524ad196ba471456853918cea466610591989e730a8c9c88f38a7ab0d8c8d553d3804a00540875001a00202f29e8c11d2309207e40f90fea79f185c10d861a97332e945eb833517314f3621783d6917b18c436c853911794f2e2e68616a57b134c26586a72579474678d86e91d0518de29e91d08adf05c473f456b8ad618dc2b753c9808e43429e3c2f320814ede026808a96db2db49db52d58d3a4b529e2c41908b149c61079270a55f070495748bd917a44929e1cbe117c61c9c5da4533886a14cc89253c18b7610540048f6ea77f096c14053bd8d3a1a6c1f953bb885a17d29dcc2d505a206aa5b6cb6d16aa1c3c5a94b6d8e361c545b653b796e22d5c3938b6ea50f4a1c08841e383c640929dac35d07614ece9d683b0a763045414c8002a75f092409546a385ea1a8a897c4930b0644ba9d6c6e30dca246a9d5c20b0c121eb29d4c38b03554e9e2738168a74b144c12a86f30c354e8e2009066a743138c214539f885a15ec9cc85f68a8f19b42a3539da35e069a9cdc42d1ee1168603d85a107ed48ee318923aa39707ac2d643dda39602da086c42f00a20f740868586a7331b8c33049b99372273413e89c086f70a241bd8f5727291ade39e86b70f4e170c37b5397871a3f1a94ec2b1009e4a72096c395025949c61ca9270a72b19c419c82a2a7271394290430786ca3eba09ac67f060d04be09a812ea7231e4c3b04f93823e118c077849f1f2605129c7c111022a0ac40bb538d87fe0fb29c5c4af1a0d45d6149829709ce45d29c4c4d70a5a13e247bc6d111ed4b162ac847725894d56663935517954e1e2778c82a70b06f46a65383849a27929c0c8331a154dfe1d18282a6fb00349888ce2941710fc66a4a0394060ccc505537b84b630e27f8c51f073204cc384865709651f3e42b80132052106c2ea83d707b211a47f845878b0e1f3a9bcc4e725594dde1e084170bee16329bac2e307654dce3888ae085fb0bf435246a18cd21a829b7c1bd1e0d2b4e5698ad509e62b6a9b6c6c71ee508c60258230a6d306f47315367801a031a07bc03d01ed3d062db8f410b5908c611892eaa6cb0e241d9535393360d2a421c725139d0f7621783dc908321044218030a6a34cbc22b43838e7a0e0a998c23b18594cbe20c852481f70e2c0d340e5860a) (ReplayFast.packedGroup 6 0x52610181490402113c20f802d02da0d441f080bf0fad0f861018149089611dc2fe859307c219b41fe84811cb919b61f0844f001a010421084170f5615642f845fd883e006c01692ad02e20d2408b444b8402080c22781490bfa164c1f0801b26c612bc7938d3d1a82200a100c2010406113c0a485fd1b7612bc101844f029217f41008dbb089605f41f0801b005a11dc24085311ada19b40dc42018406113c0a485fd0b260f84020801b005a0ffc73780ed22da44dc3d58221027211dc2ac92871cc610ec7f383ec8293164c22783e1003605243f982010fd644dc05f84770fda35f23f9c1490b260f8487d8e8a8fd705242c9844f07c2006c10087ea8fdb05242c983e10082080c00d802d1cde45b4714866d82724a1a100cc9319220ffc4018d7c8293052423b84dd09ee13ec29586d1261a0f849a58559089e108420b85f1001905262c9844f07c20524017801b004600b487d8175108e1f5c2408e5d017e35b41ff88408293164c22783e10082080c19883b7003600b40739287027245b4100934b108e0d9c1b0835b029e256c47389151842307c60d866d05de1ffc26e880f0292054444a81b30fe6118446480d304ad080600d802d04064a1c1f080410b2604e48b6844f08f211fc40784f3029e0f842278593008204e48b6880f0a56107c29887ed115a137481d80e704060cc41db8023183e30740a481510fe602f40be8acd202211840db8201074e002c069839f0e9222543ff831d0b92090c13b827b03ae3e3c6c582491b7d1fce60e87f2901f137409c841f076e008c0dc900d02fa02f43f688b9029e30740a481510fe732e48db8dc08fdb053c6dd459387c2080c20b801b005a0f0c2c987ed08ee0f2c2408e55250e04e40a78dad1fc63b9475a82490a2a0ac478f8e830b8217942798fd30e8a3c6a3f6c3c3089e080c20b84af1e3617f474184dd09ee14ec7e98f148c3f4b8c84f81b1223117f60cd844a8b270f0c2c98f1507c201043d58559226e11dc68b8d13089e080c017801b005a422c72a92870c8204e46d680010ab6088475a928b2539164e1f080410f56156422780a30842105c1e184470a76113420784f90da217c491d444f8786113c70585931e2a10e468b8d1307c2080c00d802323ea14ec2fe927f1fc63c6c741844b02fa065c0ce8fd70371164e1e1844f1c160f840208203003600b42c9913708ee422c72a92870272053c8488dac8bfb0f0c2278e0b07c2080c00d802d031a14c437484af192a06e474184771caa04e483445938786113c1f08e0b27e601f4223841708123f4c3bb8f1b1f1a4284221818d095e11e4030849f23f9113e1f08203089e164c84c84271e6e05f42258e971d160ff483d4593889e0f8487d8e12889f0f841018421082e008c4198c4b189e164c12493ad1bce3da46af85f10ab24f24110844f2152373a2c9c83307c20104101802f0036387412685930f5615643f589410182177c11d894706c607ea2c9c83307c2093401183ff1abe023c6e7844f882e3f4c64a8e188897107c9f543e187820f845028e0087c30f842278203005e006c011802d0fd621044a080b106b6231c13d891087c3113c20b83e1089602c422d444b878233dc00d8cfb07c2200c6d18203089e05f4016844b06c24c34295854103723c1c09c813f095e23cc725444b882e20d4225852b08ad112e0dd827b10b10f8622783c119f60f0c77c8cf700463c042008da30b263dfc1e183c11df23c04219844f07c2163c101844b24ce3c32225c3c11e020f0c77c84332352167421091950895164e00d802301620f72227c3e104060f0467d83c31df233dc210841f078e008c016844f06ce0d841ad834f02de281470080b7017a3cec10d861504d61b3c48d85931e02112c2198877267224a22c9c3c11cf2105c00d84570a561504783817509221d12227c3e104060f0420f83c7004600b41e187d702d220a473c818503023c1c70080bd1e76086c7668859082e3f4c225c3c119f633dc21084170036008c78080c90c623c2c9d685f10b4e47e21f0c3c107863be4011844f140a38047d18e7907c21f5c42a884b0b2602f441481851e0e112c78685fd10ca180442c45fd872e146442681b1036620247b1883e88970f043eb83c31df2212c2c98829030a3c1c20b85fd0a32213422b885908963c022fec4210c2d164e42a83c1078602c47f8883510ca187c3048f0c87c30f041018a051c02113c67d83c31df233dc198841700360f14011836706c20d3c1f0859307c617f43f980b107ba1fb46d18133080212cc83e8f008fe70f0467d8cf70842107c1e188c111963fc4367861f12363c34353905510de235a2fec3c10842095412e86191e19164e1f0820306b60f045028e010fe6249405888cf04f6262a1f0c203069e0d6c1b083670782113c5028e011f4639e467c8cf50662008c05e8255101e0f8449288f1120a2634439839f074e478c35a817f0eba1cfc3f387c3038a412489c43e18782113c1018a051c023e8c73c880f09ba008c05e825506c20f0c77c8cf919ea0cc41db83e107c617f420a88710b2623a2407c0e702e917f622783c307823be41f080230406281470080bd04aa0d3c1ad836106ce3e8c73c8cf919ea0cc41db84dd082a152c433859311c206bc0d9880f097a23aa2c9c17f0306152c434828304fe17f410382f12082)))) (q (q (ReplayFast.packedGroup 6 0x113c10488a887c300bc00d90368413092c10483e10842105c0f885f084130f8422781fd0bae03c41e383c30bda248449482790c5218cc10488c5039e15ac3c687950fba1dec3d789251e7a1f8c49a871d1222247420584c70102204a1f0c1fd04420f84125420981e20824336816c90534afc019480b926203c40b689290b4a1ca449287eb923a0f8c25d89188c0b09bc7dd444b8782112c9d68bff04563262227c3a901e1112e5fe822b192d0f86017801b0afe07ea0fec0f107820f8441481fd089e1a5c33c88350c0a130425b90ed208e4eb448d87eb0d7a112c9c9880b1096223a405c3c10b524f2c4058ed1013a18a437a899c8c0b20d434b88410c0a222c2d48957126e254c39a83e3129e12ec4a648358cf21a5c14893ad12361af441a889f0e3e224a41acd931069181634b88410d5a19e41e086050b5220d4433886912361af49e583a31da218a44ce894113161c841f189710976258a434c3a3196d219e10783c1275a092416c9047047e2156163826c90830f041e18cdd275a2102405c3310666210447f890507c6240a302c697003600b4441884b111e131c405811501de0e8c302484b8e6a224a302c3c11c66314c9d6444f87c20f1c1e1884b089e3cf42d6444f83fa181422780f08a8b199c2a291610acd212e0fe860501e2113c41483e107820f1434c83970d7a43bc425873a83fb18144548605110e03c41e083c3125221540fe89350b521c7448893cb124a247430084bb1dee0f8c48c48558c0a20a444393d511c217b4490867507c2175c1e383c107861a6479e83970d7a249487785450ace1e3c3da90ff125a19e448d884ba306411a414c60501e220a4425816c90830f041e183a31d9120a630280f1110e226c395889287c318141f0888710fe09ec44947eb8d86495a3f1c1fd12510f8630280f107c21f8c462882910961faa414c0f11052237434c8421275a0b6413988d30c321cc42d488d690531c7c46947e387c21814078842107821f8c41487d70d2e4eb430d825d19e520a61e080230d3220a49d680bd04b630c2414c42107821a6440793ad0c320b6c4209046901f0e6413947e38c0a03c41e080231052212c3f680bd0fc6203c4d087330e3625e48a589a8901f03c440787270e2a452c4d247e381e224c4496870f0e4a24d48a5891c87c3181407887e307c1212e21084170b5617c21f0c3c10046092c41a83e1115222dc6f887330e361cc445788bf1e8e3d2c45280bd11464efc6f447e38c0a03c4425823b0fc64894210857f082e17d48d58233039e175c01180bd10820ea449488e1118a24849c8892490830f1c1e185a321823d2c87647e38046210406287e90ff209ec3f1484b8afe108420b85f0908303247bf46058c0a0ec2414c421082e18642d385f08c0b2104302882907c20d141848421083e105c1e283b305b20e3436784de908318141849374905318141848829076520d621084170b5617d2414c2e305b24eca302c829113e20d41e0802311260ecc1c4838b218221fc05e860527d120a641a8829071a0eb41ae887c906b20a416b82cf276520a6078889b11261c8c38888970ede227a407c7270e5a25d2401c6990d7a246a3f9c2ef27291fb612e93e88fd74f5c46247d783fa26744ca871b125119b60788faf04121af40fe43b78842105c1e285f5076e1af439d43af8842107c1869039075d05b60b68999132a1c9c49445d98bb225d44bc872312e117f643088590e4621722ecc5d913321cbc4d045d98e521c944ca444f83fa267438d8994889723ac39088fa876f22fc4598717116d07f60fe871f0e622692101c2030e3e1cac4d44203933a1c544cc41fd926a1c5c496416d82da24c4391892c82db1cc439589a082931cc44ba40f1878203c40fe8f0b19f633dc0a4844e81e307f4078816d029200bc1e183b71b7e4fbc8698e6704063da41988ec50256451415885ab11c61a8c4a243b7808203c40b681490842105c1e383c5078617d42ac87ab07fe3f8c6108c1d273e080a0fec16d02921f8406481fd076e03c40a48417078222cc7e985d9242e3c1a1dbc3c101e2052420b84570a5615044598f070b16176c90b41fd82da05243f080c901e2105c0fe83ff08ae1504459924f1b7507f60a488aa81e30f0c1018d171a2605b40a48421078e0f143f080c901e23c7c9cf93ba81e30f0c0b68dad07823be41018041029200bc00d83b70ab2158c75a812b03fa395414c813f195a03c21dbc3c302da36b41e08ef902921f840648203003600b4657934b08ee4c3429585411e3612044188e5502e23a0c8068745121e0ac475a416d87820f0c0b68ef900820edc75a844b24be3c7a225c3c302da080c68b8d130292112a2c9c53b23450ede1e1816d07823be40a48203005e006c11d914503f239542ac900e82db080c0b6859310660b1c0a484171896313c33687ea82db164c00d85fd076e105c0b643b79416170420b83b71fa61f5c90a8e188fd7052470f827104ba22823ebc4171fa6135c70c45fd9a96351c40188331c39164e2c9820286370c6c80845938b260f042fe8cfb086605540a48417235218ac3188f0d1e1619b69d690f08bfb43ec2c9c14907823c043f093671a6634c4227c20308974eb41f0c421082e17da101c149040a0ec4990420186124d920a4c2030402113c20b814906ce0f840b6c0bf08b5) (ReplayFast.packedGroup 6 0x1ad41bb83208fd303c439891e912210d0e29587fd129605b42608343128e131c3f447fd8fc216a449f8693062225040b68947098e205407885ab09761c7c49e89391222047c100849b0766231c471837504164eac14493c68fc31f843fcc16d128d1f863f089451112250429584c701e213041a187e912961c7c488830d26ca09e446347e981e2205433c8941082e006c401829105b237d447190ef0c6603bc7e98c588fc31a7c2db894101e205b43988717128e24444a587d98d020e3440187d1859e0eca3d7c959128a0f2c4c142f181e21ebc3f082f10fd21fe440287311e961ff43ec84c7035e1f4241dc1eb26450ebe41d83ae900b03c43f087e90ff21c7c402487d85221a1433044cd8d2e133243bc6bd24ad21ce39a80f08f5f1ebc07847f186fa0ddc486414982922474496872f12511ebe43987f087c31ebc1f0891c90e71f843f487350ff121c608784928beb0b3c2fa48618d06200a42ec3ff1b5d1f8617893b50fc12156277841490970f1c1e28291260520e61e383c327ed20d619c91e287bb0f747bf4203840605b449842cd82da0b344d447af8a5620e233dc67b0f5d20c601d916c90430f149d042a585e60a92405c3bb236d19a634c936c824f1c7c5f940e5824e039217ec66905f9200613488ee82db1b440b642fb851e0bea3c8c3310f211bc605686f08f7743a4686478780ea25a2357c23b0d5d112e8748fd8876f00dc74f40e38846038a178c80102db03c40b682f107620edc225454d8c8e124a17bc123230a1eea178c787098205b416681fd10160bdc568886912be23ec2d585a50976131c44f899112d62094178854c90171dbc0b6478782da0c3416680f11f321e1a2cac84b129d05b60b6820303fa03c44948729123a130425d84c7122a246440989110796118c08f89210b5616944058887124a127c10387850f3618a42ca4787933a1ca44be441f8db63f32166c20301e20b3420f870f125a03c438783b10f0e0d6c42e478781e21c3c45b467f85be0b4c1d9441f9176080c4988387a38a2182166c6f301e20b341c384c1083e0bdc33f88f903fa12ec2638967128e20841e582f3130a16ac2d2889b0a9a263217bc4c105220bda33fc0f10e220e1c260841f03fa23d425d84c712c6250440d884105e616ac2d288931316153604083e31f25107e4ad871112ad0e1e1c387110e2625c21c3c9990e3a25e21a1c93b098224da17bc6970842107c00d802d098e19fc48d86cf070e0d0c2a6811102690b3610180f112621c4449442038736080c0b6c16d01e1080e1018831040626140fe82cd12f2251c1e584c112b50b36101898503fa251c1e5895b098a06d4410420381e220d442a84c1040603c439581fd10822502101c0f10e560f1c1e285ab0cf61694263820312ae224c40d898b09763ea417b8693040e258c4848463023e0a2c1bb82cd0f0e127c1f1894090d3252c4c483cb12bd219e1a78f4690ab03c41cd816c909b0e647a2484b879625b2420c9810796255a41cc3e1126a1c744944835906a266439a8978906b1cac39689708fd70ebc2494795856209321f0c3e10e6a1c7c4be41498f2a05244b847958e6a1ccc4ca43e1933a1c844b841fd8f2a113c1f087eb126207f4376836711511fae1e080f103fa212c420883915c60f8441a880912421fac44381d510991fae2d48929124a244439487ea909b22a41b088e0909703c436883e102da03c40fe883907822b8c36883e112521ca448e84bb1232212c1b088a890970f84488802f0036202c1f181fb0b522492420c6d91d4d20e61e083c30db23bd241ac0f10da20f840b64809878e0f0440448318b56226c13e8998901319ec2c647af878e0f042c685ab24811e561f081fd01e220fc3ca885d0f5e1cb4390886110ca1f8e33c8fa08f5f0f8441f80f10f5e1f8c43047af8f5e20e43ca885d109a131c016801b0982044409a836310611ebe426879510ba07f421084170782006c1e2802d05321ebc404810f106a2184376867909261b9c423892b01de2fe4710483587c220fc07887e38e5621623d7c795098e21723cac3e1107e03c439888588bfb0e248b843e181e20ec41f091c506ba1e541d9830d0bf91e5621083c100460e241c6838b0c3602f43f688d311ba1c4446d43e183fa03c421083c70782008c1e183e107660b7c1c4838d0716186c05e87ed0b46234c46e88cf0c0218bc78443e187620f84078830d089722ec45b872311650f861af8830875f006c016810f0986045a104c3891eaa4d920fec20907c20c342fa8421082e07f42f8857b07c2082418686970bee107c48d83af068a112a1f0c1fd07c117d616c83b288973e6436743e18842105c2fb820901e20ec41dbc35b0bf907f6078879507c207f416b82cf076d07f610481fd116609e49b288a087c3108420b87950bea07f411083e10412006c011830d0b4a22cc13c87af114220ac8418f630132112a3d7c209061a1a5c0fe80f1078209e431488a119e64eb48414795a76a082622781fd044203c41e082090cda1e543f18699125205b413c8629275a17b446292e919e51e5634b82090cda092422781fd078224a413c88c50f2a4eb422582d905b621548234795889e24a4104866d049207f411080f10842105c1e0801b00460f0c49885f10e52244448e880b098e3a8404c822b1b3119b622788a88413)) (q (ReplayFast.packedGroup 6 0x28ea41fc14f01b605c443c42b984a60ae2180c06b02aa111c273819b11be22e441f42b9879a05ec1d0829f15262a3c18082b8907f3b3413480dfa3f2363c74c84ab01be04da41dcea5001a378a1eec06b07b920e689988ac906b09748244825802e431a40dc6010fd5205639d904a9027165c2ab480987424dc2402c2791671200e31991a88ffb095493e47f9a24e00c23f8c1590b591fae8988f7306951fa63198e4a8fc318cc786451d80d642a43d8823502aa1d5428e47d98da203aa3ebc99b1bdd1f462e680dd2182186437f87030b2e1cec33086a702911efe02b87be8f6705f423047af864605ba3afc17d04aa4062352c60109d9147665c851c8d17186c058932e8aa301ac026809f206a053c24792fb0f6242a420d82350b4e16ac898882b099e0bac2a8812e8037006c942412d803604b210cc01b043104be00d812e8423006c10846878036451a33dc01b1ee919b600d90928cd7006c8704627803630ca309c01b0c2503f600d80fc8c0b006c43146018036441a2ecc01b138510a600d8f6c8697006c214410980363d0a018c01b006100be2c28ffd04760d2c9138973102e4d4c8ae841908360424017830506c63f9481e87010d9d165626285b28a3b05542238acd11bd14661248c688a1b08ec24d80c7233d12860108cc0893701ac047432d8d9a0cb2227d1df2795108634d8c9a87c32b34800428b89a60a2c26843c3818626ea1a1c5c704ba3fba146c28d051e004215fc68b06060afa178c2f115ce2bc413c8af685e30bc4572827b15d90bc613b827d15e50aee4ff81b3035e293a145c687134508761fa888d21ea4edc2d384b91995085e228840f09ed080e38a871b147907b618181ed057507f600d8217043a00c20efc01b1f8e189c384416d834e4002091c06f043d03c628e8fc6805f0d24084402d85de20d2011c0b1026d006e0fe8203005e048c00d917d03be126c33d802c803719e40918fa1089e048c210801b00460f0c07883e1098e130425d834305e216942d588090c2e02640e784a102da221c4098929123224940408601223505b6348871f0fe2242440d89631316224c145816c894324d4486896b104a227c4c887f105161a540b6c08105f2047c103875f0bf1048e017869702da4eb41d884a1005e05b433c8803098203c417885ab0bda22cc091889f0e3e221a0b6c16d094200bc26080f108420b3c16c82db23060ecc87782f10b5616942f686170c091286876816c889f0a4c36186970cf2246a20bc2d726e90ff619886ec878f19e437343c19ed230121d6c15519450b36371824a82db00bc0b682cd0fca0b341e3802f0cf2108420b83ad07821af44a143c1875a03c41e0802e875b0eb4017801b004616ac04c844e878f00bc1b383b107fa0f1c2f686ec87fb0d9c07884c111aa1af41f043c786ce0ec40788343075242221d6c0f1059a00bc1a184c5075a0f1c263816d0bda1f942ca90890e6a21021e3c66d075a0b3421084170fca17da1e2c3c507fa100c6d343c590ba3c3a166c2cd07590f061f084c105e100b60178679068600b43f442f186864224420871f10d10b3616680f10bea0ea441f42cd81e200bc101867910060b3442c883f0e3e2192166c697276500b61e0801b078a00b42628870840700bc0b6c2cd0ede080a091c27d115100be0b6812305e20f1c1e0802301e20b3434087d70bea00bc100830907660ec4171838b275a02f4060823b0b1900be09180f10fae17d40b680f10fae0b3487483b10d020f1c1e0802f00360d741ac93ad1f690eb69b382f082db0eb40b68123082e115c1e0801b078a00b407882cd0fae1a0c1d8849309860d7c28643ad875a113e06482f0875b008c227816d07821a0c1e284930f62048c21083ad0c364d943eb80f0889f048c16643ad8b6e20e42d6416d8f5e0d0c09188690fc22102091c16d0246080c1d68f98875f3ee464743ad84060c242db437786ee0ffc1fe8db086ef36a42018f1082933a642db412382da1a64210841707820f1435e844f0292048c341914d0dd60ebc249412381e2048c0b6834310821cc43d7414982460e6c0a480f082471a6435e844f02da0d0c1bb812311da23841e588e709420eb407844a18d061a6435e844f07820f149ef87ea889f0f1c1e2887c875b23d439788ea86ef05b43d7892d10c20e343e841238d7a05b41a1812310c22104844838d01e21cbc2ca910d1ec6133a091c2f50cd6193416c82cf068603c41d9812282db05b41bb82cf05b212842278929075a0d7c42c44a18bb2128439880f089431f641a185d902da0ddc34c86bd10961a04470866b05ea03c4091c2d90d7a0f041e281490e123d2c28c84ff10da246409186a50ec61ecc3dc89151f1a3eac250849309860ffc073814510251f663ec816c8bb305b41bb82d9059e26542ec83b31259176634083c7078209f444b883b116d05b63fc85d902da080a1c3c093234905b60b689a1076205b41c682990842105c19883870bee20147c3884d0ffa21ea402c3c10caa490411c83b28ffb0bd421083c709fe14644b3812310de1d8c0e7895b0d0e4dda1c3c16d070d17662ec80f08ff305b447c8203071a48aa3f4c847079621421bbc68110050d0e1bb8911068624ec439894086ef1fe41d8835d11550d0e4a08343128a0ddc4a587e18e2e03c21bbc9410fc20d0c3f489448643) (q (ReplayFast.packedGroup 6 0x8ec02582b321ba4b242d88033026a167485b81fb02720c4c015935901e605ec06785350c6e3a2a29ac0c70a6a22d41708d9702d109662e6802f18ba31646e3809f0ee6359412c8e43085e15f499a860107b222941ea425980be00bc62d8c570bae17ec1ff8f6901da44dc657822d044e11fc23c929110620fb41f7811f082210ec24e87850f121e4c3b6856904b215241214773805e17342eb90531c86233c71587731c46397403e8c5b18ae0ea429e81bb17f2437c0be86d70db61b4c23c88df04aa40ac13f85c904521d4a3b9c02f18ba316462d8c570bf6055c46d8e570876135c25780eb0a62485c23b847f08f21ac444d86f30386172430d87a90c8609543e4877304821bdc87e8381024243da46dcc5d18b2235e03584e70336237c76681c304aa09a412080df11a70c5c98348cf805e01ac7f98e5d0fd704e43ba45d58baa1faa465c3a90a7a06ea464c419265e248c29191ef0dfe128c74c873b0b6216dc2ce92dc918f13a4275873a8def42ec28981bb073e1bda462c17d0162100428948c1808244dc96283ce90ab0ea429e8bb490933af4423c53d09ed153632b854c8feb48b478047e9879e3c0429e91128fb7036c0b881168faf19ac0ef475f8fb63ecc3fa46f18142036c0184577a0261862219c0a10aee0d2a1c1c6010dd5078e30f8dd2805f436c1dd8433005e18c442a9124805f00bc0f186f10b121d7c1c18dbc8ebf00bc0f186f10b12161485f8477135a36dc02983d90836106460b815508663ff481e86ff0fae356c03280a70ebe05f497a47d78dfe11dc29d90df25f235e23c1c2491ee11d5e10c90008de343ec017843321b61e0a307c6a70b6d142628485f983fa168a29accb90de2237a017cc01005d14062c287d68707073c21983bb0c56171c12e84150502470c1418c770c1e44048d185f90e4214041c18756805f14d40178847118210cc3f4402f908e078c11d858521ba05540258447005e031c400806b23f2212444848c18b12078a423c1e321f6211c78488c119e208ec0aa804b100201ac8fc8099109314ec7668139109123064198dfc908f43ec0aa883303c610cc42382b304764b2429d844710120ec446080c71c0218cc50848c18476012c0358099098e2b0424d817a856708ec9648ffd0afe437402582491faa14644cd8c2d21c60acc37180990cc212fc262847490c325ec1d0817d10c209fa3a9c6430f4e1d4c3de88c10dc105160dd8145037d23061d487750376051608e8144917f120c23d818f1eb922ee00b9156916f10bc4b948b387323b3240dc57d085e0f6400c8015241612342e6881310364cd227ac52d09ae13d244bceed0c31056e02f83ed113a163c0ad48898a5a3c12441d30b1e0d1cde1e7855901da4b9c1f646bba6fe095439b84018de643020f1d0fb080241540f186bb0866211e4018f0c8d77100482a840103c610cc35d905318021fa64018f348d774e8c21988031b8110060f184010a6b18ac95144018866300476188470802113429c8ec68a3b09541f3c1c3007e090481586bb0826172427c84f70e561b5c23d81bf0ece03bc3c9856703b9078e41981e307ce10cc4418535088e14ec90288890b9a44c444b880308a23c1c67a8cf90a3a1fa43e0825504f6426a3e0c1c30f81225e44b8eaa8f83090481586bb0826172427c84f70cde11ec3b487670f821e4c3708567218922269028888915302c40ca8a08913f104c0be8861205514d6219853502aa13fc22384d7240a150c44485cd2262227c40184f909ee1b4423b81c311361bcc9e793cb0c36095413582411b1e0c5c26993130d5a16942d4849506e617c441284e1083205bc73c489b89fe01ac289850f02fa125446f8ecd223a4c4a444c8031e15220e4018e0087cf10cc1f393a30f07200c6d14551997240021f3c4331afe100422685391d550c06110827d2342026215cc72b037d078e41981e308663004441803f009a414c0aa83bb0a7646a486a86330f063cc470e83010aa23a540ba8e67049a4464067899717f20ae40e1817d00220c5c368931b07ce0dbc1b88a9d0c7e40ca3c1c4331802220c8d4863320a6055425780eb242e11dc33786b1102e156482c8d491c3a15447338cc50b9243143c14883a0a614ec44d41e39066300421988a903c64e8c0aa88890a7236fc217857d110600541ec488988a218cc4448dbe83c7055445985391bce3b047628cb5013e40940f193e10b9a482c21784e50032123440987ea916710cc44b84331b16100422648a9980222a2457c241037e4f440dd48ad8dc23fa43e048a98a5a135c45493a3242e16e48c6863309ea36fa454c8a9115718cc8c648a98866362c200920090ab170442a8f8e914b40f400c8812914727341ad8a1091430c5c0658d2e913f200c755489b9d8a225e3198450912718cc29c9332911f3a64412488b9f0600c23afc06501521d7c21348898b9a10bc2be933507aa1b44443c47709f913d6217857d266a13d41ea48838b9a10bc2be933507aa0f6434180191026206c548487fa07a482a43ec7030c3521ee4bf834a90e7060418d487189aa0d2a436c5d50dd521a61d8880914191f8631587e090cb09248e948639012283a430c25511bd21767f291f88bab13942ea834a90b307249344851862e2a6a426c24d16c1212e1d4927d04aa25bc98d48479d52414c6c448418e2a) (ReplayFast.packedGroup 6 0x19c2fd811f11be3dfc30c90c10732007c009805700e6165c175815103a20c740d383ff01da32bc49382210ab205c49f187870495047e06480670bae17ec12a81c7063a017c41883ff01da32bc89b822708fe11e494883ed07de104421d811f093a102c121431d80d2175c0178c071b0636bc2bf921701d612bc2e485cb0da211fc23c87a70a324a9c3ce80331466048431a41c784d6095406480b90b9a44c4033802f0eaa0bac17686ad055e360c652883107fe03b409e91370e6e089c23f84790822090c12281c7062e0c749618e6a855f1ab40a8857f03fe0ab4432915480cf019c37e802f055e0f064198df8855f00bc7b480d79066355a033c02f0dfa035c03341d180ea004c00f80dd0e061bfc1f0866109220abc08a40d78782338a033c0c90dfa00bc24d805700ce366c11581d902720084009801f0b9a44c401f86fd038643440eb85590532204c08a84770922122c25786611df6139437f861b01664bda033c057005e3da4603803f07760a3407385fb03a2019c6d7843b09ae14c490b84af0b92172c23f84790ed61da43e586f7030a035a033c02f1ed2175c2fd806704aa237c0be83fa80cf070c0178f69180e039c0338241259635d224dc03f0bae17ec01780b71efe05f412a849b1b36232c0e1902b0456172486881d7050219d431a85670f161e8224dc17d005e3da41fdc8cb1b69034e1fd80d3019e126c0108833029e00bc6f0857f04764ebc85b8e1300660a641d186db0681126e06783fb01a600bc04788331bc10fee06780d3005e20cc0a78c3d1872070c01f80490b9a031c04d8095205a333c1fd8221047a08d403690d103ae3f942ac82991026045423b84910ee617543e88703083206a497b43e58092027c03586050b9a44c40a790a90a921ec411a83e50c32430405e85a907320dcc233c54309a10f9603587b1251a012404f86050b9a44c40588cb90ad6051c0e0812e81a7033c829802f01a60f9424d8ea287cb033c03480d300d61734898807d01ce175c017928d011e42a42a48ca504423adc21d84d701d614c490b84af118a21842e485cb08fe11e405e875304aa152a069c1c30ad5019e81585cb0b92104c0e18241007e00bc4ea87850aca019c0eb827f05020bbc1d491ed0c6a1e8c3b04067838600fc1dd82230452019c00880d501a60c72033c00500ce0c7423c846707ca44da3c2c03f26963dac0ee847f08f208a489e91b48ad700fc0e78049013e01ac2e69131251a42a43d882211ed6075c2ac82990ad6186486080bd02b20e64445456b80d61ec4024809f0c0a02c465c80d9028e463c01884b70fe11526024809f00d6181491e85488a970e9c13f454980d642a43aa8e988817152494b417380d648f42e68619218202f42ce851b159a147c6c7817284b301ac11d804b100247e20f1c26b04d2363c454876c82773a648fc40cf9066033a06fc4e7274e037c0b740cf84b2173401780cf0276078c2058df91ba64cd426e851d8da21472205c09f007a173401780c902ea102c2a5802f0f09102e4e6809f0b9a175c2fd840b139615ac3c7879f0c6a1e4c99a90750da213547cd4793a376366a0f1c13b019e09642e6802f03c637e421793350cda1b4470684d70a39056e017840b0f263a8c6c18eb70876056a3c9c5cd005e16244008d9b1df6017c043843b04420fb42c793cb105616bc41187091f8e1ab4777881c83c7028401e85cd005e078c2a587859b36017c4bb454ba66a41d436884d50a3b483427d41e38192028401e802f03c6102c28e8d9b19ca338477d805f027e03ac2989217198a06fc041854704fa28ca28ec5cd266a41d436884d50b124c1427c440b8afe15f475141e38b9a44c405091750cda066c16190731f922fec21788df003e004c010817b069e3a8c13591ad043104ee0678259007a00bc845848107fe355c09d861f1ae904ee807855921160ffc01780c9192a36bc092cfc90586037e0bd834f25ad033e12c85d7005e414c0678df919c6339467080df1ce6265c88c817d11be20a412a8f010fea0acc29e83e71d45037e01780df20a63384672807d02761564092840b0ef2078c77d84af01d6485c66284830d621d9c2a583be83c7037c8298ce119ca338c67385d70cda066c46488df1e0214ac12a83e7245904ee8298ce319ce17342b4825504d609a46c781c31152090418b876d0832139c2f887d91df5049601780df20a63384672803d02763bec0759217024a1ac486885c9044608a42578531117d04ee06f905300d633846728ce319ce175c336819b0fd2232446f8f010a56147206fd05319c6339c2e68ea30afe08ec025880100d649bc2b440cf84b200f4017900f0ab2033c06f813b007a00bc3c2848103c51e160178141890200f430f8e8b075214f427b889f037504ee017813b187245d464a8d1a8277403c2af85650ab21204034802f027605043b9c4af1c1905060e185cd22620504368856904aa09ac13482411b1e0c5c454876d083217c23b6ceef111e05ba2b4d13111be18640ca81990b3a4b740a4414189f613f426b9300827700bc2b48c3b1c2614f43ba84f7028204ec20984d909b64adc81545698b9a44c4336819b11be232412a852b2056104c27b40df890200f46f083ad194e01ac64a861f1d6e39ac273819b11be3b34424825504d2037c209853591a60912067c48118c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf923c5ca11108228e23c3caa515421c6454c45498a921e1c398871f147d1e1e51b871b14751e1651c8a370e4e284219aca07141e0cd4517432780b61b2419393cf10391dce3978735178d1dc65ed872f17ad1dae3b58ac5150e09dc554476b8ed609ec13c8a848ed72a0c13e8aa68ed33d1c8eb83b48ec34f0c3a98be70e622ee23a9c72b0e521c8c5db474f8e6a1c745e5474d8e221ca45dd473795762abc55a83351561080e91982032632284a35dc39903bd18d624881128b0f066476645698d3a1d322a5c543019227b22a4ca1114261c5c50b44f595360c9c02d43e5a79e0e76136861a866f0cdc5018335067227f21cac399072a186a179c6831f8105a6162816885432fa47c58be10e362ed2093ccc726aa3414093872317910a6e5e88723179d04c6366898e824b17342cd8e3880b73d1c8eb898e808f04c402d80471b06019c75681251bc241b412a90311805095e1cc90ee824b04c402d8067259d016e098804700ce0f946d2805b1c0601760e1825b1e91016e098804707ca017404f80671b4a08ac2e6880d0ab2016c778907509aa0e7202dc0671b4a08ac4068cfd1a020cc402d83cb0ab2019c06484af1e1e095c73d91910249095e92690de80b708ac406855f0072070c0eb867520ca156c89b805b054a0bcc23c875d112a1e9c12b85cb205501761f2813100ce00cc0238da50456175c2fd824b101a2d2c2ac8ef11ee217cc87186d100ba0f2c27d921109fa1374787852b1cf6066c2a5405d807208ac0e181d7053e3934406855f05360a846808cfd20ca44dc002847902c2017473d879d01b6435c0e8863487cf156440643e592c241421d2c72d16390e7621785f111ee0f520e8c6db188e0e940be92df067905ce0c681d08263011c098817300ce36044b0839d1aa105ce09880670b9a05cc1f38ddf07ca3abc20584f51d41102e21c840324010f961f2840b1d410f9e0b9813100ce173404f85491d4215a4757852d07cd15a60b9813100ce15241f28ea08a93019c205ceb5080648220b9c13102e6258483692db04aa34446ee41738262100c27889612062491c6f14131881605cc09880470a920e7621c906d04aa0e7405445498b364f2c37990312052356424a84350ee1102e098840b0a5a135c2cd93cb0de6147621a82af2051102e0b9813120da4b6c12a840b1a221472205c403081514768188dfa881741941cec05710ad0c6689e91ec855f1254287417392c204c629d813080bb01743d3839d06320cf2098c047055e102c0b9840304562274226800700ae1044064813082e70abc04f815500ce173428e85490a723be483a84d5103605ca2a4c0470816027c03385cd04560f9c77c863318a1147603385cd086a13d437b440b80ce49440338dad0c661aec6c680c90752228c4f743e7a0ea4cd426a9316855f011c03383e7055e100c51a92091c150abe033804707ce05542e6840b055e37dc40d8e04855f055421c88931ffe247c0be825508423be42e693351036482c36882af1cfa11dc93a440b881613d46fb440b886a1f1a1f3cd55112636b21f2c155103505ce779851d2669050602c909c808f3b8402380671d5a0f9c0b990531de20f940a08e4c82e7019c6818cff02e6235c787417380ce340c67f85cd0a62135c257847702e63bc476e83e51c9905ce217843322a5011e7708067008e05541f38c9f081605cc3fe8eb48817011c0338eaf086a102a0f1c587116d011e7708046828b4e7405b404783c6019c1f38145008e01ac2e6853b2262090474192e30a923952120c53b0c66444a023c3e703c60514033853b00d201f41f280471c9e4b8c73e41e387ce019c829853b10963be20a2c3e7028a066c46f81550336139c45c81c303c5051677083e7028a09020f1c2552506078a0a2c06900ce055403e85cd0a760f940238e4f201e3b742ac841323ce15a2023c53b008e0ee421a84d7192a13c48c684af2712105462a847f08f20f2c35885c903861ea40ed874f045209f40a2424187ce019c39b819b11be09547ad85cd085210bc2eb8cdf19b614ec0e1927d0f8209049658e408e6f3b8403390531de610d437bc8031df10f9e77083e68da701c48e446c380921bc22a5c4e7265e3d1c88543e787ce019c7018f15018e096c1d4854b0ee915ae0c684431fed0c06180827e8acf45fc89d454b84fe04e494a43e780ce0f9c6ef88931d690f9e03383e7018e382c1d48633142227bc8e289cc87cf031c03384390bae414c1f387bf23910f9e21c91a90a76096c449884507ce39542098edc87cf337c66d8ef907ce390224ec03f2696077423b8f908937092c2f9440b90063ad21fdc435087238121e0c249247d0ebe38d8adc863b3fcc8548f9c855f15f4217920b07b2005c00c88130d0640f43618a9a83a314dc61b415b8d4e133a08fc72f158d034e9cb861a80cf034c03340d78a7a1b4c27c40cf8ab2412a033c0cf005e1bf4033811f02b6035c1ff802f0bae17ec41983cf01da44dc6f085590ce608841138865252200cc1f68fad1c25056e01783c0823f033c03386fd005e032405c811f19c63a8c0ad81c704d6068446f415b805e3a8c6cd80351df614c407586d10a3200cc1d088611c5e25ec0df8e7302fa02040ad41c78b9a44c43aa82af05d5047e033802f07be047c14883ad180a0ebc02f88c0823f032405c85cd2262) (ReplayFast.packedGroup 6 0x122409784668f07428461c469d809a0254036801d199e0f5c989841b092a1a74097865f1d9e20ac8ff8e108d9f013430f806b01321b3c2d587698f7e205c26b90068d9f0134035809908ce08d4035809f009a1b3c3fc475f8e3238423a7c44319a91ade35b85850476205c2db874f018e1314913474f8b0a205c11d85b7009a01ac26280988e9b450415f80988e3709345b347198882492235bc61f0a621ada367c02b08e11ade2a1884c8d230954801461f9e4e3cc4318861f264e386230fcf27005e3c6c798863100ee215c98a8f32896311dc85f44a784424a2a1d7c5cf0ba221fa1a2c61f17d62ee2033c3450046019c9a18f2480cf150c0118345075e470429f8f050c6612c42288ad502e2019a1d7c023068a47042a1853f1e0a18cc42a90fb094e18fc78c807701f6082405e434591560d140908032868b22ac2a180230d220d1437a85370d6e0ea41d746b78a8618a41a2c5370046135c27c8edd0da2396c44c88cb0eea3a240be813902e2036c80282bb02ce0d1455c46918a6e3bfc31483a90dea0eba2a5d1730e0a13c6363834a893f3d7c24f44b1876220245da44a7818e28aa1e0c07725650d0e3148342876b09c44fd43af97ca4b1c5da43378db613e219aca6501022c8a150cb1d1a462cca0e3cb6703271c6c5a8413797d20a8409b87330e422fba09bc2a117d22f1438c8bc0826315a425640df974a2f5438d8bd880cf103c76e819280b72b641d78ac4808f2f545ec870f17ad00a609883b501420d2a011c0471026019c424802900b620241d885cd00460384898880104b2071c064817b1381016e2e68029004603844098067109244c402388011ffa15fc12487e901be016a070c26b10f9037e0cf807309622fec07081370296032202dc57f05d607fc1e0402380460ec4023857f004617342fe86b68047008c014881300ce21242e69131008e016c42590c104d6096202dc0230052011c40980670b120cdc06f805b066a212c0648548866f008c01480471026019c04f85890cf2037c43b86eb00b6180419a85ef16b62d7438f8b4c81bf011c12487bf0a95008e0238029004617344098067109244c406f806b1166096206fc0470a32032406f43359e2a13c478d40df8f7e150c431405b8e9a037c19a888b0065008e02380290b9a204c033884922621624860826b0046049c78a8ef91e3610d4296844d04b23f8a011c029218209ac2e680470afe17c420c85191026019c42491310b120964135913110023ff435686a705d601cc348865701c2129c02d84750916131401183368d2344c417580730cc21b3c34888b5136d1d367f18ef881bf3b2436d80de805300a402383b10b9a17f42bf86b78f960eca348d2bb0ed1035e26d80d681a7108c0694471802e11c233bc7290e9d187e395874c85e71a6417945af8afe1e0a280c23b0a010a9633b82a4899b133495e440b8ae24e7a022c0450c3d0fee027938e81d3010c07443e58cea3ce21e2c6910d6d0dee177837a864f1a7c996431d85ce0f12014c0290b12011a159c3fb1e1e110c70140df9de24e247794029808e019c409884900520acc11d80c70a1a05ec4dc40278476012c00e8027063a07ea014c0df064e019c4098047018a0f942d7875f0dfe102c3c288d510921734898870303fe1e3c2f7802909561f5c264478f93d227bc39889f08ebf4f2c2d485488b5f3c547058ef9248e36b21f2c32701be011c062857f07ca16dc205c6ff0b9a44c40238ffd00ce204c42488771e8e0cdc3539186866f04d419b80331d923634201884287cb011c2bf85b7064e43042e693cf01be011c062857f07ca06a420585f10cf21d7c436440b88324cbc25d87d0878b0b8c1368420864f0f14033881301be16bc19380c50816152441186bd1f5e28043e485430ff90f160338813064e03143c2840a864f019c40980df064e031443b840b0a861efc3ce433582420f12193c6ad00ce204c06280df0b9a0c9c2d785430f7e0cd22d7c033103637aa193c78f0ed20b8419340df808e09247fe857f00ce204c42487e90b9a44c487180c5111e128c06e87d1112616bc0ff80e1253e065c06f45af8b9a15fc12490e309461f442d7859d04da4f8a449c5cd008e224c119889b8b5215da449c5cd008e15fc12490e31ffa019c40988490fd2223c25187d1018a0f942d8861527c5223e0338813018a223c20585430f7e1ff2205cf151c163be46d6840b1e35223e0238519089e16a4447444f8b9a113a447c0470afe092428c81f706ca150c3df89c891170f147f1840302423632430c48b20d5212e8778399072e237a424c15519fd1e963d293d10f11210e764908b1c69210634c86c70cc211bc23584ce88e311c4097481d88de04ba40dc09d1d92102c6c6412f825e12ca409c5cd008e15fc2cd89610aee08cc846468d8dca1a323feca0f145a1cc451547bf8a7a1efa3fac7f51bf6060473a47f5831a06146e847f180e215a42d091f88fd3173489885f30dca4e623e8c3950e0614a23c2c7850fa21cac3988a3c8fa3284c3918a148f970c241e047c98e6a1cbc50947738e521dca3e0d3bd09591efe29d92fe8f4727444e4872d1381047e3d1811f15b21ccc562411f8e6a047a3d1cad715aa1cc456047a1908627423cfcbe517c61c545da479d941e28ac38f8a30895b429425682ea8f274524019478f9e8e)) (q (ReplayFast.packedGroup 6 0x3332166c02f117a3be2128d18d1bf505569938dfe81d3258478285331e19006600c815501d2227a0aac403005e00640748ef504a2014c2c98f1d1a1e05547fe8585217e0f642478419207a39442588f170dfe21640be92f684a303a4201802f00323ac411585931e3a3bd4223824d101a01742ac884d25f63944064813f0172276c8d289ae81d303a400c8593005e482c23b825104c714ec10b4251888e008c45f40e98032100c017844700463bdc21b86f6818b139c1a5401981d200640628dbd01d200648188db710fe4632062c0e90032031443b40e98032111c062802301d209443af8a9108a1094622380230c6618ac6e040e9888e008c7c484031aa636843158263266614b41288d9c818b01dc00c88b70782215c6de4019888e100c43e80c500320ed407482ff088e42fc2c28545205240c42cd84b7097212d43df82cd1459151613892b104b627ea17fd0bf08ee26b470a9023206220b42c7843724cd03a600c844710fa03141da824d0fbe32ac6f2822b101a156497d90551b96386c42b805701d100661da815500310b3651389b314520bfc2a24019a41612342be920f00323bac0098569091219842c4842f11260b3483f487d80ee111c064885718f11f865ad808114b50af612482bc876b100c3f083b5195637f21dac4030fc2111c011887d018a18ac1da487d8fda34446ff47e188061f848d983c1886e18ac1e047e18fc2111c0118403111222ac8c4887c9157111c01180a30806114a444c7e1086e0f023f0c4470046100c3f0484f8a5a213a43ec88908a120b671b8e1a88a738dc6ff440388064ca422945399dbe3702201c82d0a7221fc2018d088a73100c416802f1b5221f48188dbc88a720b4223800d0806114c6ac88a91ab60ee426b880688a720b42018447001a00bc6aa887d20623572201d247118220b443e845310fe100a229c447001a22aa201c447001a100c229852d0a723862460c63108062d22455c02f2496213243ec82d088e003431588ab086e21f489288c104c642540d98282918314fc6af487d905a111c00688ab10ef2d0c6ad482d888e008c41688c110fa2304017882d10ed23062238023105a230446288cb1b8123162238023105a2304064817d12ba357421c927f031a35ec4248db8918320b44608a9123452306315843724f6408a08cc22b20ca046400048bf8c663c82416c82d115600bc2238023080614ec8b38f20905b22dc455840300763fb42238023105a18cc70f48b7888e0324223802318f122ae201915a895b37b403d8013003e4ef49bc81710646445425648a9887210d46ac409189ae0244822425184a2450a452c17d10a5228e0178d98913f00bc6d446b7886e3d3a206c6b70819224e99a93bd075d15e6029857907b1223e0408b28911719247de487f888e18cc00e487d805e36aa43bd1c11b5921b62e38afc8d9b060488c46cb8d961b32431d1490bd61cda42cc53b1ea500a64c786cb0051213670480231c0d212e8188ef4909337b425484e7003e14a4422c39302dd1b36366834a9087254407a461f8c3e401240dc06b03364b0c36188592635204e273910a8b97172c95b47fd8ffa37da3afc4350ebd039607288ba8ffb2d0c77b47f984b61fde207841310891fa62ac85e6876b1fb41da47d78db24c7c1bf47d18dda0c94373419383262daa3e4c23b216d18d615a86348f3b137426b8e7c8ebf10e492a46238c56188a35bc58f168d119e02584668c3f32fc917860c88cf08ec664401d803a119c30f8f0a8c473b84784461f801a119c30f86b7086a1d7c3118d5b08064352311c02f0a5a188c6d48e9b234636f23afc00d08ce387430f86b708ce14b426b93670ebe1b4c77091a31dba39923afc02f0a5a10d426b909d1dba015c8e48e508d6f119c795446989a61344234812e88cf119c3ce861e8a3b11dc94344678d6e00341dc84670a3a187a35bc467003a187c92d8ef08a3b170426b921705661052233c61f0f3a1adc038801d0c3e119c770800d0772135c3af936708864f0469087c92392396a233c51d09ae3b841fa8b471dfe12542c7853108cd1f268078481205d1ade00e861f1e0200349a38f011b6a135c35b83b91c26110c48f8d2104aa16e48018f2c8a3b1d3c6fc401d8a3a1f2400e802f1e3d12c625889ac8f9f4bec3e5d14f0b4e223228ec7d10f9600743e489c50c3e135c3158d4b1e6a166c3e78cd90a391f4600e861f23161f2e00e852d0c3d1f2630f801d0f3b10d43c9c52d22491e3e8b192e51ff1007600e8f2a8f074bb412246cf86d21e4a288c211047d119e220851124ca31fa00ec467003a187c6da86cf1e5a16ec3b4d34520891b3e6998d3112c2166c3e78a1d1c251ade31285bb0fee411208cc1390231119e233861e8d3b16b49fb85b68c1708ac4064467a4b63c52074c0e903b1024e09f8ee4803b007430f85850ed1007635b862524c61adc312804d0c3e00740a98093018e119c30590e9012e015c3c18fe5049a276c9f1827d071227a2305c235264a013440b83d70b4e13c620d85768127052c0a98625009a027c9be806b012643a42338cb911be1a74305861b09e2241a34ec41b0c320e542ce813a88cf493c7894093809a024c233932507ad119e20d83dd226234b200ec61f003a4c9440b401d809a1b3c0638095003a333c04d86b70c4a187c2d585a70d3a) (q (ReplayFast.packedGroup 6 0x135c76e852f1b7d256681889590e9e359a4acc0a319aa103c76e852b128d255e77088a319aa110c8188876865b4aec196834a92a718bc00e49518856115a4a7c64b1975239e21584570b36239a354cffd0d5125365058d9892971d3c6ce45a18b42166c8468f650b59251e22b841b209d251677084f18182166c42b845b00f613c24a1cb4d16b609ec59d49418302232a49fc93702ed24f61248c22926f008c21685cd11f60d9c2f842bb8576290c49b8a7c8d4b1a941a54141888605046d54401895e3c62055c4430156144c12a8400927711dc9db427584ea292a49ccb1516f209e45d6427594a224e413e8275148924e6524827b14a124de0da8a7e926b06040c68e8e92631c0c20d8455072a4cba496c8331e2d24ae12789e89253159c84c8450924b20cc4494921837a39520d4c1a923ca05ba48ec4270a7d246e11d90ed08ce131c96449199066213a48ac7751b7d0c061d08301050523a60c088e8922309c49c1490f91264264315490d89ce3df46454909a0aa111a483c881003904662dd9228812314c40484039807204622e5c5c90b95187e0b8861e909340c44244905884638e2238c02508e116be47685ae920723b487848ff89d2460247dd39b004519ee476867a91f343b4011466d91da19b247bcee7004523d67a6802285174b5414548f38b824a9a205c40b277510ce217843284b3189c12c48f189020112477c6010dcd23b6216802291d70e8413f48e9831a15e2473c3f72432004c04548e3824e2d1410248e1970a2c3c13e8b76903315f463746cf9032152c53b402f805e148a00cc0190d9d0b2600c82c89053006441448dd80324df246dc01926f51abe00c86ae91af006469548d580323ca2469c0191a4d00ce00c803291a3006468d48cf80323472464c0191a31231600c8d009183006469848bf803234a245ec01919f922de00c8d329157006469648a98032347a451c0191b61227e00c8eb891270064788488980323c8a441c0191e5521fe00c8e588813006420444058032101243ec0191e4d21de00c8dae90db00646cd485980323bf2427c0191de1213600c8efa90770064780482d803237e2407c0191c85200e00c8ce68fbf006472b47b78032396a3c9c0191cb91d7e00c8efe8def006479246b7803236ca31dc0191e5918ce00c8e728c630064711462d8032374a315c0191d0d188e00c8e888b270064735457980323a122b3c0191d15151600c8d748a7f006473d453b80323c4a299c0191e1d14b600c8e4c8a4300646d244b180323ab2229c0191a05114600c8f14889b00646da444980323a8a223c0191d6d10e600c8ebc886f00646c1443580323aea206c019194d101e00c8dc68783006470843b580323832120c0191bc1085e00c8e02831f00646ab41558032383a074c0191c2500be40785208033111c00c80e902aa008c2c9840d00d6063c0a790a9005e2d1c7ad85a900ce150c799932509a500be22381550046103400c802f0b2601ac1208f20831f063c0aa8593088e008c10b8435192a200c7344217876a00642c9844702aa008c7ad818f0a76398424082170c663cca1dac18f0a76164c2238155004600bc7298481117e085a0c7c59301d2111c0aa8023076a00bc77b84531e0a135c206801922c612548c4884f00fa11341e09389080e18cc3bb850f031e4772206c593076a111c0aa80230bae03a400c8dff21f621347ad8e17192a3734201c0c70da502461dc8090878303a44278450876b111c0aa802300324c9c1da8633080606342248633005e111c1e08154880714ec2b393268783008c79041478956065c0a343b5887221b2166c14d24e505561da8019088e0b340068155005e381c7ad887f231a38521dac3c1087200647ad83b4878310e40aa802f10063c7a166c0e902aa00640178ef50c4646348cd415581d20064223932902aa0034017863126ce463416689871eb620ec5fa9108859b05542239367005e00640069329059a377c91381391c160ea429f81be859b00bc2b18e0b0c5a1edc985415580324ca40aa806b0c6203a41668f5b10ae46248c68882859b03a41664155805e00640748df71eb637ec3c980e9086a10e46fd40e98782006422381550046100c01780e91c0e01ac1208f1e88070f04994844702aa008c0178fcf264d098e99782628783006477081558032414c017859302aa03a478e41558032414c0aa80e90d6e0ed643f91a885ff04ac2d3914481d318c4902840f082214ec07441559eb60062074c019009a18ea00cc40301d200640aa88a2803303a4017801924a203a401782ff087200646aa88d1081e111c06483b50026014483980b71ac64aa46b940198a760bfc00c80e90c62175c22383c1115201dc889801c878337b400983b585fe104420780190c6218ea17fd2050031098e29284e309ca15e2128d0bf1ffa40f2074c0e902aa006401788bd2652382a074c0e904a216144138477003218c41314251888e00640748155019200bc318825104aa237c7bf817d002646a40de885908223954247912284a300bc3188c9d117a3ad20aac01910fa055431893270c6222f48c68e1882ab006407486311bda004c8d4853b081e104431d40e98032100c16680e9080600643188155265209420aac63105fe40c40aa42ff8c624c52074c01908060bfc71b80e885ff0064223840d04aa) (ReplayFast.packedGroup 6 0x6a66df81211b6d056e0ad814f014205cc7a8806f04aa174c09784210851056e0a780db1ffa08ec0c490e9085205ca036c0a300da094c0ad80c1086227aa0adc14f00da056c037895f1249056e1dc80a1014616e42e9831d025e10a452690271e3504be2e9814f0092192c24886a720c6133c0e6812e80df44c421f80651ea2095430c858f0b2e0fc421484950922056a036c0a31ffa01b4060845b0dda0ec4425841b226210a44af88fd1e3501b67fe80db029e08ec047818921d201bc03681a908ae11f420d839509e906a67fe823b21d2036c0a78189058a023c036806f004245a403e804f014217ec05184550dda10a41d8834b0b7225fc12781a9091623fc25081f9128612ec1ba8559081216d49a585e50eee1dec308873d0f722db487b86a116dd04ce054885d02651fbe98787ee90bb028c12387c92701091e0b88246826704cc05447ef8fde20cc77a47ef884e2482099c0a302661f24496818d0dd2109c73f47c98f9206f48e847c980ca10fc84c909d037a3a4231ac2b104761f24412855909a20fea234cef3244636620b9cf1702e63c7a218c46907fe488c78d809d08623aba234c3b908d229342dc895e88d336146dd809d086314f42b192a48853036c21f8065084e3d440be82551536208c30d861d12fe163c245901711fd04ce099913102d3036c099832502e210a43848617279e165c856863502d219849dc8373091623fa214c323072a059a1bbc3770146031c05484310fde10a412983b1101227a2214c7ef0146031c2148469121d17660de844c88530cc406e80e702e2139c65f8429048e093418e897f13de176435382b502a227c44f383b30d461cc44f447ef81ba11a446989c510c2243a234c83312510dde05180c7015200741bb8859109a0ea40c6895310b90dde15980a3018e226c3df85431456236c032846906ee236484e888888d31fbc024814f233e333c2348a1b0b5616a45138a25079612dc51148db92a6224a46ccf7b09624f94223489b8146031c28687bf0a8628ac50d837792a60dda2ecc0dd02e218d42ec42b3814610fc15944d188ee4d2a23ed2d505d61ab423e84d0912f0ffc3178bd6843f14f441d4219a26208dc1758fe5043207f47bc821e90c3212c2ec46ab829e012482d8fd31262106c2a088390d560b5417284ab2256226c26844a1829e013c11b90a9094244aa355c14f00923a6489586ad0d562862425c4910a2a1bb415b478d87724022099c171048e108c8028cbf035648bc17481330c6a21844bf46eb89d6036c1239085058a1bac2a785f08b7f165c162456d8dda0ec440482050db218bc5e140ab8a861efc4eb40a981561e3405440ab815615b42df92231c8916fe055856d027e488c3ba8f06815702a43c6856d015216fc0558d9c8b7f20cc05488f90ada16fc7708ef28f8b151c075456d81521e342b687c4815714c40c684d701551f1605488f90f8a16fc71289411cc51f16054802311f2173421680a1069613ac27484d50a5617340119131085a13e436885bf0be2317c39d478da306008a2dfc52b004610b42e6818d219e02ac12a84d521820d2c05088d90f8915b60548023085a173447c852b019f120480780cf09f902a646d80a90ada16fc42585bf112e21622dfd2231e0515b62b680a9101e247c81888971c8115b646d891f0152252c02c9031112e337c66d8ef91dbe409c2f3847b090616f42df87a70eee1e3420290650ad9252e8188a0b109d247e46d80a924464dba348c4a30c1f3ff40ff860f0cc102a6054894b129902a605488db0d22488c72f469191b602a44a6807d01460304845845b08be0ffc20d852b1dba103c26b891f0d223c5a4a6c0a911b6253443f903100fa0ddc845494d91b602a4911888881532534054903112d6282c296496b929a25aa0cbc19723dd25ae46d80a900b240c44b5908e92db002c826496b84b601f42c88fe2857317047ac85e50e520ae24a6c0a91297236c03e80a30faf030482d40a98152252c9b440a991b6252c3eb80590146120484583ff015201f406040a988b6117c20d852b09ee13f420786d9015209548018f1a8faf236c02c87d721421f7a3ebced90902254c3eb887c9297488c46dc94b11b625ac4a68d9e92d7236c4a5896b106636a24b5c8db129625b44b588971ac6120476f8dac92db236c4a588330e9e369a4b5c8330a41236e4a588db123225ac77a843f00ca427444b8f0292d7252c46d8a0b124306f477c48db9296236c41989211ca1257e221818d0a62135c9d290ce924724c42ce48db9296236c419895f1e3e325478b854111e239fc27388cb0a7a1dd40be8edd0272248c2098d0b1a1e3fd43b6495f92be15047e9905b126220e42fd8481201e06f4858855918fa167475a495f992a24960de8f1a912f15047e984190836225a46dc94b11b620cc29648db9296249446d8929837a114246dc42702fa028c7a888db04aa0194850896912be06f4494495fa6ce257c11d84811dbe42c421c495f89ce22e404d935b26b2054c0a593a702de257c175832302f525a60de887c92cf3b7c43e485d93b22174508496382f60ec4562489780ca10fc2138f5102fa095444b485d8c7e4ea22cec23b009616c42db859d0d5a21724afc59d024525669038ea492af063485d494b92ae3b844ac8d9f2062252a4acc9591ad2256c8188db692b7)))) (q (q (ReplayFast.packedGroup 6 0x1fdc8308e81014203142dc8243000e002c0528481197a3b72055cb43001202ac35b88330a763d6c2b586f684cf15147ad857884cb1a4c34a83f1118902ae02c80ab001200f47fd875f1cde04fc29d90a10dee24040418623109205f489f822584ee06da0eac17d109102ae0558589044a07541ca826500ca0894055804d279a11dc80d84b11eb612bc22342659ede08960ea80ab001222fc45586b70d9a0a7431141d5801201640ea813f1ff610d411581d883ab1624055c009015623540ea8ffb1145075600488d504ce433c7a888891eb6224a055d0cd00121b3431180ab0d6e488c37b84e7027e00f402c808311ae1704210847709060ae42ac8827086a40ac11281c303aa157431d8265215e0edc06b831705f50ae6004813f057218ea210c009084102ae00486cd0c460024055874f0ded02ae004803d1eb614ec1dd843f00ca109c0be80ab086a42fc23b84219dbe18ea201c05d08690f0e036875e877f480c04e4395a03610da016c02d0e7e1f0c35a910f0dc10dde48486f686eb135498b8ab8863b4a2c0b5431592ba1482183c34f058605d2159d05509610ab682a859284db216499e875e843309743128ecb05023d9c2ac92ae83db027c3ab41cd8b2612c40d2c4dd1015068e0058f6682e7110426b934520b905a62bf933082670ea41d086e08157070c4038011114242ba004c0ab1066008c00481332062224a099c833037a00248188450815700248fb806c80c313743ad400980da00249a481a300c205a429e8133039a069423b93b718de05cc05541cd928238920d2c7f909ed04ce0de816880c3068c036800901460184050806d085643d49db857d08ee122424681331e6234dc69a853d12fe21c427b413380da4edc23b80a108563b7c69e81330a5625420d1c06d0012110c91184af08ee4edc84e8065240e255c6d6417380b2028c7a989010afa3a320b4ce910d9a398a0adc5cd226210ca099c4770912123427b8edf09aa350443d412f98de13042db40ab9ace1b346bb406181824872004c0a3025e030c0558061025e23440118889115201b4004848f00a2028c06d813302fa056c01986df25f615cc2c0855915364a9418b81b30679056e06d817123e2045c1a483c2826701840978877004622247ff840f0eb621f2097c0610012028c41984030a650186004802300da0184097818d0886488c53d8544825f036c0c6922309ae14c4451899f006605c43a5887880c301840c692070dd22472030c06d0012123c40b814f00a2036c41f811503da04cc85440098012008c4b4888880130184011922311463a6c00440619dc201842998f5104aa0194159818700462224036812f08ee259a097c3bb0046222446488cf009a205c1eb85590836201c2e084d909b6179430c86dd0b1e0fc41df8f6080c3008c903800927ca224a004d3e5095e14c426b818d088614b446288bd2142120c23d84f90012018436a8a4d23fa16f424f406d82b601b409780a309e1056e097806d02b6008c4518059214240c4444415b80da40c40ad40ab834a23a4055415b80da215c4b4813380ae4282097cee100d904460118858821f06f46d140a99f620812037c5d9114501b6051806d0046460c03782d905b61964384826d218101be0368023085a116c22b852b2306173405480a3018201240a7812f00de043c0bb80490f3a13dc27c84770da2044408985f103da2092087c5cd004644c421680a101b60d2c27584e9120a1cec37585f1060e3eda037c023085a02a422d80a30182019421f814f0092008c21685cd226201bc0bb8f5104aa430430c858f0b2e0fc424a810f1f7e20941a5908502221b1c861406f804617348c1806e825f01b401180a30b9a44c48c180a902d204cc3fa812f1de639c42218a7a825f008c21680a308b604bc060413380da008c21691830b9a028c054913102d204cc1a5890509aa116c060814f004610b422b852b262e0124011842d0b9a240c2f885590b4e4d2c412851c8267008c216845b0182053c2e68f9f046a15dc2d388fb127e17c41b193d2825f019421f80a30152008c8c1842d0b9a44c40b4814f00923d4412a90c10c32163c2cb83f1092a043c7df882506961b1c2768fe10c964a1c98e90ea821f16a42d384cf0be2122c179408d8c921244266406d86ee01b482d8fd3126210642a088850152028c097829705220b7432681330346148c3eb8049029e4c24302810f096e02340bb8a190c6a1fba099c293191605f42138d0b037a344a097c37700da416c7e989310a8220e405480dd014604bc3eb8049029e1aac7fe823b0b3a160c89586610e861bfc9a8412fa0b63f4c498841b08321504442883901b6065c3eb8049029e1aac8c98e9904320ab41d8831480db04cc1bb80a900da0a4414982cf05b2193432c83ab0dde1c2409781770e6e02743748c7a825f028c16e82d903560a4c14b816f084630bc30d80c104aa4c247a88477271501b6099806d02ee028c0d283b1025e24b40c6880914f904be3e4806d82660ddc05480a301b601b409780c108d230bc22d841b1ea2109c12a817d1a4a186a097c0a906ee04cc036812f1e064f9477a412f826602a40a7837700da0284051892102b601bc2e9812f063a10a20adc377015204cc0368921029e036c7fe823b031243a4214406d814601b41e6815b0182116c0b9841b26d6) (ReplayFast.packedGroup 6 0x11fc3d3418b89ae008c35b844110da0ee482e41878876201a037c06f0d6e061c45186250b760dfc226418780de1adc82a8589086d01be011806e814f00dc053415d8012101c240882c828f29d43878a728263002470e410d8012414c6fd40a9817e117a053c13f01e502962eb86ed0762202447e80a8814708ac475408d89ca1b141a5407b8c8e023203cc14f25aa012406d814700f2091c0b882cc80f3067483c406d85aa0b8403c813080c301ec2cf83f680bb18a4654405987fe1eaa013c9c523ee33b2004cb430146009c060800920b60172004c06d0786002401386b719a6235c02e84ff00b214ec21f83ff084e0fac41880ed0316061c9c6913722f6050c10390aa80b3028c013805d00121adc05387b700b201b41e180c302ba23546f6801f002604340308033014a1b7c26e909709f610441e585e480c30024013815d11aa017405387b7117e12b40308622814b0294311415d8012009c02e86b7014e1edc20180091bda00842bf93af0066096c439913f03aa188a086c035226e021423b813920ca045421a82b110d101b6053800900da08743db86fd11aa0186030863a80db002405387b7091e014401388ab117e0174050806d0a76043425484ad11aa0fcc1ed80330dbe16942ac858b0a561322036c009004e1adc02e80a70f6e10fc7ff817d09ce401401980db00d90296273806d83a218ea013c8331686009c0ae83c900da029c7298f5b240e3982013c02702ba0f2403680a3014a031c36988330962406c29d40a5814a05740c6918310660f240368b430ad63c620c8c4d102290636052842d029e009c0388569229e22343e583f502b2129436190ed0b321ec42d484b52612060412581772532044a0c0c1812102198437185f083030ad43464027804e01c40478027014a246c0ae83c900da029c0c6402782ba0f2403680a70302009c0c6cb430f6d009e0c0804b014a05741e4806d047615fc2db85b1031a1ab4353824903f2009c01585550bf106362bf823b0096266c97593bb0b9e3e020c0c0a50a1a10b40ae8b43079201b4419856b1fa63c62052cb4302ba0f24036856b014a102479740a582ba0f2403680a5031a06441ca8eb3011e015c1128e81030224ca112c0a5032206340ae83c900da0e54759808f00ae08944a4833c872b05741e4806d014a06341129099084e05f45058ec31d260cf60a785410c1a2432112c50d086906460ae818d079201b4052814f1eb6119c9038ebe831b05741e4806d031a158c4198f1d1eb6481c797418d831a4f240ae418d844202940a7804902ba20940e1849c814b05745a183c900da029c052415d968600240ae818d0dee3d6c419853a831b0634829800902ba3c147ad88331ded0636004815d031a3c147848f5b14163bda0c6c009014e4d24052c07f014905760ae8009014e063476987b6831b05740c680a3018e1b4c48c418d89fe40d421789570039057627f805d02ba002405384af08ee4edc7698e4882bb3b4c9a48009031a109c9038ef6818b05c48028cbf277206ac17287c080cb0ac4019405d96860194004805d0189029666a8e6480bb0194004805d24461bda02ec06500b242840328009014a017475f40a580120294797842d014602ae060845a814b0024052815d0e810296032800901563c1402780a51d1e036c02c80a30322249c0b880c110d1064606d80a30796057427d840f09aa3ffc0be861f02de027418b833d036613f2052c065001201640c884dd014a11dc86f84fb0a5643b4797815d8db23cca052c065001201640c880ab1e0a055c05180a51d7e24d47ff815d082208949128f2e844b158c8588f7b1ed6179404084f3037102961ca815700b224d48ce80a501960fec09c8224872b00d402c8157010604e41fd80cb233902ae03280090155087631193491c4d02ae02c80ab018b029c03f87c681574d2485086f680cb00246dc8443213a01949038daa814f0fc40558009043a100421080a723ee3682053c421015603146f680571202150420083f1043a11141ca80a7114a35c2210c40107e2087421083951da63672210c3f1018a002410e8420880310041f880c500120874214928f219a1082214c009077210041f880ab018a087425485411bda015c4808429088a029c88f817d0b76214c6bc442981ce36f43598538880310040554421a40e36e21f8c0ab07e21006051821d24490fc6004922307e210047fd8409837a3cca200c0ab018a028c10e80c1027e016401e80830a824f1420443f1801204fc02c803d2446020c06280ab07e210642008409a46205f411280a488033fec79743f18156028c10e80c1244604fc83e87751e610af69de816f1dde007c14b90c8843b00240628f5b07e202ac03e83df043a481c771908b201e10243bc8b4309023afc69d90b10abe1594797840121da14ac76e421d815603147ad821d07e20af480d89588803136426d876687e30314055891b1dc2119c09c8b431eb60af41f88f2f12da05021f8d20701890af606280ab043a481c78241f983f20af40fd43b795d22c940d98b12872b02ac06280a3243a087406042fba41e482c009921a85731b3c14ec0811665050601e9056818b2d0c00480c5015620cc77b842b1fa63c64200893b0281031612d8b43079201b47a880c51e3a164479040c59ea20f240368b43219e3c64055803d085a)) (q (ReplayFast.packedGroup 6 0x7b42229101062e4b0c0ce40f582c2044422480b301ea203c2338413009601ac3af809f0b8e097412181c1006203f407f806510b20544110893c88cf039401940f5822211240b0875f016611a42eb81ed01ea00cc1d08467050503d62eb8477049207b401e804b0b8e054412182210016070407a4469807a0444224804b02c21d7c059847710b208647b3815385324912088c1cf016611dc0a981111dbe20ea233c83b0c5e18a4088875e889b175c4a94445866218cc4148fdc82c3058408844438faa10520a8c1ed02a209fa0f6c11104ba1d7a059c0b302221d7c0a888e5016604443af8629107505461d4883a8167006443680c9006a104c059880f027e07b487c884f00be020c221827702a1110e20981b702fa02ea0f6c25502a3164441d40b3803203240598013009e112493c8f7f082502ce00c886d019200d420985c1016643e442783bb00be07b441a80110ebe032c05c88df08860544281811508920a6442d44439006411c2098acd116a2134283863283db006420980c90166200c823800b0386112403280b911be3dfc00f8503159a22d4426906f0c6502ce00c80c904aa4124935800b0382112405980658ebe4a8494d8065043102ce4019047082609ac221801f00e602cc28181ec8887104c37880b70f6618ca21fd04903823d641408559094d00260048c42886f00246224433801230fa218c0091bb510a60048d5a884f00247034421801237f2209c0091059103e0048c30881300246e744078012372a201c009184910060048dc887ef00246e143f38012309a1f8c0091c110fae0048df287bb00246ec43db8012353a1e4c0090c590f0e0048c2a878300246ea43b5801230d21cac0091bad0e3e0048dc486ff00246e643558012101a19ec0091c2d0c6e0048e1e862b00241e043018012380217fc0091bfd0b360048d52858700241da42b580123562154c0091bf50a9e0048e1484b7002470c4241801237da118c0091c1508960048e1a843b00246f342178012357a103c00917ed07e60048c4c83eb002462041d58012313a0e6c009042d072e0048c4a81d30024074418f8012312200cc0c70246008c006801910b205860de883a81eb07d407a4153889241543af41238246006406381c300d600fc82a875f02a6188c47887b70092053c854822103ae0a6408a80cb08c205f498d825504fe0ea431d41538032031c091905503861d7c01f806b02a61edc64a86f725e6095481584131dba14f431d41538d86053c85489a722d5048e063801901ca00cc0918153031e0674006804122be3d9c484800b0382012c28a824902c21f7a0cec5c70ed221320c7c019018e066c2739101062e05bc0c793431075063e0c793430871063e063800d049205a20b0c4811086403a0a9c1230b8e00640728033018e054c164880b1ece003c0e090450af22134223853311e200343ef824905fe2d1a0a9cf5b003207340a9884f034a18ca0a9c0c7001a3d9c0e0806b013e012c12481690061048e00c80e500661d7c21a81230c4623c428687b6829738dc37b4123818e00643af800d049201ac28a87b7192a403c37b855903364bcc273823124d205a40b740e5818e01f4035833101ca22ac45f875f086a0e84091862300521bdc29884af192a06fc4bd847f0f6e04e408e817d0d86036c15381cb0312214419d4029917e22ac063806b03364bcc40d88131daa05ec1c78f47046e4e9c014819d1049048e063831b13aa05f412a931a81cb048c0a5825d074209fc110804b018e01ac04f90a90132039401881c11ecd039619880cb01ca05842ac8633201e18c20a5d2ef0b25048e19880c700d6048c09d819b25e6204c1c792691e8e00a44c98215033a1b0c0bd8825259904ee9a1887c82470974063806b0a62048c02583008247457c224401d846e08c415481f680333644026801d0032205c1eb93cd0836031c2ac8123027600fc8f0905511a904ee44f8ecb0869048e988804d0c3602c489891c6803300741cc86990296031c9888e99018e007434c9311009a0f5c1ee80b1279a093420c88170732052c03588912152363c0a987fb0032069c091854309920e6438587f11fe1048e12683990b4a43bc3b7812302c600ac019817b0f2100661cc80c70336146c28f885f02ea13243b78018803b031c026806b0276205c2ac83d7279a106405e801d031e083c10d889103aa148c25f85b483ab031c09d804d07ae007403580bd102e15649e6818f041e224410d84c70b69067620c877f265d063e063806b017a1064969826f072e4cbc29484bb097a224411081931102063a0c9c80d0871063e12681930e350076063806b009a04ec05e93cd049a063c16f82090e1600720c7c0c700d6013409d80bd279a0934969826f072e007600e85430f7e2d945a7871f16c104ee063806b009a063c05e82691d9a052c98890e90275063e063806b017a09a4766814b262201341eb841b047a44c4175414b818e01ac40b814b112216ac93b814b0956133a0aac1bf138204e41aa8112818f00240638155037a03a2063c00900460f040c580330742031c138825d076227e20c5c009004609c41e0825d0b8e031c81589e504920902037c0090316063c037800d10d9062e0c5887700461adc004818f019244047b3831700160b0c2a284dd08c2202c0be8314831701bc0c5418d88f2) (q (ReplayFast.packedGroup 6 0xb6432c870d08ee4c246068ba507fe0f2c6838bbd037e458c5a380810976169c15041ab99d2193432f849318be12045d641a58a560b6432c870d059e194c2158c6d26920ecc0d28c5f1a7a46e460641a5834a307463884af027e11dc1eb83d500a615647728cb0834b0ea402e8c1922ca31aa0d1c43305b20b3c16e829310ae40a42cd8013128e12d425e81ab120a37d415e8403214e0f0a0cec1ff0f7505a69c3912082c3111c258843509ae202a0aec39703bd054e1a18d94829b476419783910179052e1cb80ba828f051c53b413b96662cbc3878b308247264c8e64111881e1cea07fc023062903f652f8b9f03622bd2021c043045604fc85a80a681eb1a0c47740f38b9a240c0f585f0804b03cc1a5824b004a4a1a079c14f0092109448285a70b4a42a426780211039038e0b8811280531b6429e862f10aa2b541af8be28037006c00e85c10052403c2f286d9081100a600d80290ab20304025823b2502170422a88b1204e248c138831b0c4a097421f8aa8805300740148ee9016706f42044029837a087200dc455083205c4123900501b64ab465f8317018201240a6801b11623f9485986f08037012465f81ab2166006a00ec42b085a10840de8300803329445678081150d0036079806f018e01ac00c801d001a066c27392f3005202cc4c992f709ce209442240b389ce066c035923925ed00a626184b925e1003600680f300de006423b84af06ed0076006806f003211dc00e82c909ee03cc2988376803b0034079806f003211dc00e90df0a7a18ec7ad81a50565007607982ad0c450036014801d016601bc00c80c7001a01940798477095e1bdc6618122816701bc0638029001a019400e80f30032123c23b80b30f6e188c01e80fe816701bc063802900320034032848f003a3d6c0598631034a14b2059c0f300de031c0358c0901e9007601480f3003a22ac4698621116d0076079806f018e00a400680650032123c025847701c600cc05984af0b0a25cc20c801d11121bdc3ef8219106a00f40a9401d8096189c035819b25e63b541378993003a085494581fb069205aa059c06f018e00a40068065203a01bc063819901c600cc191800d00ca0064025841907a605bc0b5802b04764a2a014c06f0096031c079801908ee027c03580e3006616241248065022203f48c980290166106401581c92696156409d81990f5d04ee313806b003a09bc0ca80bc81fb01bc00c8477095e03f47ad82670f7e437a07ec06f0b120194079801908ee4d2c2ac80e30066092402580c7013e01ac0b4850901f9048e25782c9101614ca088c0190c8a1944286849281e703cc03780c7004600340328019091e21fc0de879281e701bc011801908ee00f4079811101fe18aa088c06f003203cc01e8477037a03fc2b340f380de00640118477022203cc257888881e701bc226801908ee048c01e80e300663e3c7ac86d10ab203ca091c4af115103ce0638023001a019403585870032123c02688dd08ee027c09188910272363c26280f3019607f42d94123818e01ac2c3802311ba0034032804d00320884140828704aa0e6c46f8195046e09343a68162822301bc063806b0b0e008c006806511ba139c0cd92f3117209541348d8f1122088413f83a911064b6412c843881eb00f400c8477213e03cc0d1862281c7038c03740e587f2114a071c0e301ca0064247811081cb031c07180f50246039419885008247048c2c48331049d048e06380e301c903d600c8477018e027c198840d075a0e840bd84af088e0444026848901ea2a4c0f1825281eb01ac07a809927ba48dc48b40f584420c2413f80f50755044606380e580ca003401180e481c701bc07180c7003201ac23b84af2152415411080c70032123c032800d004601ac04f80490c0a1bdc45588eb0eaa3a6407ac255246d038e037801908ee073c198817b0c6e0b04071811120a6094c547829f0f25038e00c8477066205ec06381cf001a4d2c011824b0662073c00c82c1151e0a7c0e98f670f6d00a6063802900ca048c24080e3095e04ea071c0f50052048c05084e706960194071800c81fb08ec2ca8ff281c7403c2ac85fb033638dc2dc80fd1cde01bc98d82552056173c0cd931b1e763b5403580190b72139c45c814b01c619f497b85b324721aba0a5c255062e0912091d3430f2500a6032802902460d52014c0f500ca052c0ae853b1cde0c54037806b090202848078559095e1bdc273819b25e60d2c12a85b9205609141218435062e0704025823b063a00a20a5c06502c20c5424084af02950586032815d8046054600680c681eb019407a80c702a2048e09187b682a3120402283c90c46048e011800c81eb03d49a1856681eb17ec07a806f024611dc25780f500de13740a887df1eb6202c296415181ea01bc03285fb024611dc02240ff89ba18e427b81b1213d03f69a1845081eb019403e80ff01ea429c84590df0a7a3f8c0748e3710f903d603280f501fa0d5207fc06501ea12040ae80fd8a5a38dc3ef91630a62110424a84e081eb13741dc91b6816700c4236912e80cb019407a886d006a05843af80b308ee104c05390b90196002c31984af109a139c0cd923502dd01964078111089203f401980f502c202cc23b80c900ca26ec0b88633043e437a032c04f0492019442c40fd82c21d7c209826d0bae) (ReplayFast.packedGroup 6 0x30404f8b4722c625842cc84bb094a12d40d283b9085a00b42dc85d103a61cec822878d1b823254090807f0302054a0afc1d521da14ac7a680c1013e460c01381e3034a0ee401685b90b9a074c90b90451b5500b621681fb06961b441ba85f10ab215fc2bd8571005a0b14092402d80820f4423f900f00d2060c0c2906f1132057c93681bb0016362c01681dc8307303c6dd8d8511961dd436d811d0306070c40681dd044608a47ab82a483f703ac27c82b509aa07b604f834a83c7009c40c83af08ee4b8499a41d585d20b5c17182e70ca61a5c8748f410afe08fa0e9cdb9268636ea0e5c66d267d007600e8456821f010401a810e828312c42c9843d2682104401a805f00b23da480f826524c1048e091826e811f00ec1ff87470f320fba038c87d011e3c1c0a08ec1039636ec0388e63045604fc01b80830086001c23b81db0ab231ba047c1411d82096c0e98f1b00ee215c04741d3839636ec0388e6f1cc5050643e825b03a6075490f8f0722c6072c6dd8f3300e2398c01b813f0282403c24080050ab2020c11085b7097612dc25f90ed14d6189479841d59e36072c6dd80711cc621f490f8e6f1e0d074e12d81cb1b7601c4731887d243e25847838e6f1e35072e43e825b03960b1c79841cb90fa096c6a08c6d1e0e01c473185c51dd23b02038c25b1a8234f443e80710c8236ea038c1cb00e23c6c43e93491e0e0ffc7b480ed226e32bc760822108ee1564418813922b20a6415882051e621b7c3768341067e0e6c13e83171731072e43e93491e0e34f46a0825b0c8236ec0388f1b07fe017c2168d3f1ed23b042bf84570a5603b489b8221044e08b423b8479106216c44328139027a163c102880922b23f7c4bd82990f124f4419d407184b601dc42b808f00e23b02047d0551e6501c67998071009e096c03b825d1ece0704378857f1d224ebc4ea820480e3013c798933d0ada0ac410c40258a56150412d84d7004a0c042c49349043a102427b8477276e31bc10b8559012500962a0825b09ae14ac216804109f23b74368840909ee11dc038823122be485c18d85b9120617c42ac8059042e053c024857f004901c6295854104b6135c27b84771dba102427c86d1085a072c0ea81d3042e22341fa8071229e12ec252808f0b4e16640c0849a83a701f406088f522be0c6a0adcdbf268636f2092c15b024a06920adc15b001a35f40de91831af1049600683db1afa0ea40de853d11961dd46bc811d027210b48c18d77156612bc64a80eb08ee20dc36881d30c521c446bd85cd0cf604942f889051ae6169421d82af099d074e141873904aa1bcc37a90c11af5056e0ad8d79037a35f20adc00d07b6056c6bd858920aa35ba0e4c09f085e20642be848d0706126a0adc15b0363173404f842f0afa17c463784890d49056e8438f4d0356037c0ad41ab885e0f6421785cd0be223ec2c3801700a6092c47d893706a243bc0b380b12181069608781a51b420b3433d85cd10da10b40d88d9d17fe2ff40d584e909d6205407541ab836236740d58d708363368c0d881bd1b3d06c68c1886c821f043c6cf41ab830a232c6d141a5a686368a0d1c42d1042137a0c7c66d0dca16fc227414b8e0e06840a54187813e125c22a854a81532b6c5e191c516d1009e06f8fd3085a02a406f854123ee1964326905b0dce06948188027030e081c20783b503961b6444b41878c9a10b432c86e70836106416c82cf05260a448ba81a30766063c0c38523049e093424a836d02ea013c4358057015e18642c781bd183a344c1ff83ee804f037c0d29031085a02a42a082d9059e00240138c131a16351c8ba83ff0766321c29e921317f1069606f905b085a106405485410cb20b641678707069a06946a18d470c520ecc42a41a58182068e326842d0cb21b9c20e82d9059e0a541498291052e066c05683b30062061c127824d06da013c0ba4187859e0b641d9864d085a1964373829305222d141b5856c8153037c2a080a921da00240de81ca81bf061c06f843303460ed421d83bb09ae196416d82d9082a16e4384839c830f06ac06f8961030e115c29580bf030e069416782d90766196438481b11a7a351c6898c1d09ae4f2c21d84f70b1e11dc40c938d19ed06c632c82d90e12072469a867b09aa06c20e4c3a90526027c32682db05b20b3c16e829109ae06c44778c13037e0cdc09f83cd18ce22641b68171190d06c62e693cb09f21b442f885a5024d06960d281bd24b6344a0c3c2d90cb21c2414982970832106c476842b0c36063c058816f030e34d46a38899190d06ae06f89610cb20b6c16c82cf05ba23d490e845f0e120ecc295818f030e34d46a384d70752226476e92931256321c0b88c66830f0ee40d281bd09ae061c689418f836233b206fc0df21da115c215818f035634d48af8cec835706ac0d8c1bd19ed06ae1dc92d1034b06f469e418fa70a350a06fc2d90cb21c3416780df0866063c0e583a90766017206fc1a505b2196438680df035605cc6a641ab8a560b6c16c82cf05ba0a441d483b300ba33cc26b81ab036212046358899037e0cdc646813901c633420d8c3a9175e2eb438884f8835714ac2609317024d037e16c86590e1a197416d8d391a7a17d431483a903562eb425a84c122c62ec406f85a31a0e0f8c5df41ab834a33a42fa8d3d1a7218a41d481ab0a56))))) (q (q (q (ReplayFast.packedGroup 6 0x5406a808b01d2031a087c3bf0799043607f8945018d03fe06f801501fe0e3c8af837e81ff325417f87ed0b8e408483b40df867a4d0c12d4015802a037c19e80c700c643d42ac8ecb20a60a9a06fc01504b6022e20081bd01420a9a00ac015018e043c031401581160054118853109ae031c21584af09f211dc36c83d50afa109a045c8e7018d005699280c701164edc00a80628117037c0634015802a10ec1dd80c70856135c1ea857d100e101a00ac0c708560f5404580150afa031c21d83bb0856135c85384150b720d2c8988e9d08621d6c1ca40cf827e26ac26b8531088627247a984bd0a16271a004c0c709020ea429e8edd25c6325476f84d5072a0a9c0048437201e15643ba81bb027204fc0be800b0a820d348f785230946033c11283930c521db41c68854819f1c0c74c81490eda16c4353900a814317ec29e80ff085a17340678775027e002c1d4853d0376173489885fb01fe02842168fd30fea0434087d325276d02863ba813f001610b429e80a10696135427484eb09ee13e423b86d1276e04442f840e989ae06f429e8c9509f222641f98403080e1b441fb842d014203a42e6834b118e17c2074d34306fd035612d8409192a0c02068c1271022077a061c277164d01be2a0825a80c701bc06185bb001600d431288750bc61b7436a86d90bc203a408780631c7e46fc115855d050209840fc80d103ae001c44e808305f246c406a87e70f521ddc26c8c830809034601a82ef23621f9c06a875d0f5247b423d80d1014d043e03780c30c4a2394061806f0b76189443a85e10ab2178c2eb80c1021d004626c83bd006a020c00881b508ca13da087c25d22023d9c8798271122227944de81c10442093c1b0928b13ee013c3f981750eba055c0d6832081d3097c113828081ab0e9c8d887488187030c0b9806e81870354037800b018603a421e82c301de07d401a81e30552042e076938d1fd60162077c52b21d903a606a9183018d030e07780c323060732061c06f2306030c138825d137a062c0bb80331bda007c27381d101d103be91282c281c3181c2ff828081ab01bc9a1813080df0c54037833d01aa460c11240d5837a0c6a037c06f07d6002c18a80c1063614dc1d480d505fe4d248b2837e81ab0ea429b889907ba135c64a837f09ee05c423b8155137501be1988315018201bc7a6822480df0304052400b801600b40878428801704940de80e100163e14038400b838a01bc077800b046e06941dc8125021608540708c2903ba201a005c12501de002c0e2802d0a2a05c4126882f01aa03ac54f85db0bbe065c9688d89007e09920cbc0ef0016071428a80d501d60494016824d02e22a7c2ed92170bbe065c01f91e0832f25846c040d581c203546c2412580de03bc00581c501c200b46088c151b6e065c29880eb0cde049428a8171049a361c01f9055038636f454a8a9f046e25840d28da908f20f2c90b81db0d62172413c827d0452088c4578642824b00b41e680e10351002e070802d001604946db83cd024236fa092c0ef00de4d24005810b042a038455981a50772201c0ee910302490776070809d087625846c6410b845e085c0d2400b801603840168db7037a36ea06ac0e1005a36dc01f925f043e0692005c1250662038455980ef013e00b4298818503ba093425784f908c21b4433780cb00160a3c06a9011113206ec18b831f07360dac1b782ab02161444123904904863054456424784f609dc58441dd824a03bc0e2804f056214c43a240ef848e06940ee80ef1ad6096482a8d6081df03bc0ee85c100de091c0d2842b038a00f41eb8c6f00a615642f082659d96494c6c441dd83ba06f40774259a43e01ba10fc06f0856071410f91e083bb03bc2e0806f048e06940708dbb242e239c6d640ef80de091c0d2842b038a03840168db71ad200f41eb8c6f095e014c2ac8d87038607740778914848f038401682471b6e256c6b44247848e12041dc85c104b241149ab92171b5a25846e0425981c23b7c6dd424784b203846b384d70772091a12cc0e11ace135c1dc87191ad5091e403843b12c2358a11bc42b00a20f5a117c5bb0c4a01bc21581c50bc2087e2ac83d4842f0ee407092d1267a027210ac0e11b7236540908dc0823311045a3878f0b1e095408c4207a37a059a0e2c477038a11dc0cb41fb85ae0b9c11f90e8838b06f4070819f895e01c20cbc0e1005a12bc6db415f8c5e31420adc19f23dd03860ad80e1021f06f410b40e183f6056c0af81bd001a106c89880e102b610ac0d2802d021e106460e854120b61a2c37f82071ada23c48078ee9024a15640e281970d224bc2103c00d0a82307489880e102b603743aa81ff24be362a0ffc8011ffa1aa430790ad0b4a0a2a0afc15b037a37043129121267a057c26e8c831c6e36b20fdcfd3001907160ad81bd1b15057e47290f320aa44047b383a7073e476c0e28759045d056e016815b03f600b460b8c13085200346df815f0a7a47dc2a08fd3034a106420d89310d161bfc3ba88cb027205f48f78523094607fc356855083ff134c23b934b09fa15643a9860f0fa616da0afc02d001a36fc29e854102be2d820fdd05b001907562e881ec83a7066c9958f471025060e2dc9216805b00b4037415f90aa14f40a9d1c515a901fe3008f76805b057c876852b03aa3d34013918305f6) (ReplayFast.packedGroup 6 0x52c00441ff83fe0022072c0e50011046608c800882bb003c0ae415b82b600220a6c14d0011074e0e980088347003c0d1407f801e01fa0e5c1cb00110236007808c842f4b340044215860e0022108c00f0659081e00786a483fb4bcc00441fb801e152a0fcc68b001107d64598008828b051400441ed801e17520efc00f03bd078e00781fc83bb0f8400441d5a65600220e8d001001107369ec8008825b003c09641c9801e08420e2c00f0d0d06c633d8008835738ec00441a99d9a00220d2d2f1001104a609480088343003c335419f990200220ced1af0011066e5fd8008833341cc0044197a2c600220caccb90011064663c800883172d1c004416d916a002205ac0b5001105963aa800882c73fe40044155a47200220a4c00f0c2504d6163800882630ca4004412f92c20022092c00f0c01048e4ae8008817302e400441219f920022088c199001102f605e8008815f02bc004407580ea0022039c07300110436007834a8213003c08440ff84d6002205fc0bf001101ae03580088063003c01840bb8176002205bc0b7001103d67bf800881d3066c00440df83420022056c0ad001102c6058800880ef01dc00440d59362283404089dc818f003c47740c1806a005c2ac933681671fa400b40ab801201d41078f7e80f3003c00486bb02ba02ea02dc00f01e9005e2158fd3085631bc246801700b612247e8934921ea093400788ef08ee009c22b84c100f200240fd85ad0b2e25fc16281ec80f305d454f8aa115461c8c0cf405b8012005c21583d9002623d47e981ab0361005e004800f00f248746378489091a10ac1ec80171fa24d2401390f50016115c7e984c3030e02ac3e981fb039240fc83f93350d4a0d9c1a8816700b601c4050813f04e902860b98e6880b731bc21584570982028402d871f0e622b82055c42b025e115a03ccc6f0856115c26085b7001e002421583d90026031c05e8c6f091a115c4778fd3030e130490e8489002e3f449a4802721ea0afc3e981fb0b5a02ac109823f00f202cc060825311c5031e2158c6f08ae13047e890f50b6e44444c940c595022a540408a468167002405980bd03320304126836f24560dc2060c00f0d9605942a9866081670024058821b040d02ae63784c10b6e003c2158c6f269205d40bd848d11de130424483d900263f4401390f50fa6444415f824d001e002434d836b02c61b2c05e878102450286637842b01422b1c260845681432b0c6378fd121ea4d24215800b01422ac40558a4b0986115a055c00921fe1ed444a82f50cce04fc3ff83311526072412940a1957a02ac15f80a08157450418282370ff631ba026c009009a01ac21580bf276e116426180948143292c0408a84813f0c9c56f937315b1022e0b6800880f30b548514047808e01e45ef871717b501e6388872317b901be59f800880db1d843b9806d0e5a1c945e0406d8ee62f0c3998bec80c70d143cf40618556038a022c00900e6065405b402b801210b427581d4804b3aac8078e30803b4cfc004401b95de2d340d78a58802b38dc004400f813e0026004801b002a01240a780250db2003c02288cb02fa007406d817120e24e9c23b84af00c5007600d80250db2031c0048015001e4d2421088cb02fa0ea4022853d029e0e5431a889921be093415384770a824d448b7876f169d003e01286d1018e00249a4842d005617c42dc85cd003a0ee400787ed0485007603080c7004a1b44015842d0be2173421185b92306006c36d8009004e4114036801d018a0faa030c0c7004a1b44216802b0be217348c180de8057031c8c1842d004a1b440048015003600ac48185f70f9616e403083b900da4d0c19e406da42e41141f84061818e00249a482a9242e1ff2015c559018e460c00d80250db600249a48061055202749a58477005501862bf80c72306135c03084770056092a030c847003500ae0048015029e0124943802b104a169c2d5888d08e2133a012c02500120054063801b00c2018c2a0806f00f201b4022406f804a006c03683950a7a2fe2036c1bd0035018e00d81bd054d0186489801a804b0094063918301de006c4898bf907810096063918301de006c00480db004a244c27c809d09aa0742012c0c701de002400a814f0092221c838401580c6005406088f4802b006c0de8009018e006c0608015008a30bc15388cb113205f480283948037031c00d8131004a43b200dc0c700124d24030814f0602010400d925f0439006e11d801b05320ac4102936110120d02030c08b0836031c00585d700124d24180806104620ffc02f8caf01da44dc2ac822108ee20c42d881390b1e4e341f7843b092a01bc2654061818e018c89880092692009c03090310b3601b430b882b033a1c2432a85a0811702ac0634045818e1bb41e681210db60e8c153854107623e5200dc049104a006c85b401d863622641ee401b8ab2064200ac7d7018d002600a801b018e13fc004813100de43b2004c08b002a031c2a091830012007200dc08b007a031c050801b243e4edc87a84770ab23b7c8f0821c803702840458015018e06f418084812162087411d804b0bae416c7e9900f008a156421885b7003604d44aa40a1818e1f5c00a408b818e00548c180b2802b005407f808b071e035421080a10601035600a808b0552043492d8240816702cc203408b81fe)) (q (ReplayFast.packedGroup 6 0x2ee1cc80ff017508fe8ea82570175053e0a78a17142a1c4c507414f829e29043968a30829f1c543908a2e812b274c4e0871513a101260a78049012908f6379934d0e221c7c5aa41c7a69e071a09ac13513ea08f44f4871f13dd08f60f081ad047904d60c9823f026a01e211fc9ef032610b411f89e90e621cac4f887e313e508fe8f481e1047b0c2c0a0c9af13b627ac040809a826b04d40a0845c847710b409a814111ed08de2a187bf13d9064e0068191832206f48dd81928323008c00693432376064211ac477217e093210fc21f00c61cb43908bf0843f018c5e28713178508765a7879703ed086e2cc818a842b168c0e0858d0b61082e10a821d05d507ae3918a6e81f718fc10480fb0179017602e8abf1c7907860e683b2835b07348d34157a5a24d5c763414d844204e42b04105800244dc65784770ab218f4356876f107a4cba03ec125078d012e03580bf043e012c03e80b681fb086c0a6404d86ae0e2488280bc80372e444378bc08003000422a801b179a2e940d98afb0162030a00dc00108aa10b420c80170036030c02680b1173a0edc13e8b9f047e2ea2026c0c301620edc13e8b4d009a2af200dc0bf08321154000862f018602c41db801b045a09f41158b9f15ea2d3455e804d175203f44338c0b172a0cc41b08381171e19c4151875d035a476c2798157020a2e6a07ecaf5173e14945d5850500e1013682f83671815006e00d80fd14a606cc533401b827203f40da81af15f100060f080bf085a115402680b104421bb400d81390001006e15d836700350786216804d01620784187801b047209320f0c0bf009a083c04c81cf08aa2e7400b842d04aa08840f08f0b1a8a352401d83cf226e19cc23c8087000e23cc12141e1817e095411080352196021a08dc30303d20262026c455085a02fc0f5804d16b64cec567404d974a2e141bc8bcd046a2f542d48bd30d26082c5ad824d17ae2e940e781e903c22e4c14482ef0fe61d743f3811b027a06cc5348afb159e01348bb4235979a2d6c11a8b5b0466093211acbd7174a08dc1c38234846f073c0f49289172507ae22a842d002e08dc5cf823b174e1cbc11e8ba9169a08fc2ef8ba103d60932120c61903163c340768f20847f3c2c2799136847b08dc5a68237085a093c1b38abc84772ddc2d48ba30c062d3411d8ba90fc62eac38e823d23d616ac5d0423d8f361f341c286b9049e0d445ca423b8b522d345d1824d039e07a40f58b8f174219d42ef9198846f1154216827b16fe08dc5c18b3b0476093459d8735039e07a40f58b7317020bbc33a823d07ca0a8c2ef86250eba2e243ee873d0fc61eb45c582cb0a621bea11ec33106660ce45ba8b890cf24f6a11dcb3b2396093459d423788aa09ec5bf8735085a084c2d48b87046e0e1c0da8a5c846f2cec0e781e916e64a247e183fd171108d65d281b514d1030e470823501862e9211ac27904f62c4a118ca6301022c82117cb1d0e5a2cc2114c88f14d905460a88064844b011405c82ea83c73c2c78f8f691d8906ae8988a9b035605b40f186188447296c52b827d14a9025e02580bf03f2025a10fc06b017e03d2069d36501a501f604b92710129015603e8054819301f4064409980fa08fa005c0990015025604a800a812f025c005409b8136002a10ec23d0015085611a800a83f308ec005414f829e002a024c049001502fe05f800a8097012c005406b80d6002a047cf69011d072e2ba860e83834884225418f831e06c203dc64d00f5067e10a817a82c3106c0fc40d981b6036209ac16103f502560358094812f01ac04b402d826a00b20c9c05110fd064602887b6830f01443c94183a77a345a04cc06b0131051628a84b90c19036600f80d902890586046814a8283145c28d8149017504c63e29216820f16dc2f886a70976108c835908081cb0b1404540b3820e1be405d40678cde14c426b8f530a2647ec1be871508c6121c1e2877c807f00fc005813100a100fe02880170eea3be41158051007e1dd42ad8ed70ac60f2c2578f1f23063c6a028c0510166003403e80c900ce213c0a880230a760394258857f1ece07049d7803325de14fc0e5915f0a65039602880b300ce213c0a8802320aa14ea033c0510166003497d92fd0ab2182c258403988ee08ac485803880a30034028806502a2008c0a0405180ce01dc05980e500a2062c0cf859f0f9e4bec00580c90b4e06744f08a1f215a02044da414180fa03240c84067832e12540a086fd002a019c032802300e218ec048c4410121050609781970952241a084c36f0f2a0db2060c17300e102ce006807d07be032406080b300ca05440348f69004610d40a081cb02c102ce06081090dfa4bec44f855901650426006805f006a08ac041813900a2030403e80c9091e4bec2ac80030532045400f80f504aa09fc1d4819281834bf403281510afe175c034800d07fe073c02f83cf226e11dc23c80ed1062023c110822d044e04e409e869510ca4564019829907420d0419d854709e6485c3d2897a8167179c21c40ad939e1a8c4df404d815a042200bc04d00160304059821d030e10ac9a48027243e005c2ac8e31196a3b2c8538ec71cda04bc74e8eb50306043210ec42b01663f4c03840b38166061e9a480170afa487c026800b1d8a46ec716400f801e1aea004c1870011086e00786ca8297) (q (ReplayFast.packedGroup 6 0x2caa06ac1eb14e102a600c80a901aa1cbc3948b35010229e206ac0190152053c3928b2f010229ca030c2291799011e06280470cfe00641048134808f011c00c81b112064e5c06a4047808e0e6c08d8193003201842fd80170a7a06f446581bf1e06050c08e8117025e3c5a08bc1bd006a0ffc02f808f203e045c3b18bd480c3031402381930736046c29781bf027212bc23b91bb113206f400b812f026201846328c611c8e034c72841319cfe32246428e7701a712bc01a84791ed204c402c40618762401403080d2808f4b1c0c9801707620064023862f0c523cbc44c81ef1d2605c404f4047818a046c00c92c7027619fc0238081028e0c2c9b2813582c6112a08dc079022302fc0c940c582fa232a007c0790a36150c22a800e81531dc4394872517a9006600c8192811b0c3441e406380c6087a00cc079003204d4054808d08aa16940138541098224140ef810d03ea007c062408d8152006408d808d027a0ea403c80bf004e1a5c2d290ed173a115c040841b16a2298430c824d03e6079c18981c5032902a600c811b026a0444054807908aa043430885b08223046c0468079017e052c26383a90221052e20c8456827b08bc59440f183ea03c405e41358236023410f84c700f202fc09a814f0e2a2f6414e8a76823700643a885fd0ea20064186883d0352007c013841b0235023600c8027011a0c343a8883d0bfa06a420d801f0237115c26080c588461a5c35384bb0909023600c8095004e1a5c06290e5036217342d28617120a02340d140c5803204bc04a80c507523f4c061815d0235045e03c80bf0a7a0ea402f862f1ed203b465788cb226e06fc116822704f219cc08e847925223f7c1f6808f0f12104434a93d10489031604a84570a5601e405f862f075203141ff8fd3098e06fc8dd8f17046202049af8899083e15bc54240c5812a115c2958079017e005c31783a919d63bd467781bf027202040a1813d1fa612ec2608231162a2c5c78186d708c609fc2e59216812b01e405f8455012902a603c80bf012b0ea429e814a803301e400c842d08aa025406280a90a7a045c03c80bf0752052e46581bf222e2c6208bc42d00f2052c22a801704120c343b7883d238a0fa499780bd003e004c3178629022e07ba054c079003211540548b2903da2cc43b783a4815301e400c842d08aa025406280a902a60ea45da40a9803210b403c8455012a03141d480a900f202fc38981c10002020453084c509e62eb20e0c76f238a2b72062c0c503822da45b0872d0e262d443b78b6a8383052c0d6818b04fa169429e821d152d06b603c80bf002e18bc3148f091e3a0ffc5ac414b80f202fc00b8477096e065c31786291e12410c78e4095803210b403c8455017e09340628095098a1f841158202818b2c1c58487291615025603c824d017e08ac1018b6916be13cc5b0401980f202fc34b81ad05be115c26080950a82131c25d80c5258e065c104838b017a007c0a581c1040e471400c8aad04f21c44555420780f202fc115802721ce1f84101c62f0c523b0a0a5c14b161a2c243888b0a829701e405f91c500322a2c3888a88812b06b422b8095018b01e405f8541098e07ec0a5409580f202fc00b820907160ec405e801f0026150426380c5118602548e280190c5e18a412481ef9cca3cbc64a8f08818b0ec41f48357018907b65998b310e262ca20f2cfd303f506b63a880d9035a0794031c67700c507963a881ad01b2087a0d6c0d900f21d4405f8541098e052e09a814b029e1c5415c8bd8829f29d45eb80811661052e395827d0e3e2cda09ac079017e044408d83350e2208c208dcba90e222eaa088cba514c2020458e40d983be023438340bb847a4d345ab872b16e102e665081f6816717340f686170a9e23ea055d081040d025626384c1022901e60c9811100f2131c22f4079812a064c088826100f206b406c813508b6117c21684c10156053c08a40ab812a012409a8fa504b202ac08d40798326044404a813520b61a5c01380d900f202cc21680b9017642b4384824f049a0c941fd84c108bd04460c98095026a009c0888699029606b406c8079016610b405c80bb215a093c12682b1225a47143c241ada0b6064a0a5c23f0a82052c1294111826a04449da8548829f013c126412d83c206b4185809a812b097c11d8193002e025409680b301761c2432b854d0f0a18fc0f0830b099e04bc259412d812a08ec088c135040603568e2809e812b08ec09a825d03261a5c13086ad025a053c04a84c7069e05d406a8111033a007c617816e81ab064c0ba8045004e0bac055809b07520352096c6ad0326098434b825f047604d412e802700f202cc21680b90176093411282eb02ea01cc13280f5016e07bc0f2812c84b3096412d426586da208c04a4261861a078212fc23b026a064c2a0819f04c227240f0830d0f4108ee09a825d03260d741b3825f0a8227044e487210e66274c4e7823b0fc5097e12e813506ce0d7411f929284bb064c12e8f4d0dd9097612f83b1026a064c0bd825d04c3064c2a087a284bf0ec40bd8094825304a4187876484bb01e4216824e84b71e2c4f1827d142909663c5872b0e22285a12bcb1f05421c5c59142539dce1bb20a5c36306ce066c013869904761af40a586e701721c0c341868105d60934089830f2539090e322864f0dcd) (ReplayFast.packedGroup 6 0x3c400f801300e601d405487e506ce24dc2d3807c8153445404fc69905d602641c6876a811742b4089407d80fa022c5a882471679022e13e880480fb2c24580827b160501be0e38b5716de1cc45b54061882e009c004894f0dce031c4bf86bd00b617f43a8405b80f211545b1400f80f2003c00cc0bf0019003e0c9806f18a201bc02d800f003201848768629002e002436883a900fa022c0758f04811700240458b0306be2a02045c009276a17b412b8b1b09820f2c58a407d96260d74582406f80120184368822b00de18a40758ebe80df016c87683a900de02041d4852b037d01be0048ba506ba2d6a02dc063002e00249ae800f003201e4874802700c2016c2d88a210cf201bc000809f0b463cec17282d305be022c03e87d10ec9027e0048a21032e12fc03ec24d044602045818b0d0e3e2c22037c67f011a1d4410a838902c5016e007801700124d74063867900b601bc3f584d280df002403c845500fa16da030c191002e0024037800f00c24d7400a806305a6168c35685b280df460c0c8406d804e00ca030c06123060932031c88b0011018600c8009230601841af883d00c615043c3406380120f1c272834c80c3460c00a854100bb0ea40d68b50808f21bc5a94019801201e433286bd0192006432486e7085a173c0d090ec8033002413982df0cca055403b85a300f203240079183002e00249ae87e30b65003e004800f0cca09cc0aa82df05a20264035400f80f2046c06480190442003c16b82cf00121b8c37290ed006614ac023862921e5011e00486d1008e13e446584d509ae05f41a68f18808f005c08d80090da203b427c88cb09aa135c0be834d1e0900ce10d9243032d003e110800f04aa0ea413f400f801e0064188800900f204dc22a82d30066031c32485a3018a058a019c01700124d742d640198236003c004807901320b9417382db05be0834109820f03220064019804708aa01360c581ad16c22d443908b6a808f005c004935d0236026416f82db05ca04941e38f408067002437280330bd242047a090ed2306130425d88ff011500ce216840b021a196c27180e4803309342f785eb0bda1b8c372810d0aae0b1433084e30115003e184867f0132046a004c033001200641cd800e8067002433f83b100320c2441e811b01320ecc100816323d2088403c862f0c5214640648017006618742d485a7013e0d6c02640339e3a03b478440098012064a007c221050d002603c80bf00660064110815f00ba03b4023800926863c72004c047001e01e405f80090032018409380d905be0b4428c8098808f0174019800f00120064110806321ca173487685a7008e185a031c079017e03b4465817d02be0ea4031801300f202fc8dd8e51075214f40df8139002e3f4c78b84af113211dc838813080c73e5c05e405d80f202fc01988cb02fa46ec00c822102be003c00b800900ba16ac2d4806321ca391c7e98f03120a0614802813080c7006402e85a90d3e08840af83a90a7a005c0308f090c520a1439c8609177d018600c85ab06221a5c03c80bf119605f411083a9004e00242f9824904fe026412a80d480bb003c09381e500f202fc01981272376232c00c822102be003c00b800900da011c7238fd310463c0c084818502e204c2023c1b121ca145c2d389048067003c00c80770052049c09781fb02aa0362014c5a90315003e03c80bf0032115403685a9031616ac21680010836106400b800904420ea400788cb02fa2154314853d23762ecc0148f091f2e1862014c3ff07964d7c86f90051cfd003e03c84550052002603c800f006600240bb845500b900ce007805100660e8c0bc80468013003c0bb800900bb0ea45608ac90e522b12004c541001202a4007817700ba05741278965151a09ec54f405d801e05dc00c81270176130426381e9022601741d1810e80bb003c0bb896315921c4456540098152003c0bb801901e6002410881270b56130426385f303d21cdc089809d07520172007c07900c2018c22a800e80c7018c2a18060808f1b6c564400f80c2011c007806e808f018c03080a9008e01be09386a700dd035616f81d080df01840318127098212ec47f80190b5216ac34b80a9004e01bc0869081049e02ea037c423256a0b12023c027104600240ef815d00de07d438082d10846241400f8013008e165c0d582b702f502a603c80bf003202a40ef80d185be0b4404c40a9849602ea031c0610a82064a030c1d30326018c00c806d004e208c34c83110b52115c20c841b00c205b48f9406185be083c30c870a808f208c382870902ce007c0fa401b84a2093200cc0790222011c00c801b00c202a459a8731166102a6393872b165d018600c8b1f16421c8c58e401b808e00640368019008e049c34c8079001e064401384550a820344004815d10461c04116822705e216dc2da8611021a02a400d873b08de11ac1d48bc117622e5c49c868f05ee0bf200dc0790032011c093819108aa150400485b50c2204342cb85b702ba03440fa82d105c2009c00b801b0d12210450c876503e2018200dc0a9024e208c00d8331049e2d12054c27904fa2dec3918b7c803708ac1d4801a80c30084461914502061daa023c061008e064c062854126a1018602381930236006403c838d1ec63f4c22a80a900c2035408b80810535045e00c8b2d0e46)))) (q (q (ReplayFast.packedGroup 6 0xe841cd8031007a021c0038057000a011c07a80011fa601c4837804304f64122021c00901ce2d6c567836102e2010c0c58e82808f003c020803d006a021c00392c0807b00c4404800f008200f4022c0090456005c75a8eab002a04bc1dc815700e100c6004800f008200d400b83bb00be0cac146808520ca08840da81af0062150402280711d5632cc0694045801e01041958809007b0ac40224031807a00c2022c27d04420e6c06180090742003c073839b143e2e4c05880010d462bec22b8bd5035e131c534404381862e4c2d48bd500121a8a020c0bf009100f601e827d145602c457f403d95d602c44ef4031806209f413d8b1080632e3413b8b28805f1b5492c400f805e003c0048025a30601c2007c009004a00bc038839f07420e9c1cd8031007a005472a905b001e3f4a01ec00900823b6c240900f027e39bc02180a701ee0014066867501060a8c113875d0fce005468a4031801201c4013806b017e06640ba89bb049a00c44788c93009500c6004802718ea012a017c025005e00241dc8c951cce4b447348031242e04bc72a403180121704733402f8012009440485d700d2325429884d7095e31cc27c847f0da200c40178e690d62170c0c687bd026500c6004842d1206439412485591c62203411580bf11e900be00483b9192a4114734402580122024012802f006201c2017c009002e392c01280bf027e2024017803d02ea139c07480151df2017c0419183045609f413b8f0b1d5610fc2e08534804b0024012905b00e10096004802f02ea011400b8cfb004e14c4012806b033a02dc0be81b90272082c04d4025804a2022017c009002e392c01e802f00e2150400a8ef9008e1b4402680bf027e017c041918304fa3e3c785404d8012272409081b3223239e2023c0090a82005c02389c9024227440d98e7909de18e2023c009002e005477c803d19f202fc09f805f0106089c115827d008e39e488c892f02fe13740d9837b09f1011e2a0839b01d2069415d84b915a500be00480171c9620240178031817e0096004801701d61b440b98f0d004a3c2c2e09217025e3be2012c009002e392c21690e5120615641248093004900be4dd8f4d0012005c67d80271e1609342e080cf009500a60048070801f0ffc000400b840a0026004800b0dda064c21683b1024a3ebc0078029013a465c18b88cb1f4e05f426a810d1816218a014c7d90011003e0c9800b0012460c376400b801600241a8836706c6015419886d10a7a035c5fc84fd0752232c3ba8ab1156e0e0489482a4801700c4007800900521a1437386bd00f200bc02381510192014c85f81f9098a002a023c009006200a434286e70d821afc35e836500f2043422a8a99153e1c74552402f80aa01ba014c00f009a4414004802f005201843324029806201e40c9800f009a07dc02a80470836115402d80290b52185c02e404780aa00c40048125078e01ba017c0310326003c02681f700aa00240e7833100c600bc09283c70752011c5a0402f804e002403c841908aa016c0b0932f005e0c4406f823306e5018e01880790326009c007804d220a015403180090486253c35e87e305e60554383806d08aa0ea45a99179169d01b6882815503ee01b403a830f00e63d2c28b8149017901d603e81dc80e73f6c0398369057603a479f4073815205d4273814880db07dc882820d041e04ac0fe80a901fa0da2030c1f521dd0136018800f009a16140a8404d8062002434086e70d7a1afc360805500f2043422a805b0b4a185c02640558062018c0048243129e003c03c835f06b20d741a38193004e015403680730d0201fc20c845502d64cbc5b180610b56230c07d4073a20a07dc10080bc80db00241ae83590062003c35e91e9017101560c9802700120d741ac803100c6090c4a7800f107a023418481f70d0201fc37386bd00b500c60c9918300f2064c05f80090dc61b94018800f0afe09249dd85cf21c610b401380170b5e1b44876852b0d3a1a5c26084bb20fe23fc23a8c2d044213e426b84dd0f3a03b473a4031a77a01b2007c00900f2003c0c98017004e01cc03a81b10b9a1b8c37290c10c2e02bc07f809506c60d9c2cb861702b24f3c899811b0cc211ac23980310116015204ac09500e6003c03a85cd0c2e23ec2d2806e812b003c0398075218203fc2e681b12266064c21680090dca1b8c013835d0ea23d8c059818f08163f8423784ce80eb01cc00781930012093403a835f00c22a7c55286790e2e2a8203ac0090486253c013806f0cf2031c4bf86170b520252039c00f0326005c004807300ea4d743f1807d8c2a16b203ac19300e600248c191d480e701f434c8193004e003c08d8009013206c4078807300ea02d487782d1013e063c0ba40b58b9a186437281b1004e165c334409980fa01e40c98017001e046c004935d0fc602648f480d121de02a408f8455034218442d640a986a602d40ba4099832600243f18017144101f600480a9129e064c013806305e61af437386850176198c3f180e702360cc403c807d018a0d9c0b880d501b2026417683a91682207c5a940d98012253c013806305e61f8c03a82e505be02f446681a681ab04041c380f9039103160048079023e044c7a5838700ea02f205dc00906be0e347b1811280fb1dac1b3807c8153064c013800f023600240d885cd0c32) (ReplayFast.packedGroup 6 0x4fc000804d0a5605a4298817d009600a4037808100ea106403f86ff02b6148c2518084800b004400180050b82004c90b80810051004e00882b10006001401e8053009e170410c9217009600a401080dd02ca01dc0b0807f0dfe0222002c0050005004600880030bae4d84376824f00c500461d8867f082e0ac419880e70006001402f803d002600440e6826100fa02448e281408027105c0018035044208e410091e9007e020c41e8625027202f4025860d003e186c1fd8189091601a2008c0030562001401e8417009e00442e08219242e012c0148077004203740b086ff0115004602783b1056207dc8ae88bb06b6445441e93650179001e0038002801b0054006804304aa058c0be80650a6200a2006c0030c4a0054014812f07be000c29880eb000201449b08005006600c2001c01700ce000c029800d00b601c4046802900ca03ac90b81850da216e4024810d0be200ac2748078801b000c0298017002a00a429880730002019409c805502fa06140b1804904aa00ac06d800b004606240084003800600ec00b8071005210ec085400b84560102001c0270076005c033800d011a01c4000807300ca00a401b813902fa061425780eb008e11dc36880db0036010412a80bd0026015c8388115010e002c14c83cb19ae000c18b803902de15fc86c401b802e01ac03382210036473c049400d802a00a40cb80170a6201940be816304aa01ac25d800d25920884020400d825e0054014853100ca05f40b18255192a0074005800d011d007609780150052065c24a80a3003a0092006c02f001900c6018800c800b00140064033808a0032008c0110065003e082800c801300240078240812b025c00640938022041a048c009015900060009164811f0024050402b80560032046c0ef0019022e0088574811300440ff402d805a0032042c0110395020682d800c80ff24c4006407d802242b203cc0110e7501de7e9800c80eb4d440064073800206fa038d183001901be22b800c80db00048df406ba1da0032034c01112fd019e216800c80cb00040dd406380022d52030c00113d10176008866080b700240078ef880ab003c0048e4a80a700240078cfa80a30024734404d800206da025c00f00123c32024c009001e39e2023c0091d05010e00082828083000413f403f80020a1a01cc0091d6900de0048e54804f00240c1402580123b1a011c00f00123aaa010c5410019006e0068001010203bc0df40178042002400d80171a8a352406980708043003400d801707fe017c2a0913708ee20c47e5808e8037002478f812f0035007600084d708820ee42988091208a143c30382828037006c0b980091e69006e004801500e1005e004800f1e150046013800c801f005c006c00d0012003c09f8186801f000400480350022003c06481b702fa02dc02b8083045608840108013024606fc295852702a2230444180a508a210e40b4858504c64a2c4dd863b0dfe006a008c0010012003c0648051004600740ba89c1030e078409f830b1355003e00680090002061c3df91648003000400680c90012000400780230c7603040048001001a003c0c38037004600742b3925d21724834032400f801200041d0800d00a2061c09f8037004a00e40cd801502521d9422886ad060a017c0088083033e003a01cc009000205440388237046a12ba012c009000200340c3813f00a226ac4d7819f0a861efc4d940118012000400683a113e2279c95c89da801f26fc95c89ce800f03ac2ee921680030024007839b1012000401c804f0562001c03b93bd032e0054252814500e200442578e950a6211dc3a24011804e10b400886e50155004615880fd2555001e004800f101200e415880010082005c01a800700be00f40088f0b0afe020c1249014800f0024158804f1e3e001c012403d806a03b402c8831029a407a01cc009001e010401a80011012005c01781e3007233d477c8eab00be08ac0419183035e01c421d80eb242e019c25740398012003c02080011012005c01781e300d200e475a8cb301a6009201cc009001e01040008809002e00bc0f1822b1ed200fc8c18139035e01c426b84af007205c474193c90796229a017c009002a01c402080170a62135c27c86d1005e3aac785822b085a05cc78683e721c900be004801500e214c42578477005e04bc0b98ec6805f00241dc801500e2065c24a8041045600bc09780091e6a10b4020822b032e12949de8027043643b425d81810ab24f22017c4d7208a1104070850e80032024007804100020014022802f0316166c018c009002a01c400b853102323b1c7868563279100be004800f008200044048005008a005c77c8eb5007e158c8588139035e000c04484770532038c74140058012060c013804f05620864002812f000e01c406e816520b615047e9893102c21bfc0ff4007801214c425784770fb61d14741400580120ac40278f21032e00540a280711d2e14c4992874480030024000800f008200d400b88090736017c1ff80071d56013c1588011010609f413b80048023002400788090562013c00b8139036a06bc3068e7908c2126486f40078012005c007804100020ffc67c83bb006a017c14683a1074e039c11581d9036a00bc0e180350022076c0eb86750aba0c62002c5c11f1e10fc3c140018012003c02080351012)) (q (ReplayFast.packedGroup 2 0x58400486ff0b2e0172007c0050002182c0114005801a000c01a8001001e497c01c4001801a0044002800f004e00dc2408c9524ba00040538029008e14ac06580e9034a075410b84e702de12ac25186c902f60e4c1918084801f00d41ff8059000e00a40108081001e01da008c005001a000c029805b00aa) (q (ReplayFast.packedGroup 1 0x934030400380320006001800d00020014029805b0046017c115800b00da076412a86250272012c09f8055001e001c014802101ba020403b807b0836) (ReplayFast.packedGroup 0 0x809500060004096802d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34268 : (runProg 6 (evenMask 217) (s34268,get4 s34268 0) p34268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h46 h52 h70 h80 h85 h100 h103 h108 h116 h120 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u46 (R u16 (R u6 Z686 6) 16) 46)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s34268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4834 u8 8) u120 120),Z936,Z936⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨Z2811,(R Z7136 u128 128),Z2811,Z2811⟩⟩,⟨⟨Z161,Z4262,Z161,Z161⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R (R Z5073 u14 14) u22 22),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152)⟩,⟨(R u46 Z2135 46),Z6258,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2977 121),Z7368,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z496,Z4482,Z496,Z496⟩,⟨(R u91 Z1421 91),(R Z5313 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,Z6571,Z2385,Z2385⟩,⟨Z3252,(R Z7747 u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z726 16),(R Z4680 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1565 27),(R Z5545 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2581 116),Z6797,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4866 u8 8) u100 100),Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z6028 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2861,Z7178,Z2861,Z2861⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4316 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1325,(R (R Z5099 u14 14) u22 22),Z1325,Z1325⟩,⟨(R Z2195 u44 44),Z6369,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7522,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z524 27),Z4532,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1470,Z5371,Z1470,Z1470⟩,⟨(R Z2429 u103 103),Z6617,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3274,(R Z7796 u128 128),Z3274,Z3274⟩⟩,⟨⟨Z770,Z4724,Z770,Z770⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5711 u100 100),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2639,Z6846,Z2639,Z2639⟩,Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4150 u14 14) u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R Z4903 u8 8),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1972 37),Z6152,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2928 57),Z7248,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4372,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1358,(R Z5141 u14 14),Z1358,Z1358⟩,⟨(R u108 Z2261 108),Z6513,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),(R Z7560 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4576 u100 100) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u158 158),(R Z5432 u22 22),(R (R (R Z1526 u14 14) u22 22) u158 158),(R (R (R Z1526 u14 14) u22 22) u158 158)⟩,⟨(R u108 Z2466 108),(R Z6688 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3340⟩,⟨⟨Z830,(R (R Z4757 u8 8) u14 14),Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5747 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6883 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4184 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1157 24),(R Z5008 u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2064,Z6221,Z2064,Z2064⟩,⟨(R u121 Z2945 121),Z7285,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),(R Z5191 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6537,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3180,Z7710,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R Z4634 u120 120),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨Z1543,(R (R Z5490 u22 22) u120 120),Z1543,Z1543⟩,⟨Z2558,Z6750,Z2558,Z2558⟩,Z3568⟩,⟨⟨Z910,(R (R Z4795 u8 8) u120 120),Z910,Z910⟩,⟨Z1771,(R Z5847 u120 120),Z1771,Z1771⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),Z7087,(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩,(R (R Z3992 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4052 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z947 27),(R (R Z4845 u8 8) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6000,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2824,Z7143,Z2824,Z2824⟩⟩,⟨⟨(R (R Z166 u8 8) u132 132),(R Z4276 u100 100),(R (R Z166 u8 8) u132 132),(R (R Z166 u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5086 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z6283,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),Z7375,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z501,(R Z4500 u120 120),Z501,Z501⟩,⟨(R u91 Z1425 91),(R (R Z5323 u22 22) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2398,Z6589,Z2398,Z2398⟩,⟨(R Z3260 u128 128),Z7766,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z731 16),Z4692,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1584 91),(R Z5549 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,Z6804,Z2586,Z2586⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),(R Z4884 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R u101 Z1904 101) u103 103),Z6105,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u24 Z2868 24),(R Z7187 u128 128),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4328 u22 22),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1344,(R (R Z5111 u14 14) u120 120),Z1344,Z1344⟩,⟨(R u108 Z2201 108),Z6381,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u116 Z3093 116),Z7529,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4540 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),(R Z5399 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2434 u103 103),Z6622,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3278,Z7815,Z3278,Z3278⟩⟩,⟨⟨(R Z774 u80 80),Z4732,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5715 u100 100),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u116 Z2682 116),Z6853,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4158 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R Z4907 u14 14),Z1139,Z1139⟩,⟨Z2016,Z6162,Z2016,Z2016⟩,⟨(R u121 Z2932 121),Z7255,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4388,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u27 Z1369 27),(R Z5146 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6522,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z3144 121),Z7688,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4586 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1531,(R (R Z5444 u22 22) u100 100),Z1531,Z1531⟩,⟨(R u57 Z2497 57),(R Z6707 u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3403⟩,⟨⟨(R u65 Z859 65),(R (R Z4761 u8 8) u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7048,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3882⟩⟩,⟨⟨⟨Z113,Z4208,Z113,Z113⟩,⟨Z1193,(R (R Z5017 u100 100) u120 120),Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z6225,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R Z7292 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z462,Z4440,Z462,Z462⟩,⟨(R u91 Z1392 91),(R Z5198 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z6550,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u128 128),(R Z7726 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z666,Z4646,Z666,Z666⟩,⟨Z1547,(R (R Z5504 u22 22) u120 120),Z1547,Z1547⟩,⟨(R Z2563 u52 52),Z6761,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3577⟩,⟨⟨Z920,(R (R Z4802 u8 8) u22 22),Z920,Z920⟩,⟨(R Z1786 u163 163),Z5851,(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨Z2784,Z7118,Z2784,Z2784⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),Z4078,(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨(R u91 Z970 91),(R (R Z4855 u8 8) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z6017,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2843,Z7150,Z2843,Z2843⟩⟩,⟨⟨Z179,(R Z4298 u120 120),Z179,Z179⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5090 u14 14) u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),(R Z6290 u128 128),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7391 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z507,(R Z4516 u100 100),Z507,Z507⟩,⟨(R u91 Z1429 91),Z5333,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2404 u175 175),Z6594,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3266,Z7773,Z3266,Z3266⟩⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨(R u91 Z1591 91),(R Z5604 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z6834,Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4132 u14 14) u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z4888 u8 8),Z1018,Z1018⟩,⟨(R (R Z1957 u70 70) u110 110),Z6130,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R u24 Z2875 24),(R Z7214 u128 128),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z334,(R (R Z4354 u22 22) u120 120),Z334,Z334⟩,⟨Z1350,(R Z5116 u14 14),Z1350,Z1350⟩,⟨Z2209,(R Z6398 u128 128),Z2209,Z2209⟩,⟨(R u57 Z3110 57),Z7536,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4548,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,(R Z5413 u120 120),Z1500,Z1500⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z6626 u128 128),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3282,(R Z7847 u128 128),Z3282,Z3282⟩⟩,⟨⟨(R u16 Z784 16),(R Z4740 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5728 u120 120),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6860,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z4917 u14 14) u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6177,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2937 121),Z7262,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4406 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1379 91),(R (R Z5156 u14 14) u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6526,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3158,Z7695,Z3158,Z3158⟩⟩,⟨⟨(R u108 Z607 108),Z4602,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1535,(R (R Z5460 u22 22) u120 120),Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z6734,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3437⟩,⟨⟨Z885,(R (R Z4766 u8 8) u14 14),Z885,Z885⟩,⟨(R (R Z1737 u38 38) u162 162),(R Z5772 u100 100),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,⟨(R u101 Z2734 101),Z7058,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5040,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z6230 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),Z7353,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z480 u14 14) u138 138),Z4452,(R (R Z480 u14 14) u138 138),(R (R Z480 u14 14) u138 138)⟩,⟨(R u27 Z1396 27),Z5224,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2335 46),Z6560,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7733,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z703,(R Z4660 u120 120),Z703,Z703⟩,⟨Z1551,(R Z5508 u22 22),Z1551,Z1551⟩,⟨(R u116 Z2568 116),Z6769,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3591⟩,⟨⟨Z927,(R (R Z4810 u8 8) u22 22),Z927,Z927⟩,⟨(R Z1791 u163 163),(R Z5871 u120 120),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R Z2800 u120 120),Z7125,(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4106 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R Z4859 u8 8) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z6022,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7166 u128 128),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z191 u100 100),Z4306,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1307,(R (R Z5095 u14 14) u22 22),Z1307,Z1307⟩,⟨Z2188,Z6364,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7514,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z511,Z4524,Z511,Z511⟩,⟨Z1451,Z5366,Z1451,Z1451⟩,⟨Z2414,Z6609,Z2414,Z2414⟩,⟨Z3270,Z7789,Z3270,Z3270⟩⟩,⟨⟨Z764,(R Z4716 u120 120),Z764,Z764⟩,⟨(R u91 Z1598 91),(R (R Z5668 u100 100) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),Z6839,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),(R (R Z4899 u8 8) u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1962 37),Z6138,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2917 57),Z7243,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4362 u22 22),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1354,(R (R Z5134 u14 14) u120 120),Z1354,Z1354⟩,⟨(R u108 Z2253 108),Z6501,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3118 57),Z7543,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z565,(R Z4560 u100 100),Z565,Z565⟩,⟨Z1513,(R Z5420 u22 22),Z1513,Z1513⟩,⟨(R u46 Z2449 46),Z6682,(R u46 Z2449 46),(R u46 Z2449 46)⟩,(R Z3289 u192 192)⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R Z4752 u8 8) u14 14),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4176 u14 14) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R Z4956 u22 22) u100 100),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R (R Z2059 u100 100) u103 103),Z6202,(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩,⟨(R u121 Z2941 121),Z7269,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4414,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),(R (R Z5187 u14 14) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6532 u128 128),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u46 Z3172 46),Z7702,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z634,Z4612,Z634,Z634⟩,⟨Z1539,(R (R Z5466 u22 22) u100 100),Z1539,Z1539⟩,⟨Z2541,Z6743,Z2541,Z2541⟩,Z3509⟩,⟨⟨(R (R Z905 u22 22) u146 146),(R (R Z4780 u8 8) u120 120),(R (R Z905 u22 22) u146 146),(R (R Z905 u22 22) u146 146)⟩,⟨(R Z1761 u100 100),(R (R Z5785 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2754,Z7066,Z2754,Z2754⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1208 24),Z5054,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u46 Z2122 46),Z6249,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2973 121),(R Z7361 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z486,Z4464,Z486,Z486⟩,⟨(R u27 Z1400 27),(R Z5270 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),(R Z6567 u128 128),(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174)⟩,⟨Z3234,(R Z7740 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4668,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u27 Z1558 27),Z5533,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,Z6776,Z2577,Z2577⟩,Z3656⟩,⟨⟨Z932,(R Z4815 u8 8),Z932,Z932⟩,⟨(R Z1815 u100 100),Z5965,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2805 u120 120),Z7129,(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R (R Z4036 u8 8) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4046 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z938 27),(R Z4836 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1831,Z5997,Z1831,Z1831⟩,⟨Z2813,Z7137,Z2813,Z2813⟩⟩,⟨⟨(R (R Z162 u8 8) u132 132),Z4264,(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),(R Z5074 u14 14),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152)⟩,⟨(R u46 Z2136 46),Z6261,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2978 121),(R Z7369 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z497,Z4484,Z497,Z497⟩,⟨(R u91 Z1422 91),(R Z5316 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2386,Z6572,Z2386,Z2386⟩,⟨Z3257,Z7760,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z727 16),Z4684,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1566 27),(R Z5546 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2582 116),Z6798,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R Z4869 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1901 101),Z6101,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2862,Z7180,Z2862,Z2862⟩⟩,⟨⟨Z300,(R Z4320 u22 22),Z300,Z300⟩,⟨Z1329,(R (R Z5100 u14 14) u22 22),Z1329,Z1329⟩,⟨(R u108 Z2197 108),Z6370,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z3074 u52 52),Z7523,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z4534,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,Z5372,Z1476,Z1476⟩,⟨(R Z2430 u103 103),Z6618,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3275,Z7809,Z3275,Z3275⟩⟩,⟨⟨(R Z771 u80 80),Z4726,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u24 Z1621 24),(R Z5712 u100 100),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2646,(R Z6847 u128 128),Z2646,Z2646⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4152 u14 14) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R Z4904 u14 14),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1973 37),Z6158,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),Z7249,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4378,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u27 Z1362 27),(R Z5142 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2262 108),Z6514,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),Z7564,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4578 u100 100),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1527,(R (R Z5433 u22 22) u100 100),Z1527,Z1527⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z6702,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z4758 u8 8) u14 14) u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5748 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),Z7037,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4186 u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),Z5010,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2067 57),Z6222,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R Z7286 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),(R Z4432 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R Z5192 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z6538,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,(R Z7711 u128 128),Z3193,Z3193⟩⟩,⟨⟨Z647,(R Z4636 u120 120),Z647,Z647⟩,⟨Z1544,(R Z5491 u22 22),Z1544,Z1544⟩,⟨Z2560,Z6755,Z2560,Z2560⟩,Z3570⟩,⟨⟨Z911,(R Z4797 u8 8),Z911,Z911⟩,⟨Z1773,(R Z5848 u120 120),Z1773,Z1773⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),Z7090,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),(R Z4847 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6009,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2827 u183 183),(R Z7144 u128 128),(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R (R Z167 u8 8) u132 132),Z4280,(R (R Z167 u8 8) u132 132),(R (R Z167 u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5087 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z6285,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2982 121),(R Z7376 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z502,Z4506,Z502,Z502⟩,⟨(R u91 Z1426 91),(R Z5325 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2400,Z6590,Z2400,Z2400⟩,⟨(R Z3262 u128 128),(R Z7767 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4696 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1585 91),(R Z5550 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,(R Z6805 u128 128),Z2587,Z2587⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),(R (R Z4885 u8 8) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1932 101),Z6106,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u24 Z2869 24),Z7207,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R Z4332 u22 22) u100 100),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1345,(R Z5113 u14 14),Z1345,Z1345⟩,⟨(R u108 Z2203 108),Z6390,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3094 108),(R Z7530 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z546 91),Z4542,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),Z5400,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,Z6623,Z2435,Z2435⟩,⟨Z3279,(R Z7816 u128 128),Z3279,Z3279⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4733 u8 8) u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5716 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u116 Z2688 116),Z6854,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4160 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4910 u14 14),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2028,(R Z6166 u128 128),Z2028,Z2028⟩,⟨(R u121 Z2933 121),(R Z7256 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z406,Z4392,Z406,Z406⟩,⟨(R u27 Z1371 27),(R Z5147 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6523,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z3149 121),Z7689,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4588 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1532,(R Z5452 u22 22),Z1532,Z1532⟩,⟨(R u57 Z2499 57),(R Z6708 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3408⟩,⟨⟨(R u65 Z866 65),(R (R Z4762 u8 8) u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z5752,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7050,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,(R Z5025 u120 120),Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z6226,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7312,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z463,Z4444,Z463,Z463⟩,⟨(R u91 Z1393 91),Z5201,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z6557,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7730,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z668,Z4648,Z668,Z668⟩,⟨Z1548,(R (R Z5505 u22 22) u120 120),Z1548,Z1548⟩,⟨(R Z2564 u52 52),Z6762,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3578⟩,⟨⟨Z922,(R (R (R Z4803 u8 8) u22 22) u100 100),Z922,Z922⟩,⟨(R Z1787 u163 163),Z5852,(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨Z2788,Z7119,Z2788,Z2788⟩,(R (R Z4012 u8 8) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R Z4856 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z6018,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,(R Z7151 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z184,(R Z4300 u120 120),Z184,Z184⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5091 u14 14) u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2168 u110 110),(R Z6292 u128 128),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7395,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z508,Z4518,Z508,Z508⟩,⟨(R u91 Z1430 91),(R Z5363 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2406 u175 175),(R Z6598 u128 128),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3267,Z7774,Z3267,Z3267⟩⟩,⟨⟨Z750,(R Z4710 u120 120),Z750,Z750⟩,⟨(R u91 Z1592 91),(R (R Z5613 u100 100) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z6836,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R Z4134 u14 14),Z35,Z35⟩,⟨(R u116 Z1019 116),(R (R Z4890 u8 8) u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1959 37),Z6133,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u24 Z2879 24),Z7238,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z343,(R (R Z4356 u22 22) u120 120),Z343,Z343⟩,⟨Z1351,(R (R Z5123 u14 14) u120 120),Z1351,Z1351⟩,⟨Z2222,(R Z6399 u128 128),Z2222,Z2222⟩,⟨(R u57 Z3111 57),Z7537,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4550,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R Z5414 u120 120),Z1501,Z1501⟩,⟨Z2443,(R Z6628 u128 128),Z2443,Z2443⟩,⟨Z3283,(R Z7848 u128 128),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z787 16),(R Z4744 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5732,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6861,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4927 u100 100),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),Z6194,(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2938 121),Z7263,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4408 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1380 91),(R (R Z5161 u14 14) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6529 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u46 Z3161 46),(R Z7696 u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u108 Z611 108),Z4604,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1536,(R Z5461 u22 22),Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z6738,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3439⟩,⟨⟨Z892,(R (R Z4767 u8 8) u14 14),Z892,Z892⟩,⟨Z1755,(R (R Z5779 u100 100) u120 120),Z1755,Z1755⟩,⟨(R u101 Z2738 101),Z7060,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z3978 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4236,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5051 u120 120),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R Z6231 u128 128),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),Z7354,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z481 u14 14) u138 138),(R Z4454 u120 120),(R (R Z481 u14 14) u138 138),(R (R Z481 u14 14) u138 138)⟩,⟨(R u27 Z1397 27),(R Z5231 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2341 46),Z6562,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4662,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1552,(R Z5511 u100 100),Z1552,Z1552⟩,⟨(R u116 Z2570 116),Z6770,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3596⟩,⟨⟨Z928,(R (R Z4811 u8 8) u22 22),Z928,Z928⟩,⟨(R (R Z1812 u100 100) u103 103),Z5872,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2801 u120 120),Z7126,(R Z2801 u120 120),(R Z2801 u120 120)⟩,(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R Z4861 u8 8) u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),(R Z6025 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7170,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z192 u100 100),Z4308,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1318,(R (R Z5096 u14 14) u22 22),Z1318,Z1318⟩,⟨(R Z2191 u44 44),Z6365,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7517,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R u21 Z1455 21),Z5367,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z6610,Z2418,Z2418⟩,⟨Z3271,(R Z7790 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z765,(R Z4718 u120 120),Z765,Z765⟩,⟨Z1606,(R Z5708 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2626 116),Z6840,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4142 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1031 116),(R (R Z4900 u8 8) u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1969 37),Z6139,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2918 57),Z7245,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4364 u22 22),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1355,(R Z5136 u14 14),Z1355,Z1355⟩,⟨(R u108 Z2255 108),Z6502,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3123 57),Z7544,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4564 u100 100),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u158 158),(R (R Z5421 u22 22) u100 100),(R (R (R Z1521 u14 14) u22 22) u158 158),(R (R (R Z1521 u14 14) u22 22) u158 158)⟩,⟨(R u46 (R u16 Z2450 16) 46),Z6683,(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,Z3331⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R (R (R Z4753 u8 8) u14 14) u22 22),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),(R Z6877 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4178 u14 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z4962 u22 22) u120 120),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R (R Z2060 u100 100) u103 103) u120 120),Z6203,(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R (R Z2060 u100 100) u103 103) u120 120)⟩,⟨(R u121 Z2942 121),Z7270,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4416,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),(R (R Z5188 u14 14) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6533,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3174 46),(R Z7704 u128 128),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),Z4616,(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨Z1540,(R (R (R Z5469 u22 22) u100 100) u120 120),Z1540,Z1540⟩,⟨Z2547,Z6745,Z2547,Z2547⟩,Z3512⟩,⟨⟨(R (R Z906 u22 22) u146 146),(R (R Z4784 u8 8) u22 22),(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,⟨(R Z1762 u100 100),(R Z5786 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2755,(R Z7067 u128 128),Z2755,Z2755⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1210 24),(R (R Z5058 u14 14) u22 22),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u46 Z2124 46),Z6250,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2974 121),Z7362,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z488,Z4468,Z488,Z488⟩,⟨(R u27 Z1402 27),(R (R Z5273 u100 100) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),(R Z6568 u128 128),(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174)⟩,⟨Z3236,Z7743,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z4670,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u27 Z1559 27),Z5539,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2578 116),Z6777,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3658⟩,⟨⟨Z933,(R (R Z4822 u8 8) u120 120),Z933,Z933⟩,⟨(R Z1817 u103 103),Z5973,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,Z7132,Z2806,Z2806⟩,(R Z4038 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4048 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R Z4838 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5998,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2815,Z7140,Z2815,Z2815⟩⟩,⟨⟨(R (R Z163 u8 8) u132 132),Z4270,(R (R Z163 u8 8) u132 132),(R (R Z163 u8 8) u132 132)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u152 152),(R Z5077 u14 14),(R (R u24 (R Z1226 u8 8) 24) u152 152),(R (R u24 (R Z1226 u8 8) 24) u152 152)⟩,⟨Z2137,Z6281,Z2137,Z2137⟩,⟨(R u121 Z2979 121),Z7372,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z498,Z4496,Z498,Z498⟩,⟨(R u91 Z1423 91),(R (R Z5317 u22 22) u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z6581,Z2392,Z2392⟩,⟨(R Z3258 u128 128),Z7761,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z728 16),Z4688,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1571 27),(R (R Z5547 u100 100) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2583 116),Z6801,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R Z4876 u8 8),Z992,Z992⟩,⟨(R u101 Z1902 101),Z6102,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u24 Z2863 24),Z7183,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z4324 u22 22),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨Z1330,(R (R Z5101 u14 14) u22 22),Z1330,Z1330⟩,⟨(R u108 Z2198 108),Z6371,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7526,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z534 u139 139),Z4536,(R Z534 u139 139),(R Z534 u139 139)⟩,⟨Z1483,(R Z5375 u100 100),Z1483,Z1483⟩,⟨(R Z2432 u103 103),Z6619,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3276,Z7810,Z3276,Z3276⟩⟩,⟨⟨(R Z772 u80 80),Z4728,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1622 16),(R (R Z5713 u100 100) u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u116 Z2675 116),Z6848,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R Z4905 u14 14),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1974 37),Z6160,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),Z7252,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4380,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u27 Z1367 27),(R (R Z5144 u14 14) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2265 108),Z6516,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),(R Z7565 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4580 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1528,(R Z5441 u22 22),Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R Z6705 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3343⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4759 u8 8) u14 14),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5749 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),Z7043,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4188 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z5011,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2074 57),Z6223,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,Z4434,Z455,Z455⟩,⟨(R u91 Z1390 91),Z5194,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z6539,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,Z7724,Z3202,Z3202⟩⟩,⟨⟨Z660,Z4642,Z660,Z660⟩,⟨Z1545,(R Z5493 u22 22),Z1545,Z1545⟩,⟨Z2561,Z6756,Z2561,Z2561⟩,Z3572⟩,⟨⟨Z914,(R (R Z4799 u8 8) u22 22),Z914,Z914⟩,⟨Z1774,(R Z5849 u120 120),Z1774,Z1774⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),Z7092,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4062 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),(R (R Z4849 u8 8) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1878 37),Z6010,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2829 u183 183),Z7147,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨Z173,Z4286,Z173,Z173⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5088 u14 14) u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),Z6286,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2998,Z7389,Z2998,Z2998⟩⟩,⟨⟨Z504,Z4512,Z504,Z504⟩,⟨(R u91 Z1427 91),(R Z5326 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6591,Z2401,Z2401⟩,⟨Z3263,(R Z7768 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z733 16),Z4704,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),(R Z5568 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2592,Z6830,Z2592,Z2592⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4130 u14 14) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1006 24),(R Z4886 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1934 101),Z6113,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2873,Z7212,Z2873,Z2873⟩⟩,⟨⟨Z331,(R Z4342 u22 22),Z331,Z331⟩,⟨Z1347,(R Z5114 u14 14),Z1347,Z1347⟩,⟨(R u108 Z2205 108),Z6393,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7531,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4544,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),Z5401,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 Z2437 46),Z6624,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3280,(R Z7817 u128 128),Z3280,Z3280⟩⟩,⟨⟨Z776,(R Z4735 u8 8),Z776,Z776⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5721 u120 120),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R Z6855 u128 128),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4164 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R Z4911 u14 14) u100 100),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z6167 u128 128),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2934 121),Z7257,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1377 27),(R (R Z5150 u14 14) u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2272 108),Z6524,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3150 121),Z7692,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z605,Z4592,Z605,Z605⟩,⟨Z1533,(R (R Z5454 u22 22) u100 100),Z1533,Z1533⟩,⟨(R Z2511 u177 177),(R Z6710 u128 128),(R Z2511 u177 177),(R Z2511 u177 177)⟩,Z3432⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4764 u8 8) u14 14) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1734 u38 38) u162 162),(R (R Z5770 u100 100) u120 120),(R (R Z1734 u38 38) u162 162),(R (R Z1734 u38 38) u162 162)⟩,⟨(R u101 Z2729 101),Z7051,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5038 u120 120),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6227,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R Z7319 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z469,Z4448,Z469,Z469⟩,⟨Z1394,(R Z5204 u120 120),Z1394,Z1394⟩,⟨(R Z2325 u110 110),Z6558,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7731 u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z669,Z4652,Z669,Z669⟩,⟨Z1549,(R Z5506 u22 22),Z1549,Z1549⟩,⟨(R Z2565 u52 52),(R Z6763 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3579⟩,⟨⟨Z924,(R (R Z4806 u8 8) u22 22),Z924,Z924⟩,⟨(R Z1788 u163 163),(R Z5869 u120 120),(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨Z2797,Z7120,Z2797,Z2797⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z973 91),(R Z4857 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6019,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2850,Z7164,Z2850,Z2850⟩⟩,⟨⟨(R Z189 u100 100),Z4302,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z5092 u14 14) u22 22) u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z6357,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7396 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z509,Z4520,Z509,Z509⟩,⟨Z1446,Z5364,Z1446,Z1446⟩,⟨(R Z2408 u175 175),(R Z6599 u128 128),(R Z2408 u175 175),(R Z2408 u175 175)⟩,⟨Z3268,(R Z7775 u128 128),Z3268,Z3268⟩⟩,⟨⟨Z761,(R Z4712 u120 120),Z761,Z761⟩,⟨(R u91 Z1596 91),(R Z5653 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2619 u52 52),Z6837,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4136 u14 14),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u116 Z1025 116),(R (R Z4894 u8 8) u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1960 37),Z6134,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2880 u52 52),Z7239,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z347,(R Z4358 u22 22),Z347,Z347⟩,⟨Z1352,(R Z5125 u14 14),Z1352,Z1352⟩,⟨(R u108 Z2250 108),(R Z6400 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3112 57),(R Z7538 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4552,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,Z5415,Z1504,Z1504⟩,⟨(R u16 Z2444 16),Z6678,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3284,(R Z7852 u128 128),Z3284,Z3284⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4747 u8 8) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5734 u120 120),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z6862 u128 128),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4172 u14 14),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1148,(R Z4937 u22 22),Z1148,Z1148⟩,⟨Z2052,Z6199,Z2052,Z2052⟩,⟨(R u121 Z2939 121),(R Z7264 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4410,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1381 91),(R (R Z5174 u14 14) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R Z6530 u128 128),Z2276,Z2276⟩,⟨(R u46 Z3166 46),Z7697,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4606 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1537,(R Z5462 u22 22),Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6739,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3463⟩,⟨⟨Z898,(R (R Z4769 u8 8) u22 22),Z898,Z898⟩,⟨(R Z1759 u100 100),(R (R Z5783 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 Z2740 101),Z7063,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z3979 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4238 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R Z5052 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2112,(R Z6232 u128 128),Z2112,Z2112⟩,⟨(R u57 Z2955 57),Z7357,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z484 u14 14) u138 138),(R Z4456 u120 120),(R (R Z484 u14 14) u138 138),(R (R Z484 u14 14) u138 138)⟩,⟨(R u27 Z1398 27),(R Z5258 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u174 174),(R Z6565 u128 128),(R (R u46 (R Z2350 u38 38) 46) u174 174),(R (R u46 (R Z2350 u38 38) 46) u174 174)⟩,⟨Z3219,Z7738,Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z4664,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1553,(R Z5522 u100 100),Z1553,Z1553⟩,⟨(R u116 Z2571 116),Z6771,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3620⟩,⟨⟨Z930,(R (R Z4812 u8 8) u22 22),Z930,Z930⟩,⟨(R (R Z1813 u100 100) u103 103),Z5957,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2802 u120 120),(R Z7127 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩,(R (R Z4034 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),(R (R Z4862 u8 8) u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),(R Z6026 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7171 u128 128),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z193 u100 100),Z4310,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1321,(R (R Z5097 u14 14) u22 22),Z1321,Z1321⟩,⟨(R Z2193 u44 44),Z6366,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7519,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4528,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1461 21),(R Z5369 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2424,Z6611,Z2424,Z2424⟩,⟨Z3272,Z7794,Z3272,Z3272⟩⟩,⟨⟨Z766,(R Z4720 u120 120),Z766,Z766⟩,⟨(R u24 Z1608 24),(R Z5709 u100 100),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u116 Z2627 116),Z6843,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4146 u14 14),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u116 Z1035 116),(R Z4901 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1970 37),Z6140,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2925 57),Z7246,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4366 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,(R (R Z5138 u14 14) u100 100),Z1356,Z1356⟩,⟨(R u108 Z2256 108),Z6503,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R Z7545 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4568 u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u158 158),(R (R Z5427 u22 22) u120 120),(R (R (R Z1524 u14 14) u22 22) u158 158),(R (R (R Z1524 u14 14) u22 22) u158 158)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z6686 u128 128),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3337⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u144 144),(R (R Z4754 u8 8) u14 14),(R (R u16 (R Z802 u8 8) 16) u144 144),(R (R u16 (R Z802 u8 8) 16) u144 144)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5739 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2706 37),Z6881,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4180 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4969 u100 100),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z2061 u103 103) u120 120),Z6204,(R (R Z2061 u103 103) u120 120),(R (R Z2061 u103 103) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7271 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),(R (R Z5189 u14 14) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6534,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u46 Z3175 46),Z7707,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),Z4618,(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨Z1541,(R (R Z5472 u22 22) u100 100),Z1541,Z1541⟩,⟨Z2548,Z6746,Z2548,Z2548⟩,Z3563⟩,⟨⟨(R (R Z908 u22 22) u146 146),(R Z4788 u8 8),(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,⟨Z1763,(R Z5787 u100 100),Z1763,Z1763⟩,⟨Z2758,Z7085,Z2758,Z2758⟩,(R (R Z3990 u8 8) u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4256 u22 22),Z141,Z141⟩,⟨(R u24 Z1219 24),(R Z5062 u14 14),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2126,Z6254,Z2126,Z2126⟩,⟨(R u121 Z2975 121),Z7365,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨(R u27 Z1403 27),(R Z5288 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),Z6569,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174)⟩,⟨Z3237,Z7745,Z3237,Z3237⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u27 Z1560 27),Z5540,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2579 116),(R Z6778 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3707⟩,⟨⟨Z934,(R Z4826 u8 8),Z934,Z934⟩,⟨Z1819,Z5990,Z1819,Z1819⟩,⟨Z2807,Z7134,Z2807,Z2807⟩,(R Z4040 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4050 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R Z4842 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5999,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2821,Z7142,Z2821,Z2821⟩⟩,⟨⟨(R (R Z164 u8 8) u132 132),Z4272,(R (R Z164 u8 8) u132 132),(R (R Z164 u8 8) u132 132)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R (R Z5084 u14 14) u120 120),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152)⟩,⟨(R Z2141 u44 44),Z6282,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2980 121),Z7374,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z500,(R Z4498 u120 120),Z500,Z500⟩,⟨(R u91 Z1424 91),(R Z5320 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2394,Z6582,Z2394,Z2394⟩,⟨(R Z3259 u128 128),(R Z7762 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4690,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1580 91),(R Z5548 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z6803,Z2584,Z2584⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z995 24),(R Z4883 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1903 101),Z6104,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2867,Z7186,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4326 u22 22),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1331,(R Z5104 u14 14),Z1331,Z1331⟩,⟨(R u108 Z2200 108),Z6372,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7528,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4538 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1489,(R (R Z5378 u100 100) u120 120),Z1489,Z1489⟩,⟨(R Z2433 u103 103),Z6620,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3277,(R Z7811 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R Z773 u80 80),Z4730,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5714 u100 100),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u116 Z2677 116),Z6851,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R Z4906 u14 14) u22 22),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,⟨Z2011,Z6161,Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z7254,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4384 u100 100),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u27 Z1368 27),(R Z5145 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2268 108),Z6521,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R Z7566 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z593,(R Z4584 u100 100),Z593,Z593⟩,⟨Z1530,(R Z5443 u22 22),Z1530,Z1530⟩,⟨(R u57 Z2493 57),(R Z6706 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3349⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4760 u8 8) u14 14),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5750,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7045,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4204,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1164 21),(R Z5014 u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2086 u169 169),Z6224,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u57 Z2948 57),(R Z7291 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u91 Z1391 91),Z5197,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z6540,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7725,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z665,Z4644,Z665,Z665⟩,⟨Z1546,(R (R Z5503 u22 22) u120 120),Z1546,Z1546⟩,⟨(R Z2562 u52 52),Z6759,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3574⟩,⟨⟨Z916,(R (R Z4800 u8 8) u22 22),Z916,Z916⟩,⟨Z1775,Z5850,Z1775,Z1775⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),(R Z7094 u128 128),(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4072,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),(R Z4852 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z6011,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2830 u183 183),Z7149,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨Z178,Z4288,Z178,Z178⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5089 u14 14) u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),Z6288,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7390,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z506,(R Z4514 u100 100),Z506,Z506⟩,⟨(R u91 Z1428 91),(R Z5330 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2403 u175 175),Z6592,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3265,Z7771,Z3265,Z3265⟩⟩,⟨⟨(R u16 Z734 16),Z4706,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1590 91),(R Z5598 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6831,Z2594,Z2594⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4131 u14 14) u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1013 u52 52),(R Z4887 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1937 101),Z6125,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u24 Z2874 24),Z7213,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z332,(R Z4344 u22 22),Z332,Z332⟩,⟨Z1349,(R Z5115 u14 14),Z1349,Z1349⟩,⟨Z2207,Z6394,Z2207,Z2207⟩,⟨(R u57 Z3106 57),Z7534,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4546,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R Z5412 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 Z2438 46),(R Z6625 u128 128),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3281,Z7846,Z3281,Z3281⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4736 u8 8) u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5724,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6858,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4914 u14 14),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),(R Z6168 u128 128),(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2935 121),Z7260,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4404,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1378 91),(R (R (R Z5153 u14 14) u100 100) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6525,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3155,Z7694,Z3155,Z3155⟩⟩,⟨⟨(R u108 Z606 108),Z4596,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1534,(R Z5457 u22 22),Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6732,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩,⟨⟨Z883,(R (R Z4765 u8 8) u14 14),Z883,Z883⟩,⟨(R (R Z1735 u38 38) u162 162),(R Z5771 u100 100),(R (R Z1735 u38 38) u162 162),(R (R Z1735 u38 38) u162 162)⟩,⟨(R u101 Z2732 101),(R Z7052 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4222,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5039,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6228,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),Z7345,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨(R u27 Z1395 27),(R (R Z5212 u22 22) u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2332 46),Z6559,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R Z3209 u110 110),(R Z7732 u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z670,(R Z4658 u120 120),Z670,Z670⟩,⟨Z1550,(R Z5507 u22 22),Z1550,Z1550⟩,⟨(R Z2567 u52 52),Z6765,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3589⟩,⟨⟨Z926,(R (R (R Z4809 u8 8) u22 22) u120 120),Z926,Z926⟩,⟨(R Z1789 u163 163),(R Z5870 u120 120),(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨Z2799,Z7123,Z2799,Z2799⟩,(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),(R Z4858 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z6020,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7165,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4304,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5093 u14 14) u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z6362,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7397 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z510,Z4522,Z510,Z510⟩,⟨Z1447,Z5365,Z1447,Z1447⟩,⟨Z2411,(R Z6600 u128 128),Z2411,Z2411⟩,⟨Z3269,Z7788,Z3269,Z3269⟩⟩,⟨⟨Z763,(R Z4714 u120 120),Z763,Z763⟩,⟨(R u91 Z1597 91),(R Z5659 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2621 116),(R Z6838 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R (R Z4898 u8 8) u120 120),Z1029,Z1029⟩,⟨(R u37 Z1961 37),Z6137,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2916 57),Z7240,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4360 u22 22),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,(R Z5127 u14 14),Z1353,Z1353⟩,⟨(R u108 Z2252 108),Z6494,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3116 57),Z7541,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z560,(R Z4556 u100 100),Z560,Z560⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨(R u16 Z2445 16),Z6680,(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R Z3288 u192 192)⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R Z4751 u8 8) u14 14),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144)⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6875,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4174 u14 14) u120 120),Z88,Z88⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4955 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R (R (R Z2058 u100 100) u103 103) u120 120),Z6201,(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R (R Z2058 u100 100) u103 103) u120 120)⟩,⟨(R u121 Z2940 121),Z7267,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z429,Z4412,Z429,Z429⟩,⟨(R u91 Z1382 91),(R Z5175 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6531 u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u46 Z3170 46),Z7700,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z618,(R Z4608 u120 120),Z618,Z618⟩,⟨Z1538,(R Z5463 u22 22),Z1538,Z1538⟩,⟨Z2537,Z6740,Z2537,Z2537⟩,Z3508⟩,⟨⟨(R (R Z904 u22 22) u146 146),(R Z4777 u8 8),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,⟨(R Z1760 u100 100),(R (R Z5784 u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2753,Z7065,Z2753,Z2753⟩,(R (R Z3980 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4240 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1206 24),(R Z5053 u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2117,Z6237,Z2117,Z2117⟩,⟨(R u57 Z2956 57),Z7359,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z485 u14 14) u138 138),Z4462,(R (R Z485 u14 14) u138 138),(R (R Z485 u14 14) u138 138)⟩,⟨(R u27 Z1399 27),(R Z5264 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),(R Z6566 u128 128),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174)⟩,⟨Z3233,Z7739,Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z4666,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u27 Z1554 27),(R Z5532 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2573,Z6774,Z2573,Z2573⟩,Z3652⟩,⟨⟨Z931,(R Z4813 u8 8),Z931,Z931⟩,⟨(R (R Z1814 u100 100) u103 103),Z5958,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2803 u120 120),Z7128,(R Z2803 u120 120),(R Z2803 u120 120)⟩,(R (R Z4035 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R (R Z4864 u8 8) u100 100) u120 120),Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6027 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2858 u103 103),(R Z7172 u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4312,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1324,(R (R (R Z5098 u14 14) u22 22) u120 120),Z1324,Z1324⟩,⟨(R Z2194 u44 44),Z6368,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,(R Z7521 u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4530,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1467 21),Z5370,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2427,Z6612,Z2427,Z2427⟩,⟨Z3273,(R Z7795 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z768,Z4722,Z768,Z768⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5710 u100 100),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u116 Z2630 116),Z6845,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4148 u14 14),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1036 u88 88),(R Z4902 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1971 37),Z6150,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2926 57),(R Z7247 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z386,(R Z4368 u22 22),Z386,Z386⟩,⟨Z1357,(R Z5139 u14 14),Z1357,Z1357⟩,⟨(R u108 Z2259 108),Z6504,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),Z7559,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4572 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u158 158),(R Z5431 u22 22),(R (R (R Z1525 u14 14) u22 22) u158 158),(R (R (R Z1525 u14 14) u22 22) u158 158)⟩,⟨(R u16 Z2455 16),(R Z6687 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3339⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R Z4755 u8 8) u14 14),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5743 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2708 37),(R Z6882 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4182 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),(R Z5002 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2062 u100 100) u103 103) u120 120),Z6214,(R (R (R Z2062 u100 100) u103 103) u120 120),(R (R (R Z2062 u100 100) u103 103) u120 120)⟩,⟨(R u121 Z2944 121),Z7284,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4426,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R Z5190 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2287 37),Z6535,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u46 Z3178 46),Z7709,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),Z4620,(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨Z1542,(R (R Z5477 u22 22) u120 120),Z1542,Z1542⟩,⟨Z2551,(R Z6747 u128 128),Z2551,Z2551⟩,Z3564⟩,⟨⟨(R (R Z909 u22 22) u146 146),(R Z4792 u8 8),(R (R Z909 u22 22) u146 146),(R (R Z909 u22 22) u146 146)⟩,⟨Z1765,(R Z5788 u100 100),Z1765,Z1765⟩,⟨Z2764,Z7086,Z2764,Z2764⟩,(R (R Z3991 u8 8) u22 22)⟩⟩,⟨⟨⟨Z149,Z4260,Z149,Z149⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R Z5066 u14 14),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,⟨(R u46 Z2134 46),Z6257,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2976 121),Z7367,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z492,(R Z4476 u100 100),Z492,Z492⟩,⟨(R u27 Z1404 27),(R Z5294 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6570,Z2382,Z2382⟩,⟨Z3251,Z7746,Z3251,Z3251⟩⟩,⟨⟨(R u16 Z725 16),(R Z4678 u120 120),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1564 27),(R Z5544 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2580 116),Z6796,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3708⟩,⟨⟨Z935,(R Z4827 u8 8),Z935,Z935⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨Z2808,Z7135,Z2808,Z2808⟩,(R Z4042 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34268 ok34268)
