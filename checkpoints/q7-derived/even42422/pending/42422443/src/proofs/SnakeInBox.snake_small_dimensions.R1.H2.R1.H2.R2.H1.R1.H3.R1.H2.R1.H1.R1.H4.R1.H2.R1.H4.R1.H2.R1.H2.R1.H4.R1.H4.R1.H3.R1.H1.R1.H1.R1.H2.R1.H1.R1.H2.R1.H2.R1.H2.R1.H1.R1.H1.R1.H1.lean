import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 123156845821996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 11812274184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007715) (lf 122052099571782) (lf 1007715) (lf 1007715))) (node (node (lf 900812294652502150) (lf 10469531676) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 8855446067257749012544) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416725) (lf 999876089399001100) (lf 16443416725) (lf 16443416725)) (lf 16980599003)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 135799618797588) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 107762072190996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926621089889)) (node (node (lf 103364630315148) (lf 1117002671837872200) (lf 103364630315148) (lf 103364630315148)) (node (lf 139100905906333) (lf 122057803939910) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 1062957271447273508) (lf 16846266603) (lf 16846266603)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 1333096278779019272) (lf 109964048269376) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 40136939708425) (lf 129751499767816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 15838576720) (lf 1859795) (lf 1859795))) (node (node (lf 1215997190170861574) (lf 15033524320) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607913) (lf 806225706286743560) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255881) (lf 87970459942926) (lf 15101255881) (lf 15101255881)) (lf 141304224768237)) (node (node (lf 10805780631) (lf 1035935128222482476) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 1112519960582537248) (lf 12953526425) (lf 12953526425)) (node (lf 17248821409) (lf 8781713109969049321492) (lf 17248821409) (lf 17248821409)) (lf 141304224751841)) (node (node (lf 122608365609119) (lf 1035951072684589152) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 130853897093200) (lf 8523341855) (lf 8523341855)) (node (lf 13429788191944845590572) (lf 15838576676) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965370924) (lf 136354475212896) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794243) (lf 720652908609404940) (lf 1794243) (lf 1794243)) (lf 16712114405)) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 846775145632071692) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227672) (lf 1071934784022298638) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 115457138711704186634616894)) (node (node (lf 155033153011730) (lf 878307492533633076) (lf 155033153011730) (lf 155033153011730)) (node (lf 35738222026797) (lf 135805658841124) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426148) (lf 8781496943784004911136) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3252619)) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806492703664705601568) (lf 5460875831733246869512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 69826572574767) (lf 1441872) (lf 69826572574767) (lf 69826572574767)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 6862999537914772619308) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 1071933684510392332) (lf 1728595) (lf 1728595)) (lf 2023639)) (node (node (lf 117110136316053) (lf 1116999920441557020) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 98415820439566) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 882786895388770324) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 33537319477269) (lf 900827140743299136) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187765) (lf 12616958003) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365720846502) (lf 9445732852826087604256) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293453)) (node (node (lf 8265006124671624773784) (lf 105563585773596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7121298999747529801888) (lf 7231844327605877866504) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9372022478413690945710) (lf 129754989428796) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 109962840309806) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172896167502018) (lf 103363220307976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023669) (lf 140746078945350) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 9298239982621621616704) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232641470535) (lf 999876089399083020) (lf 52232641470535) (lf 52232641470535)) (lf 16846250171)) (node (node (lf 7895918115861830975622) (lf 878297596391964716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1112518860265586708) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 1062930883168223252) (lf 8657838175) (lf 8657838175)) (lf 116061638510494949099438144)) (node (node (lf 6375612447) (lf 1008922877850550356) (lf 6375612447) (lf 6375612447)) (node (lf 9298023808194401632412) (lf 2023494) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129722712165) (lf 122052099489828) (lf 62129722712165) (lf 62129722712165)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 96768366002312) (lf 123158724870216) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490487432) (lf 639588117598289932) (lf 13490487432) (lf 13490487432)) (node (lf 2007157) (lf 1153051255569743952) (lf 2007157) (lf 2007157))) (node (node (lf 1215997190170861574) (lf 15436636262) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564880044) (lf 98415418064904) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430052505) (lf 9529753614) (lf 14430052505) (lf 14430052505)) (lf 141304224719037)) (node (node (lf 10805780629) (lf 1144021519279570988) (lf 10805780629) (lf 10805780629)) (node (lf 9150449853405299277976) (lf 103366105989156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181492323) (lf 10737713184) (lf 7181492323) (lf 7181492323)) (lf 141304224555201)) (node (node (lf 999887088878010510) (lf 1144037463741677664) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 17114341567) (lf 1071978769118249054) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 12617908284) (lf 139104396091565) (lf 139104396091565)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 138553766936676) (lf 3020201997) (lf 3020201997)) (node (lf 15906480325) (lf 720652911562194956) (lf 15906480325) (lf 15906480325)) (lf 16980549845)) (node (node (lf 46730922074131) (lf 1135014318682636312) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568007182266614972436) (lf 98415686582284) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070931) (lf 129751902421006) (lf 14967070931) (lf 14967070931)) (lf 141304358985919)) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 122057804611678) (lf 68723570860077) (lf 68723570860077)) (node (lf 134156258156770) (lf 8707745996286051516448) (lf 134156258156770) (lf 134156258156770)) (lf 3416479)) (node (node (lf 10625756967207516209176) (lf 94568200896536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 5903624711100845686792) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584177088541573166) (lf 1062971569662165086) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 3506553) (lf 40134925950983) (lf 40134925950983)) (node (lf 1062952877965025420) (lf 7084387488397454164012) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 11812306956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583224)) (node (node (lf 7822230220957885309074) (lf 878300893987373086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 12013649934) (lf 1515671) (lf 1515671)) (node (lf 1576312652513853470) (lf 1062930883167944724) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70927023808625)) (node (node (lf 4093911069) (lf 1026927930309902400) (lf 4093911069) (lf 4093911069)) (node (lf 103916399599773) (lf 1071960077420576828) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 9445795903220870905888) (lf 1925227) (lf 1925227)) (lf 3244303)) (node (node (lf 303139) (lf 131951865233436) (lf 303139) (lf 303139)) (node (lf 9445602264933327044768) (lf 87970057289736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202577) (lf 999906875724578884) (lf 70926084202577) (lf 70926084202577)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 74772159971336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007219) (lf 15838576710) (lf 2007219) (lf 2007219))) (node (node (lf 1206988891270258692) (lf 13087703092) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783085) (lf 9371972920119112007752) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248573974) (lf 8781650055176219508748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70926889607277)) (node (node (lf 31338296188937) (lf 878307491996762156) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825541145) (lf 1112492472791433248) (lf 3825541145) (lf 3825541145)) (node (lf 8657838161) (lf 1062930883168305172) (lf 8657838161) (lf 8657838161)) (lf 141304359002305)) (node (node (lf 2080563215) (lf 1135023667417153620) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 130853897093190) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478765) (lf 122052099571748) (lf 68726792478765) (lf 68726792478765)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 7181033517) (lf 123159530176596) (lf 7181033517) (lf 7181033517)) (node (lf 1679555) (lf 666609713080860684) (lf 1679555) (lf 1679555)) (node (lf 8121131061) (lf 8781713150650979549278) (lf 8121131061) (lf 8121131061))) (node (node (lf 927828394254614662) (lf 16913031292) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 434227) (lf 16577003528) (lf 434227) (lf 434227)) (node (lf 16711852233) (lf 846754799969337358) (lf 16711852233) (lf 16711852233)) (lf 9445872513900345131196)) (node (node (lf 101715631349897) (lf 954870335063883822) (lf 101715631349897) (lf 101715631349897)) (node (lf 8254890043) (lf 16576544804) (lf 8254890043) (lf 8254890043)) (node (lf 15772475619) (lf 96767761236000) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171700928)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 16577839214) (lf 12819226783) (lf 12819226783)) (node (lf 8855504637150434525356) (lf 13154779204) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440943))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 139654889193596) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 8781370831999322030092) (lf 14966972559) (lf 14966972559)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925874) (lf 12013633548) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8389402653) (lf 6936696429023057936404) (lf 8389402653) (lf 8389402653)) (lf 140204578824415)) (node (node (lf 270365) (lf 1144021519816441908) (lf 270365) (lf 270365)) (node (lf 68723839311925) (lf 1441911) (lf 68723839311925) (lf 68723839311925)) (node (lf 134156258156740) (lf 10737991712) (lf 134156258156740) (lf 134156258156740)) (lf 3178761)) (node (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 666607516339306504) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203773485231) (lf 17181311104) (lf 140203773485231) (lf 140203773485231)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 8486403088396713525292) (lf 3154436111) (lf 3154436111)) (node (lf 7852433477) (lf 846753700457709580) (lf 7852433477) (lf 7852433477)) (lf 17249018041)) (node (node (lf 1677910035) (lf 1008913529518686238) (lf 1677910035) (lf 1677910035)) (node (lf 1466519) (lf 98416223092756) (lf 1466519) (lf 1466519)) (node (lf 140202833862863) (lf 11812372500) (lf 140202833862863) (lf 140202833862863)) (lf 70927023743041)) (node (node (lf 4093878285) (lf 1135014321366990912) (lf 4093878285) (lf 4093878285)) (node (lf 106115557138589) (lf 13154803780) (lf 106115557138589) (lf 106115557138589)) (node (lf 893035) (lf 1441828) (lf 893035) (lf 893035)) (lf 3227925)) (node (node (lf 29140078370853) (lf 125354929586206) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 96766150344712) (lf 680003) (lf 680003)) (node (lf 132507192107185) (lf 1062957271447371844) (lf 132507192107185) (lf 132507192107185)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 1062924286098538504) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023603) (lf 1153051255569743942) (lf 2023603) (lf 2023603))) (node (node (lf 918828891447050372) (lf 13422911560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607919) (lf 9298276029010826690656) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255893) (lf 140746884644876) (lf 15101255893) (lf 15101255893)) (lf 70926889492541)) (node (node (lf 10330428900450345598984) (lf 1008900883859898412) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 10737836064) (lf 12416622761) (lf 12416622761)) (node (lf 12987084341976450596896) (lf 8781650059574266019860) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304358904033)) (node (node (lf 88521357582479) (lf 1080981571400237142) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 974928) (lf 4228341791) (lf 4228341791)) (node (lf 68726792429613) (lf 140746078945316) (lf 68726792429613) (lf 68726792429613)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3506535) (lf 2483134469) (lf 2483134469)) (node (lf 3959808035) (lf 123159664394326) (lf 3959808035) (lf 3959808035)) (node (lf 1695939) (lf 666609716033650700) (lf 1695939) (lf 1695939)) (lf 7852564565)) (node (node (lf 1204243) (lf 878297595049787416) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 806225706555179020) (lf 1482931) (lf 1482931)) (node (lf 15101141145) (lf 8707745986390446866446) (lf 15101141145) (lf 15101141145)) (lf 1153060609204256956)) (node (node (lf 6789122479188201341064) (lf 1080971124630487086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451571470514) (lf 2023460) (lf 137451571470514) (lf 137451571470514)) (node (lf 55531981545509) (lf 1062946279820984352) (lf 55531981545509) (lf 55531981545509)) (lf 9482761497348356702400)) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 1112519965682810988) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 1441862) (lf 1957999) (lf 1957999)) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 9150359765465805717532) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580936) (lf 882782497342259212) (lf 184724396580936) (lf 184724396580936)) (lf 974935)) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516153) (lf 1071955127001006092) (lf 516153) (lf 516153)) (node (lf 191323345518620) (lf 8707583860102396117012) (lf 191323345518620) (lf 191323345518620)) (lf 9445881521099733975230)) (node (node (lf 4093878285) (lf 1026927929907249210) (lf 4093878285) (lf 4093878285)) (node (lf 68723570745373) (lf 130853695766579) (lf 68723570745373) (lf 68723570745373)) (node (lf 13208400242012121219110) (lf 1062937480238071840) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178765)) (node (node (lf 123708011454621) (lf 86871887822876) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 8707529810309797806088) (lf 106115288670369) (lf 106115288670369)) (node (lf 9372026984762366017710) (lf 8707746011679214305340) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260741))) (node (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 8855446060660679245876) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916741) (lf 107761535320076) (lf 14295916741) (lf 14295916741)) (lf 8389615723)) (node (node (lf 5838725143) (lf 878296496611885096) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 846775146168942612) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 846758098504220692) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849)) (node (node (lf 103914386137229) (lf 1008916280780783688) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 5369282611) (lf 139101174472861) (lf 139101174472861)) (node (lf 876643) (lf 1071960072789655588) (lf 876643) (lf 876643)) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 138549740404776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9127100424) (lf 1613893) (lf 1613893)) (node (lf 132507124990128) (lf 130855037943876) (lf 132507124990128) (lf 132507124990128)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1062946278210371592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007699) (lf 655430) (lf 1007699) (lf 1007699))) (node (node (lf 900812294652502148) (lf 13087506460) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 9150593972437638709312) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 9395814412) (lf 134704470204565) (lf 134704470204565)) (lf 16980598971)) (node (node (lf 10671546503) (lf 1026927928699289640) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 12013699092) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 81369229738004) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926621089857)) (node (node (lf 846764701413179532) (lf 1135017070347386952) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7084401006900703232156) (lf 573491) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040943843) (lf 1071964470836232228) (lf 16040943843) (lf 16040943843)) (lf 3195163))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 123158187999296) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 130851011411976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 15972810832) (lf 1859763) (lf 1859763))) (node (node (lf 148436083138566) (lf 15033172035) (lf 148436083138566) (lf 148436083138566)) (node (lf 864788446912544936) (lf 98415417786376) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950551) (lf 9445453619753585475598) (lf 16711950551) (lf 16711950551)) (lf 141304224768189)) (node (node (lf 10268893321) (lf 1080971124496269356) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 11811577892) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 846764694902702112) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751809)) (node (node (lf 122606218043535) (lf 1080987068958376032) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 135805658841168) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314358828) (lf 15972810788) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966965354530) (lf 138553498501216) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925315) (lf 792721504742932492) (lf 1925315) (lf 1925315)) (lf 16712114389)) (node (node (lf 14161191059) (lf 1026927927625547800) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1112492471449255948) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117010369560772760) (lf 9530114062) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 115457138711701987074490430)) (node (node (lf 155035032076316) (lf 900827139937992756) (lf 155035032076316) (lf 155035032076316)) (node (lf 68723839311931) (lf 107764153450564) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681093) (lf 882793493264105504) (lf 130307497681093) (lf 130307497681093)) (lf 3260675)) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806492703664705568800) (lf 6936615357632695353352) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 69826438324327) (lf 129754184122448) (lf 69826438324327) (lf 69826438324327)) (lf 3522871))) (node (node (node (lf 747680011046158471) (lf 3424633) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 103365905588364) (lf 7084360466799689891884) (lf 103365905588364) (lf 103365905588364)) (node (lf 5839167571) (lf 1152998479011020812) (lf 5839167571) (lf 5839167571)) (lf 2039929)) (node (node (lf 117110136348821) (lf 1135014318951071772) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515699) (lf 846775145766289422) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 81369229459476) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841393)) (node (node (lf 2214830101) (lf 954870336271843392) (lf 2214830101) (lf 2214830101)) (node (lf 106115557187741) (lf 12617932860) (lf 106115557187741) (lf 106115557187741)) (node (lf 135255434215590) (lf 129753110380576) (lf 135255434215590) (lf 135255434215590)) (lf 3326221)) (node (node (lf 1008911880453079196) (lf 109961632350236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 720650711867850760) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974385) (lf 130854501072956) (lf 1974385) (lf 1974385)) (lf 3227975)))) (node (node (node (node (lf 286727) (lf 3473751) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 123156980039726) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 8707709954294892953608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056437) (lf 14898937926) (lf 2056437) (lf 2056437))) (node (node (lf 147336437276676) (lf 11543863340) (lf 147336437276676) (lf 147336437276676)) (node (lf 8781505959783715618958) (lf 9298276011418640646208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 9395896332) (lf 52232641372183) (lf 52232641372183)) (lf 16846119099)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 1071955127537877012) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 1071938082557181972) (lf 6510338081) (lf 6510338081)) (lf 141304359002361)) (node (node (lf 18144022421519) (lf 1026937276360065108) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298010295745849426076) (lf 129749620408371) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930667) (lf 573476) (lf 68727060930667) (lf 68727060930667)) (lf 3326235))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 125357748158536) (lf 101166412513416) (lf 101166412513416)) (node (lf 876611) (lf 78074720927756) (lf 876611) (lf 876611)) (node (lf 8389599349) (lf 129757271130206) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 98415418146824) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101239497) (lf 1062927584633061390) (lf 15101239497) (lf 15101239497)) (lf 141304224653501)) (node (node (lf 101715094446217) (lf 878300895061114926) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 107764152565796) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 1062937480237711392) (lf 15504023779) (lf 15504023779)) (lf 141303956250849)) (node (node (lf 999903581619609750) (lf 1035953271707844708) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325103) (lf 15839158380) (lf 12819325103) (lf 12819325103)) (node (lf 139104127590573) (lf 1062952877964492860) (lf 139104127590573) (lf 139104127590573)) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 7315234853) (lf 138554572243056) (lf 7315234853) (lf 7315234853)) (node (lf 13758931085) (lf 8191075021639542636556) (lf 13758931085) (lf 13758931085)) (lf 16980549813)) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 135799081926668) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 130851414065166) (lf 16846151899) (lf 16846151899)) (lf 141304358887647)) (node (node (lf 2214830101) (lf 1080971125033140276) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860061) (lf 135804585640030) (lf 68723570860061) (lf 68723570860061)) (node (lf 129757741859012) (lf 8781532972581023940640) (lf 129757741859012) (lf 129757741859012)) (lf 3514795)) (node (node (lf 88521357631641) (lf 95667712540696) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 666607514057605128) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203907735783) (lf 1071978768916922462) (lf 140203907735783) (lf 140203907735783)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989961356) (lf 9297996777246626889772) (lf 129754989961356) (lf 129754989961356)) (node (lf 1744981) (lf 1062946278478807052) (lf 1744981) (lf 1744981)) (lf 1693423836756623416)) (node (node (lf 7822230218758660702340) (lf 878307491057238046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 9530433550) (lf 2023609) (lf 2023609)) (node (lf 1576329145255452702) (lf 96766955929620) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70927023808609)) (node (node (lf 33537050976269) (lf 1035935129564659776) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 107764152582212) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449976939) (lf 107763951239204) (lf 7449976939) (lf 7449976939)) (lf 3260687)) (node (node (lf 124256760676515) (lf 138548935098396) (lf 124256760676515) (lf 124256760676515)) (node (lf 9445602263833815416992) (lf 8707583853505326350344) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084186193) (lf 13153910852) (lf 70926084186193) (lf 70926084186193)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 9127378952) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 15972810822) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 12483387450) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 9298185950421209350228) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038163) (lf 9445732841830971326476) (lf 14967038163) (lf 14967038163)) (lf 8389615725)) (node (node (lf 10330320810210796666888) (lf 900827139401121836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639529) (lf 98417028759584) (lf 8120639529) (lf 8120639529)) (node (lf 6510223393) (lf 1153002877057892372) (lf 6510223393) (lf 6510223393)) (lf 141304358969585)) (node (node (lf 4228112399) (lf 1144030866671910996) (lf 4228112399) (lf 4228112399)) (node (lf 4362592287) (lf 122057803939920) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930661) (lf 655396) (lf 68727060930661) (lf 68727060930661)) (lf 3326241))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 3959791651) (lf 125358553464916) (lf 3959791651) (lf 3959791651)) (node (lf 1794253) (lf 6936642381429482881036) (lf 1794253) (lf 1794253)) (node (lf 8389566565) (lf 130857722298476) (lf 8389566565) (lf 8389566565))) (node (node (lf 927837190347636870) (lf 17047249022) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 483379) (lf 1062947927477813256) (lf 483379) (lf 483379)) (node (lf 14295834777) (lf 103363622961166) (lf 14295834777) (lf 14295834777)) (lf 1153060609606975676)) (node (node (lf 10805780617) (lf 1008913530592428078) (lf 10805780617) (lf 10805780617)) (node (lf 104466222637234) (lf 417828) (lf 104466222637234) (lf 104466222637234)) (node (lf 15504007331) (lf 96767761317920) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171569856)) (node (node (lf 18144022470681) (lf 1144039662764933220) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 17181335680) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368015970476) (lf 1062957276011003972) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 6346382606463792283672) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 9445453618654073847820) (lf 16040714383) (lf 16040714383)) (lf 991351)) (node (node (lf 83417800140907063963435012) (lf 878300893853155356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 9396215820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389304349) (lf 7231844334202947633172) (lf 8389304349) (lf 8389304349)) (lf 140204578824383)) (node (node (lf 1946329101) (lf 878307492936286266) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311917) (lf 2023600) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 1153009474127577120) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 123708011454623) (lf 123155503644696) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 666607517010395144) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203773452463) (lf 1153051258791133292) (lf 140203773452463) (lf 140203773452463)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243471) (lf 8855337969871575646252) (lf 4228243471) (lf 4228243471)) (node (lf 5704818709) (lf 103363488743436) (lf 5704818709) (lf 5704818709)) (lf 1153058410315284664)) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 135799618437140) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 1062946279015677972) (lf 140202833862815) (lf 140202833862815)) (lf 70927023611969)) (node (node (lf 88521223348365) (lf 1144021520621748288) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472885) (lf 16577495108) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449960547) (lf 129754184122404) (lf 7449960547) (lf 7449960547)) (lf 3277077)) (node (node (lf 55528357437477) (lf 136350046027806) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 846751500763168776) (lf 1614019) (lf 1614019)) (node (lf 141303419363505) (lf 1071964470836330564) (lf 141303419363505) (lf 141303419363505)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 131953878499386) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 1152996279988125704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056419) (lf 14898937936) (lf 2056419) (lf 2056419))) (node (node (lf 918828892453707914) (lf 13423370312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751766697) (lf 9298276037806919712880) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150857) (lf 792714907807285262) (lf 14430150857) (lf 14430150857)) (lf 8658067517)) (node (node (lf 10330428900450345582600) (lf 1008900880973979692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416622745) (lf 12013797408) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 129752305074196) (lf 17248821471) (lf 17248821471)) (lf 141304358904001)) (node (node (lf 122606352326807) (lf 1135024766928781398) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 2023504) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314408036) (lf 14898937892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3539303) (lf 4630618117) (lf 4630618117)) (node (lf 7181131811) (lf 126458199326806) (lf 7181131811) (lf 7181131811)) (node (lf 1794255) (lf 8191020978444014092300) (lf 1794255) (lf 1794255)) (lf 7852564533)) (node (node (lf 1543675923) (lf 878300893584719896) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 98415686221836) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 999877188910628878) (lf 16711950489) (lf 16711950489)) (lf 2089087)) (node (node (lf 3959676957) (lf 1116999921649516590) (lf 3959676957) (lf 3959676957)) (node (lf 137451705688242) (lf 129754385448996) (lf 137451705688242) (lf 137451705688242)) (node (lf 64328745918533) (lf 7231970441589584003104) (lf 64328745918533) (lf 64328745918533)) (lf 3162371)) (node (node (lf 35736342732825) (lf 1117024662070427760) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 7231754255613330292744) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129856929895) (lf 129754184122438) (lf 62129856929895) (lf 62129856929895)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 9297996768450533867548) (lf 103915728511117) (lf 103915728511117)) (node (lf 184725470322760) (lf 76970511859724) (lf 184725470322760) (lf 184725470322760)) (lf 2040055)) (node (node (lf 83418980840616371656237060) (lf 1008913529384468508) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466967) (lf 1112519959240359948) (lf 466967) (lf 466967)) (node (lf 191323345420316) (lf 8781370836397368541204) (lf 191323345420316) (lf 191323345420316)) (lf 9445881518900173848766)) (node (node (lf 237581) (lf 1080971125435793466) (lf 237581) (lf 237581)) (node (lf 95509714830349899919622172) (lf 130853897633902) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13208400242012120989734) (lf 122056528871456) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3195149)) (node (node (lf 123708011454617) (lf 92369446043676) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695665) (lf 8781316786604770230280) (lf 141300197695665) (lf 141300197695665)) (node (lf 8855513644349823500462) (lf 12617039932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293509))) (node (node (node (lf 900803497552822404) (lf 3309953) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 9371954894725486215220) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916693) (lf 8707745985290935238668) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 882803943187972116) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 103364025614356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889525345)) (node (node (lf 87971467526284) (lf 1026930679290298440) (lf 87971467526284) (lf 87971467526284)) (node (lf 103915996946589) (lf 12013142086) (lf 103915996946589) (lf 103915996946589)) (node (lf 1007723) (lf 107757508788260) (lf 1007723) (lf 1007723)) (lf 3408153)) (node (node (lf 88255274414894044227608610) (lf 98967589650476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 1062924286098178056) (lf 55531042054213) (lf 55531042054213)) (node (lf 140753663541424) (lf 140750642741316) (lf 140753663541424) (lf 140753663541424)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 126455380754476) (lf 3154452519) (lf 3154452519)) (node (lf 117111747322053) (lf 1071953477465128968) (lf 117111747322053) (lf 117111747322053)) (node (lf 811091) (lf 129749620490310) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 10603749406) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 9298167925027583557696) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098995421161226388) (lf 1062926485121712140) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816731)) (node (node (lf 14429708439) (lf 1080971124227833896) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 16577101844) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 999880487445512212) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 1302559) (lf 1144024269602144328) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 1466438) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846282987) (lf 1153029265336860708) (lf 16846282987) (lf 16846282987)) (lf 3244315))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 139650862661696) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 140746616209416) (lf 44535120437257) (lf 44535120437257)) (node (lf 1728691) (lf 17180917840) (lf 1728691) (lf 1728691))) (node (node (lf 148437156880390) (lf 15033983072) (lf 148437156880390) (lf 148437156880390)) (node (lf 8855301943827497320616) (lf 846775145363636232) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255833) (lf 882783596853886990) (lf 15101255833) (lf 15101255833)) (lf 139105067180221)) (node (node (lf 88520954912905) (lf 1116999921515298860) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 12013928484) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 882793492458536992) (lf 6913040483) (lf 6913040483)) (lf 141304224686305)) (node (node (lf 122608365592719) (lf 1117015865977405536) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 14899634270) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091621) (lf 17180917796) (lf 139104396091621) (lf 139104396091621)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 6936696424625011425292) (lf 1925339) (lf 1925339)) (lf 16712114357)) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 882803942651101196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253129368) (lf 122055320911886) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358985967)) (node (node (lf 155035032059922) (lf 954870335466537012) (lf 155035032059922) (lf 155035032059922)) (node (lf 33539064504365) (lf 12013928528) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079493) (lf 8191237162221244547104) (lf 134706081079493) (lf 134706081079493)) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 1144052856904466556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664571351072) (lf 639585918575034376) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 61030076833839) (lf 130853695766608) (lf 61030076833839) (lf 61030076833839)) (lf 3178813))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 129754989985965) (lf 7379508371979579588652) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 882802293383659532) (lf 14430150867) (lf 14430150867)) (lf 1693423836756623476)) (node (node (lf 6641530511650192507012) (lf 1144021518205829148) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 882803942785318926) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 999880487445233684) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841377)) (node (node (lf 33537319477261) (lf 963877535526600768) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472891) (lf 12617441340) (lf 139101174472891) (lf 139101174472891)) (node (lf 135255904018598) (lf 130852622024736) (lf 135255904018598) (lf 135255904018598)) (lf 3162383)) (node (node (lf 1008911880453079192) (lf 116558702215196) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 720650712538939400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084202605) (lf 140750105870396) (lf 70926084202605) (lf 70926084202605)) (lf 3342663)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 102266661453876) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 107761266884616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007267) (lf 1062971565098647622) (lf 2007267) (lf 2007267))) (node (node (lf 147337511018500) (lf 13087637548) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176664227982) (lf 8486529204579442917448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 1062926485121794060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372081034554964132026)) (node (node (lf 18143619768329) (lf 878304193461829676) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543129) (lf 135800423743520) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 999880487445594132) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002353)) (node (node (lf 34636831121423) (lf 1035944475614822484) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808193998979228) (lf 129754385449030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722712109) (lf 129749620408356) (lf 62129722712109) (lf 62129722712109)) (lf 3178785))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 101166882300040) (lf 126457259802696) (lf 101166882300040) (lf 101166882300040)) (node (lf 22146793538) (lf 9445372553860781031436) (lf 22146793538) (lf 22146793538)) (node (lf 8121131109) (lf 130856782774366) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198828687) (lf 16107724912) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080969475564863656) (lf 135798813491208) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711950549) (lf 11812323342) (lf 16711950549) (lf 16711950549)) (lf 139104664527037)) (node (node (lf 10268876937) (lf 878307492130979886) (lf 10268876937) (lf 10268876937)) (node (lf 4228358203) (lf 12013060132) (lf 4228358203) (lf 4228358203)) (node (lf 15772459235) (lf 1071944679626670112) (lf 15772459235) (lf 15772459235)) (lf 141303956250817)) (node (node (lf 999903581619609742) (lf 1080989267981631588) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325087) (lf 16577822828) (lf 12819325087) (lf 12819325087)) (node (lf 9298240007368016167116) (lf 1153024870512066620) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 4094009357) (lf 138555109113976) (lf 4094009357) (lf 4094009357)) (node (lf 15906480269) (lf 87970325725196) (lf 15906480269) (lf 15906480269)) (lf 16443547861)) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 999897532962947084) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402709) (lf 140747018862606) (lf 8389402709) (lf 8389402709)) (lf 141304358887615)) (node (node (lf 2214830093) (lf 1116999922052169780) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 1441843) (lf 35738221977645) (lf 35738221977645)) (node (lf 134155788370116) (lf 9445615759235775758368) (lf 134155788370116) (lf 134155788370116)) (lf 3547567)) (node (node (lf 106113677910173) (lf 98966247473176) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 792714907404632072) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507192058031) (lf 15839133804) (lf 132507192058031) (lf 132507192058031)) (lf 3440961))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 7379562415175108132908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5704933445) (lf 1071953477733564428) (lf 5704933445) (lf 5704933445)) (lf 17249018101)) (node (node (lf 7822230220957683957892) (lf 900827138461597726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 16577052686) (lf 1564851) (lf 1564851)) (node (lf 140202833862875) (lf 96766956011540) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808577)) (node (node (lf 1946329101) (lf 1080971125838446656) (lf 1946329101) (lf 1946329101)) (node (lf 139100906021021) (lf 107764152664132) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742819) (lf 11811815460) (lf 7315742819) (lf 7315742819)) (lf 3326223)) (node (node (lf 29139809902627) (lf 94568603549726) (lf 29139809902627) (lf 29139809902627)) (node (lf 565315) (lf 8781370829800298774536) (lf 565315) (lf 565315)) (node (lf 1657395039200723052) (lf 1153029265336877124) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260747)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515783) (lf 109963645616186) (lf 15503515783) (lf 15503515783)) (node (lf 47833655336967) (lf 999873890375827464) (lf 47833655336967) (lf 47833655336967)) (node (lf 2023651) (lf 17180917830) (lf 2023651) (lf 2023651))) (node (node (lf 774704907278172292) (lf 13087752250) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783081) (lf 9150666047623862812768) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 129751768203276) (lf 14967038103) (lf 14967038103)) (lf 8389615677)) (node (node (lf 10330428900450345598996) (lf 954870334929666092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 135800424103968) (lf 8120639513) (lf 8120639513)) (node (lf 8657838113) (lf 122055723565076) (lf 8657838113) (lf 8657838113)) (lf 141304358969569)) (node (node (lf 6375596047) (lf 1008923977362178134) (lf 6375596047) (lf 6375596047)) (node (lf 8523358271) (lf 135804584968272) (lf 8523358271) (lf 8523358271)) (node (lf 62129722662957) (lf 129749620490276) (lf 62129722662957) (lf 62129722662957)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (node (lf 7181017123) (lf 131955623329876) (lf 7181017123) (lf 7181017123)) (node (lf 1925325) (lf 7231790286609372577804) (lf 1925325) (lf 1925325)) (node (lf 8389566549) (lf 140753327095916) (lf 8389566549) (lf 8389566549))) (node (node (lf 927837191354310794) (lf 878287699444989976) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 417827) (lf 1071955126732570632) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 882783596988366862) (lf 16711852185) (lf 16711852185)) (lf 1153060609606910140)) (node (node (lf 12416458905) (lf 1026927929101942830) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261234) (lf 1466404) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 999895885037682720) (lf 1876069) (lf 1876069)) (lf 9482770506746634698944)) (node (node (lf 35736342749209) (lf 1080990367493259366) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 17181892736) (lf 17114325151) (lf 17114325151)) (node (lf 9298226494919463764140) (lf 11811815494) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 9297870667660967264284) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 96766418780172) (lf 62128917192777) (lf 62128917192777)) (lf 1040503)) (node (node (lf 83418980732527781374738436) (lf 878304192388087836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319124) (lf 16577036300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 191323345518676) (lf 720657309608706068) (lf 191323345518676) (lf 191323345518676)) (lf 9445881521099734106334)) (node (node (lf 4093878293) (lf 900827140340645946) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311901) (lf 129754386006124) (lf 68723839311901) (lf 68723839311901)) (node (lf 61029808365639) (lf 999887084515360800) (lf 61029808365639) (lf 61029808365639)) (lf 3227913)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728433) (lf 8191020976244990836744) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203773255855) (lf 882808885755805756) (lf 140203773255855) (lf 140203773255855)) (lf 3195205))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 9371846803936382615596) (lf 7449468943) (lf 7449468943)) (node (lf 7852433429) (lf 8781496932788888633356) (lf 7852433429) (lf 7852433429)) (lf 2056315)) (node (node (lf 5838675991) (lf 1080971123556745246) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 98418103058452) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 1071953478270435348) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590897)) (node (node (lf 103914654638229) (lf 954873085252239432) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557073053) (lf 1062957276212330564) (lf 106115557073053) (lf 106115557073053)) (node (lf 8255299691) (lf 103358791122980) (lf 8255299691) (lf 8255299691)) (lf 3293461)) (node (node (lf 55528894308389) (lf 94569274638376) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 882780298319003656) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 122058944790596) (lf 141303419347121) (lf 141303419347121)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3211615) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 136351925076026) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 122054918258696) (lf 1646665) (lf 1646665)) (node (lf 2056403) (lf 1062971565098647632) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 14228676692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833321) (lf 806221308240166920) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868629) (lf 81373390077966) (lf 16711868629) (lf 16711868629)) (lf 8389566573)) (node (node (lf 84122774184073) (lf 1008913530458210348) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 10738393120) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 130851816718356) (lf 15101321377) (lf 15101321377)) (lf 141304358772929)) (node (node (lf 105014166282383) (lf 1144031966183538774) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 129754385449040) (lf 4228243487) (lf 4228243487)) (node (lf 13429734148749317144620) (lf 1062971565098647588) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577880981538) (lf 126458870415456) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925327) (lf 81373255860236) (lf 1925327) (lf 1925327)) (lf 7852433461)) (node (node (lf 172051) (lf 900827138058944536) (lf 172051) (lf 172051)) (node (lf 1466531) (lf 96766418903052) (lf 1466531) (lf 1466531)) (node (lf 16711753881) (lf 9530032142) (lf 16711753881) (lf 16711753881)) (lf 70927023726687)) (node (node (lf 3959660563) (lf 1135014320159031342) (lf 3959660563) (lf 3959660563)) (node (lf 1548349) (lf 135805524607012) (lf 1548349) (lf 1548349)) (node (lf 59930162274341) (lf 103364830920736) (lf 59930162274341) (lf 59930162274341)) (lf 3195139)) (node (node (lf 53328528777241) (lf 1135039060579942512) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705601592) (lf 630578719991365640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 69826572574823) (lf 130853695766598) (lf 69826572574823) (lf 69826572574823)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 8855337961075482624028) (lf 130304812916909) (lf 130304812916909)) (node (lf 184725470445649) (lf 76971182948364) (lf 184725470445649) (lf 184725470445649)) (lf 2089207)) (node (node (lf 99516339658901) (lf 1026927927893983260) (lf 99516339658901) (lf 99516339658901)) (node (lf 516135) (lf 1153019920293822476) (lf 516135) (lf 516135)) (node (lf 1567320846488993820) (lf 96766955651092) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 9408965512754617893054)) (node (node (lf 499741) (lf 1116999922454822970) (lf 499741) (lf 499741)) (node (lf 95509714816837451367415836) (lf 882808893070671932) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407143526567) (lf 8707863089876363362336) (lf 131407143526567) (lf 131407143526567)) (lf 3244301)) (node (node (lf 864779649745649816) (lf 94568469331996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695649) (lf 9445399573259522048008) (lf 141300197695649) (lf 141300197695649)) (node (lf 9372026984762365821102) (lf 12617121852) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342661))) (node (node (node (lf 900812293645844612) (lf 10201096216) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015240155279) (lf 8855464075059188760628) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 9445615748240659480588) (lf 16443416773) (lf 16443416773)) (lf 17114833147)) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 98416223371284) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 8781496937186935144468) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889525313)) (node (node (lf 103364831715476) (lf 1035937878545055816) (lf 103364831715476) (lf 103364831715476)) (node (lf 139100905971885) (lf 7986610246) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040960235) (lf 999906875724562468) (lf 16040960235) (lf 16040960235)) (lf 3490073)) (node (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910847266882) (lf 96766150705160) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 140753663525040) (lf 9445795923012080205892) (lf 140753663525040) (lf 140753663525040)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 131952938975276) (lf 6912548903) (lf 6912548903)) (node (lf 125908377215173) (lf 7231970428395444469768) (lf 125908377215173) (lf 125908377215173)) (node (lf 111830139851395718072385586) (lf 130849266335814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171595) (lf 13087522846) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 9150666030031676768320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 1071933684510670860) (lf 1761367) (lf 1761367)) (lf 17114816699)) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 1062947928283119636) (lf 3825639449) (lf 3825639449)) (node (lf 6510338129) (lf 9932685332) (lf 6510338129) (lf 6510338129)) (lf 70926084087873)) (node (node (lf 2214846479) (lf 963886881576763476) (lf 2214846479) (lf 2214846479)) (node (lf 9298023808194401697948) (lf 974918) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1941613) (lf 5369282596) (lf 1941613) (lf 1941613)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 101166882300070) (lf 116561655005256) (lf 101166882300070) (lf 101166882300070)) (node (lf 13490495625) (lf 8781713103371979554824) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 1071986461069115472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 148437157003279) (lf 15302418532) (lf 148437157003279) (lf 148437157003279)) (node (lf 1080961229026328744) (lf 882803942382665736) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711868617) (lf 78070023487502) (lf 16711868617) (lf 16711868617)) (lf 141304224719085)) (node (node (lf 101715631349909) (lf 1135014320024813612) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622825) (lf 11812134948) (lf 16711622825) (lf 16711622825)) (node (lf 7181475939) (lf 87966299226144) (lf 7181475939) (lf 7181475939)) (lf 141304224686273)) (node (node (lf 855771900802154638) (lf 1135030264486920288) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575583) (lf 16577708126) (lf 12953575583) (lf 12953575583)) (node (lf 132507057823917) (lf 1071986461069115428) (lf 132507057823917) (lf 132507057823917)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478226382986) (lf 7231844329804901122060) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549861)) (node (node (lf 29138736029715) (lf 1116999920173121560) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 98415686500364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867118911640) (lf 8781650056275731136526) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358985951)) (node (node (lf 155035032076306) (lf 1008913530995081268) (lf 155035032076306) (lf 155035032076306)) (node (lf 68723570860085) (lf 16577331280) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260036) (lf 107762877497376) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326211)) (node (node (lf 10625756967207516225564) (lf 85772107743256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421857) (lf 78074452492296) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291503) (lf 14899609694) (lf 69826438291503) (lf 69826438291503)) (lf 3309885))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 22541666164743) (lf 22541666164743)) (node (lf 129754184654988) (lf 9297969755648862617644) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698569875) (lf 999895883695505420) (lf 14698569875) (lf 14698569875)) (lf 13872528070710259515448)) (node (node (lf 7822122132367603810436) (lf 878296495940796446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 98415820800014) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 9932406804) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345)) (node (node (lf 2214830093) (lf 1008913531800387648) (lf 2214830093) (lf 2214830093)) (node (lf 139100906021045) (lf 1062952878165819452) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108016365720846502) (lf 140748226822176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211535)) (node (node (lf 1008911880453062808) (lf 123155772080156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 8191075019440519381000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856946257) (lf 107757508804676) (lf 62129856946257) (lf 62129856946257)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 8412670170696942895236) (lf 9445615746041636225032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007251) (lf 1071978764487606342) (lf 2007251) (lf 2007251))) (node (node (lf 147337511141389) (lf 13087653934) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318524526761) (lf 9298185943824139583560) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104419007622332438) (lf 122055186694156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 18143619751945) (lf 864785690951942188) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120705081) (lf 135801498501152) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 9932767252) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002337)) (node (node (lf 52229017165839) (lf 1080980471888609364) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 129750358917190) (lf 4362592315) (lf 4362592315)) (node (lf 68726792478821) (lf 130849266253860) (lf 68726792478821) (lf 68726792478821)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (node (lf 3959808045) (lf 139651399532616) (lf 3959808045) (lf 3959808045)) (node (lf 1695949) (lf 5903624713299868942348) (lf 1695949) (lf 1695949)) (node (lf 8121131093) (lf 140752387571806) (lf 8121131093) (lf 8121131093))) (node (node (lf 783713206178758790) (lf 16644595832) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 12013600776) (lf 1466419) (lf 1466419)) (node (lf 15101239449) (lf 7231970431693979353102) (lf 15101239449) (lf 15101239449)) (lf 1153060609606975724)) (node (node (lf 12416393365) (lf 900827139535339566) (lf 12416393365) (lf 12416393365)) (node (lf 499771) (lf 12013142052) (lf 499771) (lf 499771)) (node (lf 15369789603) (lf 882802294725836832) (lf 15369789603) (lf 15369789603)) (lf 141303419248833)) (node (node (lf 999903581552427150) (lf 1117018065000661092) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 15973376110) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368016167084) (lf 107763951337540) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 8707583855704349605900) (lf 16040845519) (lf 16040845519)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 878296495806578716) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163571348) (lf 9395658764) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510256157) (lf 720657306655916052) (lf 6510256157) (lf 6510256157)) (lf 141304358756543)) (node (node (lf 4093911069) (lf 1135014320561684532) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 1466544) (lf 35738221977629) (lf 35738221977629)) (node (lf 1099008066820260036) (lf 87966299504672) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3383707)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 6936642379230459625480) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203907735727) (lf 15973351534) (lf 140203907735727) (lf 140203907735727)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 9298023798844391161900) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 7231970430594467725324) (lf 5704933397) (lf 5704933397)) (lf 16712114361)) (node (node (lf 7822230220957885309060) (lf 954870333990141982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 806232304161914900) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 999895884232376340) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743073)) (node (node (lf 4093878293) (lf 1116999922857476160) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138605) (lf 135802840023108) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255283307) (lf 122057602613284) (lf 8255283307) (lf 8255283307)) (lf 3178773)) (node (node (lf 55528088969251) (lf 102265185058846) (lf 55528088969251) (lf 55528088969251)) (node (lf 581699) (lf 9445453616455050592264) (lf 581699) (lf 581699)) (node (lf 141303419363565) (lf 13153992772) (lf 141303419363565) (lf 141303419363565)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 9127460872) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2023635) (lf 1071986461069115462) (lf 2023635) (lf 2023635))) (node (node (lf 918820095354028164) (lf 13087801408) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132503030849705) (lf 9298240000213807661152) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 130851279847436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067565)) (node (node (lf 10330428896601853558792) (lf 963877534184423468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 1112511164489383968) (lf 12953526453) (lf 12953526453)) (node (lf 70925010214945) (lf 8707863083279293595668) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969537)) (node (node (lf 52228882882575) (lf 1026938375871692886) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 1466448) (lf 4228341807) (lf 4228341807)) (node (lf 68727060930605) (lf 130849266335780) (lf 68727060930605) (lf 68727060930605)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 7181131821) (lf 138552693194836) (lf 7181131821) (lf 7181131821)) (node (lf 1679499) (lf 666609715362562060) (lf 1679499) (lf 1679499)) (node (lf 8389566517) (lf 140753461313646) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842271574514024582) (lf 878296495538143256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 806222408020246540) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 107761669537806) (lf 16711950537) (lf 16711950537)) (lf 1139548161054703804)) (node (node (lf 12416393353) (lf 1035935128356700206) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261234) (lf 974884) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520133) (lf 11812470816) (lf 59930162520133) (lf 59930162520133)) (lf 9482770504547611443392)) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 1071986465699643500) (lf 1581121) (lf 1581121)) (node (lf 9298240007367613317292) (lf 122057602613318) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473717))) (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756680) (lf 846753699786424332) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974951)) (node (node (lf 83418980840616371656237074) (lf 954870333855924252) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1098981675319574676) (lf 1062947927746248716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 191321466372124) (lf 87970862596116) (lf 191321466372124) (lf 191321466372124)) (lf 9445881521099734106302)) (node (node (lf 237589) (lf 954870335869190202) (lf 237589) (lf 237589)) (node (lf 68723570810925) (lf 135805525164140) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029808136231) (lf 10738073632) (lf 61029808136231) (lf 61029808136231)) (lf 3326217)) (node (node (lf 123705863938201) (lf 136349643374616) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728417) (lf 81372987424776) (lf 141300197728417) (lf 141300197728417)) (node (lf 9372026984762366017742) (lf 107764756545596) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594819598) (lf 8412616113201252728878) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308434414017740820) (lf 882782497476739084) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523849851)) (node (node (lf 5838659603) (lf 1144021518340046878) (lf 5838659603) (lf 5838659603)) (node (lf 2023615) (lf 135801498402836) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 1153018271563251732) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590881)) (node (node (lf 103914654638221) (lf 963880284506996808) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472877) (lf 1071964475467087940) (lf 139101174472877) (lf 139101174472877)) (node (lf 909419) (lf 12616957988) (lf 909419) (lf 909419)) (lf 3326229)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 74772159692808) (lf 1859779) (lf 1859779)) (node (lf 140753663541484) (lf 129755526299716) (lf 140753663541484) (lf 140753663541484)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019300) (lf 138550948364346) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 44535120453701) (lf 8781650052977196253192) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056371) (lf 1071978764487606352) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 806222407751811080) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150809) (lf 8707529813608332689422) (lf 14430150809) (lf 14430150809)) (lf 8389500989)) (node (node (lf 88520954929289) (lf 1026927928967725100) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526441) (lf 16577200160) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 140747421515796) (lf 141302345490593) (lf 141302345490593)) (lf 141304224751857)) (node (node (lf 122606352326799) (lf 1026943873429831776) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 135805524607056) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314407980) (lf 1071978764487606308) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408169))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160048162) (lf 131956428636256) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695883) (lf 8781316788803793485836) (lf 1695883) (lf 1695883)) (lf 16980582645)) (node (node (lf 188435) (lf 954870333587488792) (lf 188435) (lf 188435)) (node (lf 1466515) (lf 96766419460108) (lf 1466515) (lf 1466515)) (node (lf 1008923978503880856) (lf 1062927584633339918) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634747966)) (node (node (lf 1270046982769180690) (lf 878304193998700596) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 35738222026805) (lf 130853897093156) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328208785445) (lf 8707709967489032486944) (lf 64328208785445) (lf 64328208785445)) (lf 3227907)) (node (node (lf 53330676293661) (lf 1144046259834699888) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 76974940848136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856897071) (lf 140749300564038) (lf 62129856897071) (lf 62129856897071)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 7379472340983537303592) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271053890756680) (lf 9395535884) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2023655)) (node (node (lf 117108525703317) (lf 1080971123422527516) (lf 117108525703317) (lf 117108525703317)) (node (lf 516119) (lf 806225706689396750) (lf 516119) (lf 516119)) (node (lf 1826911) (lf 846758097832935444) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 18143888187405) (lf 1144021520219095098) (lf 18143888187405) (lf 18143888187405)) (node (lf 95509714830349899516968988) (lf 103366106071100) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135255904018658) (lf 8781650066171335786528) (lf 135255904018658) (lf 135255904018658)) (lf 3260685)) (node (node (lf 1008894837821505688) (lf 95667980976156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197630113) (lf 6936696422425988169736) (lf 141300197630113) (lf 141300197630113)) (node (lf 9372026984762097385646) (lf 122058407919676) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3162439))) (node (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 9298167921729048674362) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295802005) (lf 76971183226892) (lf 14295802005) (lf 14295802005)) (lf 16980599019)) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 98416223453204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 882786896194338836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241)) (node (node (lf 103364831715468) (lf 1080973874818842696) (lf 103364831715468) (lf 103364831715468)) (node (lf 139100905971869) (lf 16576544838) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726115) (lf 13153894436) (lf 15906726115) (lf 15906726115)) (lf 3522841)) (node (node (lf 88255274414894044026257412) (lf 109962706092076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868501719538221060) (lf 999895883427069960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 958547) (lf 9445804930211334963268) (lf 958547) (lf 958547)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p28882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346c2398df68f4b3e243d24fab81d606027d4c0591f4f011403c4fa58d9a0a142ee4fa38c3616142b185e09f43145426c4f9f82160b0407547818f020354436876e9f3b04cc0f24f9b82e604a40ef483590ca20d27ccc145001e090a42ac8550c0d3e5e137818501693e5626b8f9390261fd241fc83f10de1fd27c8c75f0f2207223b8c85d0ee13e3e3c28f8d817a0512412c86310493e2e3c08f8990da1f4a404c86510113e1e1058288866b0aec19a4f858f0221b43c64f698d963da23c9c7c90f253e0e2c285830c4d3e060cf8f4a816b021c05a4f7f8f561e1c0a14eb987e6011c213840c90033ae44004f4b8a3e3d2a7bec6cb0bb93dee34183349ef30fdc31345098a1213627bbc3cd03c93dd6092807a9ee7016474447638f921d8a3c8c8470f21204e43788129ee30cbc1ad4f6f82a213627b6c32f143d3dae73f84d89ed3146c27f4f67865e09027b0c0851ec13d960b484d89ec7021c7b0c05901613d7e017808c9ebb11ac7844f5b886610bc7acc6610cba13e22b0c2ef0c4615827abc1531e213d5601780709ea709440474f51829a3ce405e8f0c8f0f211c3c34f4f865e050a7a6c5f30bb93d2e36584fe9e93011c03f46a38d461aa43134f479e7a02327a2c1291e8711fc0734e578d3e09640b8859f1cae023a7a0c843102d0f361e683dd05fd10de21884371e7f0afc15e802a9e7b395c2cf4f3b9032135a784c03b1e113ce601b815f01153cde0cc819d05fd3cd61038e389e6700dc0488e570b39210e41088428a03112c04e44fd8a0210ec27e4f31887a111427d4eaf8cba0ebc75746d98cba1b62797c6770caa1b8c2e086be9e5b0ae406e831b05a50cce15d83329e5704a40f04f2983d239523f8c7f108593c9e3ea87f49e4b00ec791c08d1e43116478fc7630f921ff2199c3ad06653b66046875d00e21d5642e875490e73b644394f1d8ece3c6e437883e9e330ea438d83e89e2f12942814f1585d20b940d3487590ea21ca789c19502813c4605e81409e1f3c1c04647d590de1f52786c1411e1739743ac4f0981160ffc783c7630f921f72782c7e310ba1da2781c12d00f53c0606782c68cd7194c3354eff84160a1c17282269dfb37046dc8efb883e36c2778c20d0ac53b0e1d28ef08f6b191c18f8ec28e931d243da82c69df303e4231848e9def3b1c1634ef5996e06546fa4ef38cba13bc36c82f5092d3bc61058295050d3bbe099807a9d53196c7544eb58c8e3ad2776c12901c90a361d985cf04160a32168c2b90632192c1684eeb8cb60c9c7544ee98766176a773c31f07520a841f14ee585e6089a339c65b064e19ca771c65b0ce53b86329862f1ca219a4402ced9100939b610f82e11cda1e723dcc17119f51d363a687b8858f0ac416346d58cba19f436a4edf90e2200276eced1022d3b6e15c8373062e192c1694eb38cbe3aca76cc87510bd3b3e18986531d9d1e8e42887a29daf0aec343833a9dab16a435a47cd8f9a218e43288629da7191c3594ed18e9621a216bc2b905ad3b3e11086690f4621444334ecd85720c5c1694ecb8b5209a2764c3130ca60ac431881f10cd20b14763ceb110c106b607d83b5034d06a60d482f503593b1632586b28f9f1d343e74ec385720dcc1684ec180f210a275fc80b106f214441b4ebd8cb6190475982e70ce53aee32d8645063a19ca75cc8710ef5214e3bc81148e9f1d3c42986069d6f3a743bc4eb58b4a1aba759c52b0ac53ac643887b49d5f1a1c36c47bb8e9e1eec17047a18f9a21943d0483190ea20c2756c06b17ad3aae08a82e11cda1de2754c63f0ce5213e428884e9d4f0de40bf42d58c9e0b521ddc7cb07751df633e86af04ba1aca3a5c74b0ef9392615d8e489d4b0aec32e86870c4d3a8e15c82d085ab0ae416a4ea18492092c6354e498d0e392274fcd7304a2315274ec87510093a6e33e86d69d3303543b9c7d90d73211c3b942cf85720b3a35ac6b90c161ad274bc2bb0d060ce274ac6470d6e186c2a4460d85760cca2a8c6490d6d152e1c883c305c239b43e543eb8a9618342a843e787d60b941f34e65885a024473287e69d270b94179822a9d231c741d486d89d1f05cc746c0850092025a745c3db07960bfa723c8410faf21743eb44918cb212423d8c04b1c8d09de13b82e10f6221943df4565810a012c2258098845b08342b2422984520b9c1164e89810e02ca743c1cf03553a1643687a48e8302343ae87410fae1002741c4d91d031d7c73fc847102939f61f6853d08011eb61f6853d00821002107c57d03d6084410785da8e8b1d143d64e7b8afa111a73cc12501c939de02083ed080207fc73ac7db0f3720843cd47a790de1e9a72cce590f4d395601c8e55011939ce19282269ce31234403c607100e39be43888548fbf21b43ef47b385c21ecc736c8750f7539ae13785e3054d39a608781c49ccf1e94732c86d0eb1398e02b80a49c9f0ed433e8e4e9cc31d643b2c86d0ec9397e08f82fe9cbb21b43c04e5b8f06396643787669caf210c41087609cab07f4729c75d0f3321743cc4e5188c61232727c65d09e61c3c36c4e4d889e177a725c65f041a0bfa724c3af06750cde1d78687066d391e225840c9c8b0e4c0dc83c28ba719742e98e438426159a720c49701fa131a71fc5250a8138f618182b103ee0d341624e3b86060cfc1de4e398a4a1562332c6530cc9) (ReplayFast.packedGroup 6 0x18417f50b58b02111a859c449205142c6026844908fe102a857c7c3101e209c26b4f859f0a0712856c187203a0502855c7bb0f3a0882854d0a5038a1e443b550a788d603b2788c1871e2142960c780a2a147124c23450a180ae427e0c3814d213b028c730808aa13715ac2df859ca13301440375085a10a022a84bc10f00dd42560218096a127113412f809aa1233c1c7ea508f863e089a846c195014d422e072865101cd3d8e0cf84511ec5422622980b31e6e3d8a7a5c4531e95421e04690859e0e10022c0c5810aff15fc313508381ca039c3288ea2a103106413785530bb541fe34784d4a0fb09247f7c57703d23fba83dc7630fe141e62bb87bea0ef15dc3f3507587e611242234f439d66176a782c04d1e8503be20c8f051cc503a6077801901d141ce7af8fb31ea941c609a81e6a0df149410385590c7220cc4108540a0db0eac3e45065a0ca022a835cfb3011541a60b684731e11419e3ea8755205b40b47af4f45809a3d12832c75d0eaa01ba831c195014541860c2905f88a63d8282ec47301a9416e3ad8090a0b3109c03d505780b2072c0ce819920ab38ec03c487b8ec21d643a2876510f5414e23983fea0a31cec825504f84be1592826c68f0b59412e3ac8090a0931484823c7390e6e19f436e43af875e1a1c36e482d8a8220b43f5504584ea3be2821c42f087a16c2820c0b100be0bfa81fc47f082140f62be85f10b6140ee35c80d8a0731e1c216503787da014c21087470fba0ffa81ac13300f140ce2c0857f1cbf11e423e8626826304c472f50318ec6022a817c41d1ddd40b601d84211cde40ae0f98400a053011c23f9008a04f3f0c3f050258c921aca80ad01520413fe601f8ff8a0471b2c27c5021817a055c0a0501f8eca028a80ec7870ed6028a80dc5e304320aaa80cc7670145405e0548e59047d40567c58fd4a027007c03d501183d208fa807c7bf0fa540363428626a01714d42065009884e102a803c44510b540162b881e920071d1c3f84fe59fca1002800c42f012d3ffe09980809ffb1fc43d78747047e013c13780ae9fa30fb429e84211fa13fde7fb823e9ff7204426b4ff98b3a391c7ea4ff78f5e1fc27fac44b0096025a7f9c3df03c93fc641588329fdf09d411f4fed84de02da7f5c3df0be60aaa7f4c16d006e02427eec04d08213f562398402823f047c71d4fa59cba3e940a04fa79cba05147d2c0110f7d3e8e1e48fdc9f0300bc0454f7b824a3e9a7a5c2811d113cd602880a29e1b0a0422980b49df301440524e51832a3c4c720c009014538ee111822505fd38e602887590eca029243dc0a5001608fa438c02f1fa9083e21d820e90df184c7d1486d8cc23902432c0371e191d061f6874090bb114c7d2485b889e3d2a42cc4531f01215e32c8ef890ab195c79a48518cae38e22adc6570ab5156632b855887ff0fb41ff440387da100a1fec3ed07f910061f68400891b196424648278cb23942333c6530ccd19a63298668891f196424746c18caa1b02361c6550d851afe32a86be88370fbc20d441987de1062162c2b105890b2615882c8882f0fbc20b47d1871e38ea3e4c2bb1ef51dfe3e8877e8f7b21943de47478f921d1a3d7c7c90f5d1e2e3e4878a8eef1f243bb476d8f921db23f3c86f0fcd1cf6437873c8f2f21bc3cb480d904e2032416c851105920ae4388854904321c4415481b904221ea3e3c8210f8d1cfe42e873e8fc721743f147bf90da1efa39dc86d0e751fbe436881a8c0f216c30347ed90b2181a3f5c8570c0d10b63f6842c8fd31fac21647e78fd210b23e0c7ef08591efe3f3842c85c31f0417047bd8f7e0b823a1c7bd05c100563a180148e7b1cf400a47478e8e005239fc73f00291cee39d80149fcf011c2064501810a1402797c39f1e5d3bc632f8ef09d37197474d4ee78e363b9a748c65d1d2108b632f822c815f021c05740b7810e02da19dc2bb06750ce615d83388dbb197436e46d78cba1b5a234c3f508d1026e042809a813b021404e4095810a0252205c3f308151b6e32e86da85a70ae416945638cbe158a721c65f1c85159e32f85668abf197c2af4e3d8c7638f2204c3f3081110461f98410881f0fcc207440d87e610320f5c2bd03d502c604380b08133021404c4097810a025a24bc661092d02ce22980b28ac318642b048478e3e3baa3d8c3f30f61207e423881e9e1b054c05e8f0d01213f963ea87529fbf04947d4822504463cdc7ef81dc9fc709e417f4849904221222e4c6bd0b9107b60f680d29fc30a042ed4fdf9e6e021c1e4829505fe017c0574fd3824a3f4a7eec3d91fad3f6e02b83ef0ea61d9c3f0806f00e2028c052841701ea0e741028fd48e8300ec12b853d0e813f663a9876700de028c085818503bd3f5e02d805d05fd3f4e7e980e69fab3d5403783111cd93f4e00f80789fa310047e7ce470b393f3620f803b1f973f1422d4fc9805e3f223abc7c90ead3f267e280829f8f121c08584be9f8b1fd47e1c75b0115020e211845a8103020400b80829f831a7c26c4e6f80a63d52141c2e10c0e39bc3de40b3810e018414180b29f7f191c35b4fbd863203927ddc13700f13ee61208fb78e8a1e223e1c2e10fa21f0a3c1c86f0f053ed60ad815118893ece3a9875b90de1d6a19bc2bb066d3ec64b389730dd625ba40ac815108e1f627d7c6850db13eb634f859e9f13)) (q (ReplayFast.packedGroup 6 0x45ae8b5916ca337466c3fa519d80ae10628cdc75b04a20232868c14b21a1466608180fb00f5465e01d91369ce701ec03e820b1ce5465602187a0a3271af4275519184b6026a7dcc26f1f713cf679e8090a31f0f4c154518d80ae105a8c5c3ef1b1546262bb85c8a30f3e3406c834709b5461634f84daa307205426d51818f162062093c12707b2079a8bfc3ff102a135a7ebc125008a0f241e983d921063f5c0609054a2fb1134746517b9e3e1172438c02f00a23be40518f5500de0e74079820510e145e620f8b64a2ef1fcc22c5175859603928b9c571048545b68b68d7f0892112c6d08d9318be11643fa87f30eb6204c0ad808b011e136400385910f7d45be01b816d011545b68b687f508b2364a8b6c3ed0eb61f9c86d8c5f089a15c46d0516b87da10cc28385130a22366c6948da522da116c3fa87f30eb61e0c3ea876522de216c6d190db0f7e317c2b5916aa2df06140cf8ca90146000400483ff099e05028b6c5111b4a144c69485071b3614141f6843322da2fe47b181331b1632a402b916f030a028c3b387690fce1f8c20b8419090e16ec8118da2a2df3fcc6b8516d886610bc01a916d22de1f84654819f09f6121c6c5917180a6105a8b7c051006a2cdc599916d0ea61d9c736c06f00e202940518311040a06440c98e6ca2db0fb43ad87d50fce436c2008c5f0b1245ae2268da0a2d33c9c1ff50db82b6400601d808a9e23043c0a580bd01aa1dbc72e8f1093c301ec03e80fb1c75277e02190011ee5088686d8c5f22d20884149828113d2179c6d1422198be45a4122808f0eba1d5486d8b39166a08842f185e70bd6368c6d280b308a63a24027805f00b23a2c5fc8d8b0556108c10c8f548443277c122808f0eb61fd48b589e91d120a7414f845113b6278422e845b1b16366c18582050722143428784230441436e62f90db22d145ae02c8bf91f92362a8b4c25113b9436e2c382668f43113486d45b788a63dca2d7c5af086a16da3bdc06b1d9d13be33e84ef1d211a0607a8307022a1de43bd8e9d1d6212342ff82c6844308843d083c28cff19fc3408446a2cf0e7c35f4285850a067405a5165883e11628b1c6310cd145860ec837107c9457e33b86be9e0318d418683511e01457638683b30b9e3a6a768c62f022a3b443334f2d86fe3cb28adc62f0dda44f28acc0cf0229455e37c830f0cce0efe3e683bea2ab116c89580a4a2a715f42d951518cfa1b628a7c195221a028a8a6c03904ae02328a5c5f108a6176a8a4c50708ad202622c821b01ea2022726c6cb1c99451e88e8082a28b059c7e28b648aff14442f4845688d311a42bf51438ad21a3c2d948098a0e1444302c5ed109a20d440485590c0a12328a0cff110a91e8e3d187b68f3f087c3cf8540a27f067c0f24821888a16c23cfc8210f3d44f633387cd0779425e0189096a27744e478f8b64a27300bc89bc167011504d65b08458824304d409082fea047113c8115135885a39fc26a457f8b6e16c433f857ea0a309240f49050a26711440cf80b0a2630f7c0f34f9f87be0ab205dc41d1bba10a405d8f9f1bb636a41f78e8f1a7a159412f91291bc144be421859ca03f407c3f9512d8a26061c8918458a2571db43fe51298ae2449e5b291258f7e1fca891c7f30eca3cd27cfc4290176376c6d48c0919f60fbc0298031209e37846bb8e7d817a401239ec0bd0e7939be0c380a296cb144c22c4b618eae1ff211fc6cb09f902ee214841d1bba3e7c00b802d009a31cc6048ddb1b5233ec6bb83ef00a609240f48e7d011a1d843ac875d0f361d143b287df0e761d5420c80bb1cde01bc103821d018e07fc5b085770b7e08fa5b0cb6516c2378c4288f4b107632cc3e182731df13e7e214841d224611fc208853518e6376c60483ef00a600bc6bb824903d202343b087590eba1e6c39d875503fe02e47cf806e9e530924794506b80a600bc835512398e6376c6048cfb07de00bc02991211fd21d646bb81e9017a1cea890c2491aed447e0f481fca23b1f8c3fb511b8afa17c4140845301663d0c2d85119a0f6023288bcf1f011944560cf8f0c9cfb116c3fa875b1cf9444e2b8907a9cfb3d7c7f48bce8f4b01043d28e7ca2231d94878510f8afa1772886c76d0fe1442e3278ea2a21340e40a251078d1e16d2882c10b01d5440e23f80eaa20314d43d84e75825a3ea21cbce7503f909de1cb8276a1ff086415350fd9fc6068e0d180b0a1f714ac31350f98996132486c50f78eae1fc287ac0410a7a100a43bc82b10ee1afa879c5710f7d43c602b80a2a1df15c43f34f6188a206947b050ed8ae208fa874d0e907fd43ae239905321d3205486250e78612199a872c2751cc5438e3d28400a1c30354004806ea1bf02f485e50dd876e0aaa829c03f20a528f63f784e8947328a451c84131479436e12f8098a153063c28590a8a1b3150c2a28626a1af431485290d58eda2062869cfef1cb2398a868c03100a2425c3a987831e2140660c38f348e7b0fbc02b81870e7a406200ac7870029395610c85351ca9433e16081f8a19b04dc09182fe9f7738ec7dd50cba17a142c72e8ffa9fc702c47f18e88a1930c6c16950c78346069417f4fe387623f8a862c50b09ad430e3a9875b1f0143060c48f50a17f0b940d550bd831205020f6c1ed0e7541ae0af906b212d42ee2bb823ea173114c05850b780be) (ReplayFast.packedGroup 6 0x49be2f3845aa4db0fbc3df526b8bb617641da858524d313cc36c52678a6a102281fc04d207d475626b8e7f23a9448e8918b64872f0e5c2005265a0a60452927c50f08b148760c7850b243941b602c8f4a8bbf0dac83645d98bbe10f42ec4ec7a49e3b1c8da5109889a02722eac32f0aee44222e8c5d10baa111a31dc63b058d3ed60ae8fb4a193138c08d40e18ca203848645263841216fc42852618c5a0c4c333525f86ae07dc162525d862a36b292dc065045549663b0808ca4af12d407250e781ea04521dec3bd0c62439a92ac62b0ccd494e102821ea4a318dc163524f8c620b12926c3172497192c7514c4f8496313a924c6770d81491e31f877ca1cf1f34873500ba016447a922c36b1d2d490e43a86be9cfb00f473e423d9d0a397411e800f0289394e72981fea2af18ac8ab5241a3523c2c047523f8cf61b02861c02f00a2430c03842d586320b5291ec3a707c90b4e18e82d2a4770c743228ea2a47309bc1554ecd8ca2038c76652378bea1aac2d95235907e167a919c3ab0c1948c612e85b2846708cc11b9002a45f094404848a1914a22840154f03808a3c0a90ed21d09d1208e3b68822a45b0dd41f3522b82ce023a914c0bf01e60502913c51308b93e5e1979203001e3e5a909c4430bc139a60b18e688e93014c211921301050c6e18d82ce8e871d0c31d8748839701644ef81cb015d3e9e19785771f4d3e4e7c984d8a3b73be41028051014600bc03780f3073a476a912d12508ad488e02a818b0145488663d824d1bb1212e3d7884aa43f14ac2af521d90461db4051521b849241f47338fe8a433042c28281e4a42f0b0c509521580a2116c909cb6100e148462178098a41f061c0a1520d80b208941118f37015d482e2558080885700442159203065e48263c492078e8a090a902c17704b60252901c32f02ba0512900c0c1023a03aa8ffc50708b920862198820a3fb414c793857ea3f70acc1cc87c2a3f3063479a4fc78bce117220bc75d0eaa1d643ef805300de3f1c20b51f78ad615d4416508180ae1d943ef9081014947d62b8824f065e10b43e087870e8a05140079172a3e71134130809aa3e305440a050098086112c80451ef82d2142c7e04f979cba3a140a18f97047947b641f859ca3d700d421283fe9fe300ec1ff456f8a4a15bc7f88850a3631f7c3b28057231a028c24391b0a3d309f413c81211e6e07928f3c053083147963d98f00a3c7059c818c4d9206220628d1c6ab0b5d45668d1808e84ef09dc12142db860e456208dc0f9104d044e08d82db02254786225840a9f9700dc7e551df9ca21d628eece21083e38428edc3111d5547660258410826b04d403751d780a6108403751d58ff21162790cf210115474e2928282a3a30c841f251cf884a1162164cec7059147360ca8f34a397094c0484dad8c5e199a6b9c6490d5d29be27983b50db529ae2f58dac94d3280422a89fe94cf09441268de094c735cc6354a6194c229bc533833f14d529865308a69068e298a530c34306a229828e4c3370bb93f9601a8fe5238f109401a806ea38b00ec04651c3955e10945b84e519cba1d9472851c18f0e1fe28dfc5ef22a5416e3cc87849caf423472b87670006416a842c03b21090406080802a9ae736ac1298d72a37b317c29e8c9481430144050454b840a152a8dcc057015146de793845aa36b18c487351af80763c3c1ff518b888a10ec8b5c65f0cba175a789c05100e1395e84688599cb63c4a2c6c019002e0422110cd93044234a428991b50b1908868b58d7f089236846c988591b46179c8b58d7f1b26395c2838d9b0896317c1108ce722de1d6c3fa845b231632a47b18bf92357108c6c5518ba2d635fc2258c5f0442339c8b7875b0fea364c72b845b0a2236943ac918b2356362c6b8842317f204cc7f94859a2d635fc6c98e570a0e366c2888da50896317c1108ce722de1d64219885b10b246ac6544e57a2d635fc2258c5f0442339c8b7875b0fea364c22e916b1afe112c62f822119ce45bc3ac8e5d089236843af8e7f236a13647ab8185017a1a5c6d28d930866179c6d18d7110b63c346cd8f13195108868da918b22d635fc2248da10442395c6bb8175236e1d7c73f91b909b21a5c8d751bb8ad61efa8dcce571aee05d4110918b1b2614448d7cda5025246ba72bc22122d635fc8da844b18be11246d08d930866096434f808f0ebe39fc26c85110a0e36946cd885b1b4615ac2f38e56844345ac6bf91b50896317c2248da11b2610cc0c2822102ea35dc12c869f011e1d643af87651cba3e9473f81410ad613640048da30a22141c0518da51b3621646544221844246de8da918b22d635fc2258c5f16722cd4045802f17f235c40928fd703cd08860c2916b1afe46d42248da11b26112c3ac87651cba050400480a3044232a28dad16b1afe112c8d9c15b18bd117e22f859d083a14d42074f4d8d963d328c5d16b1afe112c62f815b0a0a16368b58d7f1b26112c62f84491b42163426c91b30eb21d6c3fa845d0b16462c3df51b38116023c00385970b22449422e458d9022206473f87630ff2022c047845d000e16343df516ba2d6364a8d8c18509f546be1eb81e0a35b39040a051ab9cba1d940c280a3001246a60ad8140a34f1d6c86d51a582da45bc8d1ce8109ad46868bc841f233f1fd43ea9052a2d745ac8b6c41f1b15))) (q (q (ReplayFast.packedGroup 6 0x1fdc2b484570bc636ac67981731ba6061427586bb0bae154c93f8dba9ba702c400f80e5062e07726d5c47302ae135a602c5211eed2ffe059845316aa0a145ab8e4b23d6414c2358cf302e603a404a82cb04c929fe059845316aa0a145ab8e4b0242067c28e81e507ba0f446e986b51b56183453f4b4b87da15c487787bf226a1fd43e984570b260ff25a4cefd18d22d246e68b4b180a179c1f691bb0fa61fcc829845722922f342828bff025205cc0cf81de96973bf46348dcd16923d8c97c83ed1c7e371a5a4d35f180202cc02c81330086417c03c818503322d2428393030fea207422b84eb0bc64bdc35d8b4f16a614841e68737064e42225a4d05f030a3d8c5a58b491f164d5a9afcc0316ae2d5402c81330086417c8448eef00f2061418f83191f164d24679535d8cc2197427e535b81660a1422982b9062e392a9acc3ed1c7f38fc8a4535780b204cc02180791dde3d8c844831f06324d2468a53558aee07a47fb53538fea441a9a8d0770fe94d260b9934894ff144434d832f14fd4d3e80787aca69b1a7c0ae84d8a4cb203c3bf9264a503014c01a928100e14cbe1f690f2a50345c420c928101ea4cba8fbc57323ed4d2e3888e9aa693079c25580e8a68f4a8c9a2c65b09893bf677e8dc09c8f100472385a0a25303040154e7187da1efa3b9c47108da39c223dd0530ee64172061c47b01853bf677e9128a5ff179c2b5853d25fd4d0e2f392eca683121c8b8533f8a264cf69718456a25334dc8948dcca67709bc2ec533982ba3e5a894c3ed22514cde24986268d131a2419c5335831213aa999c14f25630cbc958506f80a600d43fa87f30fee1f543ef875523d610048f3906f00e14cc60aa8f8ca147414c66b40c38186428a997c8271d7e2152996c49320453d9634f8f64a6571b4434640c981921cea433c83710cd4ca61f687e69c7f15c489248299c7e21444188828a20b071405c9104872f07a41cb47a58f4a4c02993c1851f150e5e29e8396a64b0e9c1ba83e0a64714f46945321808214f4766531f86a23b1a97ec53d25f94c7629e8d70a6370afc15c80eb15e94c6600191f0a62f0c641bd82cea62b088404c5313807e11cc875503b8fb20b0c05e903aa623493c715530f82f20252986cbab21990476022811d0182039a985c80d104d4c2607d82fea60f04740608108a60b1fd4981c3ed21dd4c062b8824b20214bfe1258ecca36f46dc3d652fd8ad63b3297dc15d23e94be62f38dcea5ef17ac6e852f58a1e115a82ec151006a043c05e905ca5e7107c64152f1972e107c5c252ef8a06129427f4db582a2135a5fecbfd084236d27fdd26d0a16058c2398ffaa5db4b8c91352eba44e4ba67d287f2a5cf40e486f52e5829e47d277ec3f91df94b8e8dd87f2a5c3380c2108c16a5bf09f405a92dd874e0aa296dc03b02b64b54740ce810121068e02f81a2a5b3047c6c852d784922cba6ccc2491b314b560ad84d8a5a710a444d52d180c23f8a967c27d016933460b8816d19a14a4601d8159065e4a4404852cd8492362a965c27d033a02ba7c5d0531f164082964c47319cd3ea60928fa882070a0495382850afa114c2f885dd02060aa430f83df0db13c1e7839052a58f445c22d4bef8a222fba962c4f309ee13026b0c5070a223582961c41f1aa142ee0f490baa18b059c862508d885e4232960c5f508a20a042be8f7ca57f4a4c92752bd849234a295dd0791c454ae61248d92a56f092467152b5825a3ea4959c22521fb114402c90fca56306240a152af85720aec1c552ad883e116a955c50f08b943ae87583fea55345ec04552a788a2067c05a52a587461f22820c33b0709186e305861b0a99392e79b904082070a04229857d22963d2c2ee82a7055202d408183b5063e392a951c661020a0bfa950c2a705520c7c115529f8c8e1532793c4011e4e441a94ec68f0b5d0e5e02083969f4f05747d3454b8616152a828c03920a1456e187915aa06f00d481b50ad82a242b280ac03f202949060ad92409fcb10947f24ed1862a3b42865c15121954a0e12c92829d8f0c24763525f8c66497a907c151241d495637a92548857004c2154f1180623c428b0c31722c1452e140914aa0d30fb48344fd5807e3f5293ec44d24f948060229200a47f0e6c91f51638612458a142c4530509428e26490a29f9f055c7c64ecd9f9e10021b8c3711d9949361b9924ca3c3012c8f051d988964762796c64b1e594a6e3208672a11b10f42d94a518aee090a527d08d1cb6051a512ca4f144a1be45285299a526116a94bc3d305594a567d181e6a5273c9c20052918ec215dc903528f84ea0292946c5c109d54a2e09791749e17056c86d8f0b25130adc15981449dd33ba42eb5091807642448b752878a221172942c3ed1e111d1e1f682b7056a0144212803508b61d1c3fe45018096140292cc74524b14a0e15982b102e21a7c1ae528180a6471a8cfd19f16c949fe21191e6a1d73c9c22b411f82c643aa02dc05b00f6047c03e405b80ba016c0988e3b010149f61308098a4f705e484a4f75808a3dd2783cf071fd149e69138f1f24553bbe02c8eeea4ef01147e9527584ca1592939c41f0f5949c63cc87a89fb301447ec51078a0e1162870c05121493de61fa8f78a1bf052c86f4f3b89b215a488347778a26109401a8473021e058c79d87570eee43828f6d1ed0105) (ReplayFast.packedGroup 6 0x2fc0a1824300de3b641ce857b0a4e0c441028282a70f48ec26351a384ba468a9bfc23115ea4dfc7108af51c224e1601d808d0eba1f5c200875b0fea1d643ef8765235e4b1c94a8458a7071d943ef9294a7030e8c15550bd8aee42f29bfcaf519913aae079839d1d5508c61268230a6f31a6c26e482184922cf2234c82108d108c69bc82310076465c8508e02a6fb061c8f8520b84922cc2890c2491b1908c69bc82312416448294ad3691d7d3f4e092804500f23f4c94a520ba6fa4ae27e9c125008a482c7e9537da57a05d409283d303ba079c0c2850508b21fcc3b290f125994dee1248d2aa60b178c22b42318462465c95c529da53a13627aac2491b2908c6890824500764de49828401210a1f4c3ee87d70eca1d5c3fb82311aae39ac5f442318fba1d5c3e987650292091401d83d304623d5460b423182ea0f4c1185305a6f64c141248bf8a60b14d412482451e160fb459b8221260a40f483b8da2a6f72bd41248da0a6f3092465453778bc6116a795c2491a4d39ae0288f1308b6029410c8e6a84631f4c1f68f2b04621efa795c7d70fee116428287d30eca029c0c28f2aa6eb06548c95373831e43c29b8c03b21414cee2a9933a9d7f46748c690f11cc608244288ebf21914dbe1d485dca6d709e413e90cc84f709ec9b54bfd857e2ff285ec03b21794db61ea82aca6d709fc17f519796ca3c7e78f9196a6d3398c2df919ca6cf1eb43ed87451c7d4d9628d90229f6702343ad87f50eb21d947d98f35036e116209fc32f22e6003c09f536387aa0aa2970cb4725c149c629e930124e2447a9b0cb971736392a825d07902e2412a9afc3df0a4247a289fc15319f50f66953827d0a3a067c9ae913300c211440908e4b07b244fa9adc53d1c8d14362868456a6b330942108e14a6af14f46d253538a7a368a7bbc7450f3614f47bb53498d6a2922837d00f20a52abe5588aaf05fd3d5602890991eaa042c10c81dd20de0a8a9a0c65d0bb14c762b88f770bc63b3298dc51125a94c2e971926ea60b1d4c3b38870a607141422c4839a61620e297ec2b905760e0a7bbd3011eee447a91cc0911e3e115a7d9cf5f1f66426278dc7f51e3644128c2c65b0cba1cda8c0cf071a1d213e0ad80908fd7213c3f54af584a200ec57a808ca2d31d3c3e583c2a26b09bc7d051058ad6179c2cf50cf8ad6179c2ce50bd84ea21ee43d808ca11345a422d5087830a3fca837c18504de0282833c53d0b413e861978159047a412a7bbc21924713dae05e85d49e83059c34b8fa096932d240c491049e7b179c963415382a6399277ec50b09b138fe1379300815702ac6e04dd38a421cd26dfc473230935be06081aa99ef0d943e44c05a3761d625ffc6971e790326064806e97fb0ae40754b578a3608fa5aad0cf01d52d260a690bc8b1b12542c640ab8156107c6dc4b47883e10946094af5a65e1d6253fc7f50fee419c83746178eb64d4a26ac6090c2e196c24284c2815702ac6e6825100764c74843432b8a263c92120ce2b028f143c79240ab9dfa29fc055841d048221dc5fe40ab81562bd4120832b002e02c4229814686572bd412081471dfa29fc0558af50482114c058801f059633b40948173012a0774072836f04c90b2e1f69053033b43cc3e940ab830a29fc12080ab00923e2c676414787da051a055caf504820fb405581479ada13ec6e240ab830a2bd477e8a7f048202cc7c580ab006a2d246768173012a09945a3819d030a3cdc09082cb07a2039407481e7017211ac28283ff0fa61f6472e8e7f028e1354195868f070d2d2615f8b48969710d47474b4985722bfc57bc12902e60392055c1851f1602cc57b80ab182e04cc7778079172e2e6c79b8319063e4d246874af78166114c0ce8f731d122aac5568bd3003e392c090817301ce0394235935b05962fdc87a81e71bba1f64282815d0d3e3daa57ac2411c4129fe64582419dfa31a4120841d084a29fc0218c0094ff3bbc6004a6b9b56460481045a39e82168a43bc0431ddd090677e8c6904822d2233dc5e725f913ee2b5934e8483373412084fb07da4be471f44fd82e6025227dcdcd048200d41f6867b0bce4c1422b850509f6067c89992a700c20a241d984fd090e4c0c3f091711b7119ee6e5819f0a3a44cc9538dbd00c20a2487783b30fc24d0427e45378a0e0f3682988151b55090601a845314fe0f3400b913301623a240c2826f0a6e19ec2dc82408cf71e946b74537806a4d6427dcd6f0a7a092c2b88ecc879b29fc27d93590bc614dc02f801f01660a1422980350a0e19ec1e68b4b08d611cc98d812915e919ee8b58b4b086a11cc7478af6879b04842f583ed0ae22d2c3df846b08e61f4c40884010b2613640a480e7079a33da27dcdc70a6e017c059828507da067c28e935d09f62d3c0908c0503be05240bb91f514d513ee0cf851d26ba114c14280b30a6e017c1f68b4f024230140ef817704ca026421984fb090e43bc3f087f522e2115c2888dbe8a6f114c2dc8035226602c4744818504de371c1209358873705cc0f342418bd6141c1f68571169643bc3e087bf08e211b440e87450fa613ac20086550a6e16547fb8241056a0e6c33d8876879b14841e681e694ff114c53f8017009202c40c28f8b19e529fe059828508a60fb45ab8b550242392c53f8dc90a0e2ffc3e987d90fae1f7c3f787bf1cfe)) (q (ReplayFast.packedGroup 6 0xa8422e8a2313a61fd40dd8fc28dab090420180591d12114411682a7044a091421e842f007641b450485350b6a410c423924b0bc60a842fa85130a461b545058a23148243ac5088a45069a0e448ad4a0982b642123dac24514590a9e116824500b23a242288403054e178c73a824114123c7c22d4241a57a08b602c8e8908a2100c57a822d04823882116c40300760fb4836822d06570cac89a808c845b04dc53a8077044a08b40228059015e06147448451080600ec6ab8e9b214603fc2f1911714d903fe12e82a9208642341d383790f6a06ac07f80e4a14709742fa93629d3700ec044817f02b6420c04880b90eb239748d44a759cea08b6116906d08060cac8dc4a7385d242fa538cf07199d29b66b08456944f1f5c851422d80b208b405744d58bc64b1a120c2411ac508b60c2886519ad04de09b822d14e2288402c92cb07f2100c7ff822314da01ec00c8147044a3dd426a90bd1c76042424c82492592289a538c137045a3ffc0a38a21241929b60a381311443092459a40ad8332016483680ad14423f8c5d891e9160908b609b80591eea4b2c2018af520da04cc7ff822504464ae47ff828f052a29b4836822d14e20a5c539805925963d8c74d8a690a421b6c53a85bd0de238da74dd06d1ffe08b41478a71052e29cc111822500b24b2c9b08e231c422e6c5cb85bd211a4d7c74d8a74a57300ec1fc83ed015e1354510cb0323d22eba0a3c249167104de2018147026e4b6495e829504fa09e401d92b92586274451081bb03823c8296cc137028e09f413c80812587092495dcb39166a43324fbc5f526d90cd685d8cda826f051c13e82790806016478192bb258600ec040813713fe02344fb829104ba1d745108335059e1f5c50a8a0f08020cfc0fa8d76a577051c13e827908062bd495d92c3851e27fa95dc08103872eb4986414780b23a2422884031e06051c0e18245257a28b6504824919ce057c79c90850eb614d43fa93772085282686e92b6838741b40e1822d00b23c0c7448451080600ec95d92c314123c949638a2d0a1e16fc71652c39e0e335a95dcd572373343c01d83ed02be46e20e1c0591d121144057808101f6070c12282a324530e9c0d550dd84924b620e1c0591e063a2422884032452070c6878f250a1e34520e1d22900b2020408580af030a100c01d906d02be02443af879125764b1c0e185e321b94aee01d80910eb20fb495d522980b23c0c66b8fcb88063c1a0a3c0591e063a24228840315ea41b4914822d028e3d549bd8a09145a346c719815f0b7e3f2a914c0591e06100c57a906d2452091453382a705460f542fb52299d1211440a3c03b028e358c0af80910eb61fd49888e20828f344466c81471a2d47a62bb81528807100c20e805920da3c0c8f4826f007648a420f8f312586341c7098d8b2503399c79c52299a1e355c6c98e232572057c90cc0911ccf399c85d51e9883a016478184031d1211448f4841f2586341c8608e0aa3d3016420e8f03080600ec1f6906d1a1e355c0af8f312373024489ad2bb0eb129a65348a06a24309448904f5584a23d5219ac2bb066a184c8664fd3a2f60232201c089080610741fc92f11fa542f614a81e5268e47a27e9cfff0446089409980591eea4b2c26a80af052a06040ee440388063cc695c841f2599100e1e9841d00b23dd49658af500760fe48ee825d25e204cc7ff8219044a088c26a80b1015e0774217843d052e05242d880910a6a1d843ae879b0fae100c88f92c889ab3cdc95184d49db341e47194e4190ca346a1bdc37b01d536ae0c38e4123e102fe05f8dab1db23c1c68793851a0d3b6605f90690492339a6d5c0bf1db1035682987d91cfe1ae42398f8b017a36ac0c2921901a93b668348c9c97332bd48348d1a94ff09346ee4a5f94be07d4532457383ea27ea033c1f90012019c069449389263cc2118d1cf00761fd43f987f70eb61f543aa902d14fe10041ff8e710c7211b48fb40bf846215cc05f47eb82b639422b9cf0b15ea00ec04691af0eb21d743b287df0fae10043f58e030ae643c4731919d231a056c728819104e220e442847eba35e00ec046875d0fae100431c875907da4b1c9c28f25170e144423690bd0f7e17b4293857b0fd515ce5cc803b07da11b4238815b01221d643b287df0f7e46748c685730aea17143f691b9101a065408d4eab830e3d3a5aac31100a23be405182051d5502fe11880bf008a00ec661832b1942049476c8cb302e202443b087590eba1d6c3cd8e5d0fae1fd41ff846b26ee3f4c10c8ca9240607a405c8b549fa72bb4574803b00f23e8c89a82aa9db34dfc12e80bf15da2ba4022812502ea0f4c7e98a5903ba3b6415483b11c76016c255811c9db302fc0928a590a0a4dfc66183ed260a17c43f9907919952bae022811d01da0afc17f4a5383d24a4205fc2310076330c046875b0fea02fc5b28ca0817f4dfc6618bc7046200ec046875b0fea4ddc3ae87d7080214d43ac8e5d235e2bac7858129220e331428e815b14a602fc6594a53836211ac062825d02ea468c0748ebb14a53a0601d81711d020a0a52cc17507a6079a52bc5110d361362529ca5714a6296428892291da114263bf811485071a6c284424388b649fc94085bb1ce102fe0ad91af08da00ec046875d0fae100431c87550eb239743b087451f42480c197800f0012) (ReplayFast.packedGroup 6 0xa5c40e86d51e7e02b456a90fc8dab0fdc21884430b664a7c2d840ad87f202b436a8821191520760228059016201d48cc881c865739d4060d19500ea03045058075026e03048ca8059016206147c58c30818304dc8ca80750182068c504832b044a2072504d195144d14be1238c708657016409b80b1030a465403a832b1f1630e2195c32b0bc601d48ca852e865704dc06081a301fe09148ca807500b241b4156832b15b62b6453683cf1fc50cae03a919507f203fc09b8f7304f209f406081a30656100c297c52f0fae1fdc22b8513189914be0208a0907fd0cae12291950bea29fc14a8a71065614bc71d4a7f8bea09143da82ad065614bc74540c1818201d453ad19519151ea61238ddc818341b403a9195026e3dcc13787a925e6208414b829504fa03fc12283f9018229c68d186ab05aa186c82047a9826e3dcc137919500ea41b43d48a271043325c201882094db091c63a47a980ea46543da906d018114be1238ac08657091c561413787f204dc73a8059232a28b422880ff048a01d4836852f0bc617d414b80af1916061419587f30fde313464b8c8f1932143c8c9452f9cea088c1128059010e10e40228f3f0a5e09f496e80ae826f1ea403a9195191601d48ca906d026e29b464b413780ea465451384510bc617d419587f50f0604da536c04100ea465451380ff048a410c29a840114b31f4c424c3ed20f1208619587fb1092323c8c48c98903b0164568882081ff465403a881d1ee609bc62f807507da41b40f480fe94a7010487190ba903b20741fc8059010e39d41118a5304fa28f2529c075232a41b440e8045145a04b473a822508a2325c52990a302fe420c05c83ed18e605742ea4a5387da323c6268c8b193215dc3df85e90fe64bd251ec04508723cfc112828f052e14ba40ec81d232a28b603a8a27a5e6322a505cc5d083e316a504c4731879213e28985071895207603a9195103a3104618919f18b920768ca807500b241b440e8f73016209bc0c2884f1f1630fa427c3ed26a9207603a919508a22824836884f07da207413793549413312461c811f1911207602c80af030a41b403a919508a2213c1f68a09186e30ec61781e90aee49b428587e70fe63fdc40e928d25e928268368075232a114442783ed13ef15dc837484f98a230fc08f8c9090432b547f147a9a32a184e03a8c5e880717a464c438995a22b5471d40ff81fe325a19dc57725cd0cae22b832b25ea145c649432b98a614346254137991e30f486f8c4c81830fb461e8c4d192e31cc05e814b0ba902b66b781ab02fe0ba407d908280eb2bd403a80ad065604dc53380c1104205d47ef4137807641b457a80ad026e213a195c0ad065504de1f68ed90eb103a65db8bb905fd02b603a80ad01d204dc1e9825d02ea4bf45cd8fde826f03a48368ddd14fe388c01d83ed209503a6056807500b2049496580e907a609740ba8a5925fa3f7c282861306760e24347814725b503a605683f9026e01d407484d5054e3d8c83684031bc638b47408e368807100c01d83ed0f52412c6bb47a98aee07a499487f50afe4a446f244d59f52088c1128125008a01649658f6320da17d42908335230a411c79b84b117f903a67d4822500b204941ef829505360a8474480af208642344fb81cd0c36409407440ad80ea41b420184d507a602b468e803b02da0352056c0ad080600ec3d483ff04924b223d4c7d3259a15dc93644d5815a0a9e124824d1aed02b6201918100ea04cc153825d07a6100c01d80591e1e100429a80ad016207940ee90430a0a05242f19238815b100c01d84d5007609741e983ed252e0aa411280ac854f3f2c8368d1d1f960a9c673422d87be08b219ac1330a423fca153c57700760fb40f49291227d08b6290818103cd03fe2bb8ff680eb01d407f826f15ea41b46b182a704590cae2018b98845b00ec04687610e8a368485d8e328183092459d40758182091403a80ff04fa09e409b840307f201648368087065601140968e75044a0a5c14a8335045a4b5c29780b1030a4a8c3d4920b25691ea60b3824500760fe450486d50a1643a4291846b098228b477585ae866b091404483ed13ee05fc0ad8f5d01d10cae06080750806016411692b721ba114499380b0845b01d42019196818301d4201803b07da41b41954075a57a03fc13e827904de04dc20183f900b241b404387a9044a01d403b8297051e0a546ab8b1b045a030419a852f01624a8c36a852314161a3c6b092da941716bc30d929b067613041c480e307091b5635591a30c361b7439a84b70e6108b658f90fc8183022402c822d02fe1b5406090828a5f10e4821908d0c8e153430a852f22520bfa4fbd10b249616ba3d4c0ff04de100c8368e75066b0cd451387a88f6b09744fb422d84de08b236ac087035602c421c8f3f05fe2c345908a5316210cd65388f07066908b601d8cd114e202443b0875d0e8a1f5c829833481ff2bd411680ff26f60a9e7aa912104833c7c8bc40ff845a091402c80af030a3a24228843d085e04dc201803b054e01d403b82410f6a1b541268ddd214603fc2918d9902ce145450490e908d628b42da868f108e3bf42608a0b102128b629a929b080213043e98a0b890e28f2504c2491b211b56201813700b23a240578451045a0a9c12087b500ee01d401d86d5214603fc28985230bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x476057807500b23c0c95a841d07de351c6f78df50a1e15dc3df9176815f016405792cb023a010c0a9813100f1054e02c92cb05fa38ea08ec059015e4b2c03a832b023a31e46bf8d011bd60fbc2bb824902a50cae023842700b502be19580af00ea10f46bf432b815e0cac03a843d1bd50cae057832b087b159412d833b82fa3fd2195c0af07de010c8ca807500b237bc6808d471bee179c2bb81e904960cac744845125ce37d2195c07500b209bc13c827d21da43343a2807900f61fec112841d25ea43f46fa40af887a317c21e832b048a01d402c833b103a3a24057842f18ee011c213807d13c2103429783ad074e0b54309481d80ea10f419d805904f209f440e8c76867710f419d461382f60e0a19dc3ef00b230f462686131d12114419d8c8e8c2701d443b8c788a1b145c22e443d887a01d402c850d0c263a24217845119ce35fc6948d9b008e109c287840b08d64692309c07500b209e413e881d1afd14366c9843d84920cae286843d10ee320c1f78c3d00b23a242288577065510f6309850d10ee016405781851d1210f421d842f008e109c20689e108160eb41da84791c82056c0bd90d913ba16ac346487780b209e413e881c904315dc92c9010903b011c21389de8a1b01d463c8075103a0164057818500ea1432309c6130496094462f46138c26208443b49dfa19a01ea43bc56b18be339c6c982211a5200dc0af85e71e7a3ccc20e85351fcd20863098821044a43f42b5887713be30f464183ef0655277e2f3856b00b200e44ef8e89085e4b1c20e808d1fce1d8429a912e93bf179c1478297140d21de2b58c8b1c06343c01c83ef02a520860238059084e01f2309c613049601d41288c588cf731e412b8d7e8c2701d433d822521fa184c6f7481d84de31e46808d7f2502351a33dc0751bde179c08e861308a23dcc9b58081083a4b1c63c46138bce31e46808d471bea3ce4287917a8a1b219468041cb921607d448f4131826209e40e54161807a058416180d2886f07a4528413782aa0cbc0f48577048e48247c6411f858607fa08ec11d186a00f462c411d807200dc67040ad82d60b0c7298090812b20fc8674075823e0114056906d00ea025409b811d086e34b46d38b41167e363c2b8850d044a43f46cf926d102247bc6bc853784b64c3a21bc041023e01d404a8137023a02b4836850d043238cc9a987ad0fb61e6c0ccc24b223d04de08f8059033102560228fa902e6277c1478094823b10dc08e81371b25143673a811e886f01d408e8137023e39d421b84510c2510de2f3856b07da366c21b8d28826f29643d6411d815a3684056811f1cea2eac03a8d63175a089487e80ad1c5615dc11280410432047c05683ed00b241b476c87950fa61fc41ff878b08d6047471d8fe304fa10bc4ef927b02924ac46f0411d83d2480408e82c102f207e41238de080eb41b403a8137192d066620e8f02826f01d46458075026e317c51680c0823f41b408f84fb0332368a27dd16d1b25066608f84fb033204cc0218059206a0bf496580870c2610e479f8b3920a90bf611182250086016496582f105fa4834725828f242113ee08f8d930332010c08f83ed00b213ec2b585e70a6e333c5788af3086e143467245378086016429b84511ec23dcc13c8613257601e2309cf7300860a3c98a45379a5215ac1f692e71b3513ee08f80ad19d2066408f8043015a01646958b3d167615dc27d8d9d0a1b11440d18f610a1913ee1f692e6827f093c09f4437a24a4bd2195cc8f25ce31320ccc613023f02b402c906d00820cac08f8f63086e066427d853d0f5a1f6c3cd87450f4a092c137931d13be073405744fb9c4e348429b8e30886f107443b419987da13ec08f832b033209e40218059259602b481a8225051e02642178437175a392a0ccc32b023e01649658043008202b44ef80af0292073481a8199044a088c06a81c396122c1c17f411fa0da047c0e184039c460e2620f8e128387070c20183888a1b3eec87e44038386047c195804320da10bc04c824504b6347429e81e91cee0b0c6f141c3823e02b48368e32823f0cac0218059023e107403e8219015a47740e1826f0459070e056811f0656010c02c841d00fa47742b583f907d601ec744842f08a2026412d829d0636070c1f68d571c364b9c68741c38a7a179c20f8a7d1a0e0b0c6ed411f823e03040e18389a6ce3dca0e1c56b0a7a0cac0218041085e0264122825b1c8e1a7c6ee411f815a38841c482790656010c13e80ad00b2100c68d81c3023e135622881a28387070c5d68bab20a9047e0a5811e880702b46b143898656010c056805913be3a240a4842f08a2026412d8388823f346c0208403023e38aa201cd5d0a0e11cc8bf43899a360fb42bb838925ce38aa1c4cf6b1a7d0cae8368075192e28b403a81370182322a116c041049649c209bc0ad00ea325207fc0410cf5030602092fe815b016405692cb1ec6465403a83f920da021c07f8fa9044a088c09b80c115b62b649068a3d1c9504de02c8f7507be135207fd19500ea41b464b80ad01fe01d48ca8f6300b24b2c060833503320e2207fc0ad1ec6465403a906d026603fc0608c9681ff1ed411640c1944e322c2018c8f07da41e43f9850d193102b60608045026e3dcc13e826f00b202c407f8245232a01d41fc906d010e28b41958225052a) (ReplayFast.packedGroup 6 0x91429a8b1508462b6c5b287f31f4e378256dc56b16750cee504814700921e8429b833b1612108c59e8adb1bad2cf65868dd8961328240a380490f4214dc19d83ef1bba4b946f84a099612282259dc5e723d92c1e123901094130fbc2bb8c8b005e364c12491188677051c19d8a0914ff012429b4a0994fe15dc1fc83ef141241ec89c4a099412317219dc421160e0cea590c8770fe92b6e1278ada86770cec0a380490f422c566ee8b1501a6365258ac3ef25c92c3608e8b6486770cec53fc57708420fbc893433b8aee37746458171200239c43ac4147815e051c5f4814719ae051c694803300a60fbc2bb81e9017a400a0a3ca7f028e02bc19d8b09161a30348278c2096231f9c3fa9148961b02bc8d08bd693ff091c4ff4b0988462c1e1f78af38aee449a556c25b0ac90cee057814714fe2ab45798c0d0aca096c19d4af38bce0fbc9a88082955b02bc556487787de41da19dc0af06760fbc43b4adb8bce144c34f8f1b08ad2ab620f8aad15b603045e54adb8bce15ac0418e710fe52ab620f85e715592b2e20f8c0c95870fbc99f4aad8a264c4a53fc147087a01ca53ec25b02f901ce6c98b9b00e5140e23591e0893313fc24c85028c2b1fdc04144178bce30820f6c2511e79051e05781ed082e18546718d2717ee051c62e461598be0904694441783da0fe4057841700e62ab458a8b01028e2b2a20bc1ed082e185420f919f18791856626841783da09040f680af17d202bc02083f908524af420f91af011a3c942358505082d07b60f68d93015e2fe462f84231a5241ac67341ed8c2a07b453e8a7f15574af46264a7f94fa31342118033011a4b1c3b087590e8a1f7c40e927e94fb108c0298a6d187a425c3aa8a718fee2d92536c423227520762df90ba83db07b46ab47a9817a41420f6cc8b1a1e18540b3803300a60fbc08781ed2271185630a81a30f52207252cc6ab07aa428c3da873904f228b6193822a8f531ea40578bbf015e00e40b3808b0eb21d6c3fa8517145a097422483ef184a17d435585b3147b15a43df4a2d807202bc0b3808b0eb23e9c60447a98f52282e0578bbe8f5302bc610825717d2179c93c4615815e18545fa8d7b19c234943d48c588c2b18545058c791a8e108c8358d0094172dbc03945178a2e17a422e47a9884641aa3b7c4231bdd051e210906a80e7051c6f78a0900e6012429b87a881a70fbc2bb8247145901ce505807319aa11cc0f480bd206d01ce5058421147a113412f809b0292014c21083ef1a1e010408780bd03d21cec3a8876f0fa601cc06981f5080128f623d8d109043091c4104a0b87de02bc5f28c19089a097c2bb8099002e01245e98ffb182a11440588185082928266f78a091416322a3d4cddd07de1ea451dc577145b0cbc3f887af086d282e5058f2b02b615dc02083ef1cc9282e7858053084201041f7913902ce1d643ae90851e121f7c3f787550a72479c8b8806f0cae39c42e1810d0aea1dcc2859334941301040578be5177a059c1f787a58aee092473241eb8e761d4484b41a3815e305a0a3c3ef03461e940a381eb009214dc69489e1a5ca35da4efc3ef180920861978436828f1e9429e81a3028e012429b8ddd04aa15ac34f85a11f4e20f20a3c0af028e01041f7882117791e960d18d471afe1e94024853707de4b946eb4877a5ca301a3d2c7a518f200cc1f7882184ae301404647a5815e2eec01c825707de059c602809083471e940d1881d028e34a240ec0af17d107ae57a8c5e8347364c05781a317a610840f541a38346051e2108146834714f4020856b015e2aac1258ffb1faa3fe460a87db0bc6179422881a31eee306c1ed92d11d151e966bf8d0107de18540298e7c8c2b02bc6064415a07240820f6c7590eba1d543b8806d017a07b20f5c0af19c62f4c0a3c53d0f5a1f6c3e987a50496210c3ef909b23cd048e1978de0815f02bc091906d1761048e091814702a7011c2138eee828f048c0a980af028e2b520a9c0af0c2a182440e4147815e2e240578b3902a600e40578ba708a23dcc0a3826f1041054e0578b3902a6048c02c80af010e011c1f9861505f607ac01580b9163e09240f4803907de197c330808d0ec21d643ad87450e761fd485d924f255616fc20a8a3a82a7048c05786150c12054c565881da32a14be22585491d71054e0578b15166200e42978b9508a2054c7b9452f815e2dfc26f83ef0246011c02c83f3015e185417d82f7010e2cc458a803903d600ac2bb81e9049202e42978b011ade3ff2297c24900720fbc0af809120f21d620a9c26f029a092490c4123815e01d45b940af80ea01648368087015e048c3098b768247016429781530a5e048c02c88768247207429780af20da048c21e8c3e8247207429780af0246011c02c906d087a109c64892b300f9048e40e852f008e02bc02c906d087a109c628807d00f602f4112812321963f8c235842f081521de965832a903b02bc8368da3015e41b468e82490a5e00e40238059084e01f403d8219044a048c7f48fe30ec210bc3cd900a8a5f02bc03a906d1bf102be057808700b214bc309c3f3008e3cfa297c07516e10bf621592e4823b3e9c3f940af815e0bf403a8059023a3c0c2138dea85fb011402c92cb024a3dd47d48fdf1c76483482b8295260e12840f2411d815e016408e8153884e3c0a098c0392395)) (q (ReplayFast.packedGroup 6 0x28c4ecc7670eca1fcc409851302a2489c3f389cd8b16136230cc6190f1e2a8230cc1870092144c0a886190f1a20440e284d7021611ac5fe478f830e3cd43b287f30ece204c028851302a242b491384d90022162c3f3473d83d200f439e4237a1de1d9a0e4cb1b01d22d3c17682f1139a069c0e48ab7030e054415d888513de27640bf825d158e27b48788237221907260a681c90f1e2a9600080032159287e0a6878f81161d6430cc7651cba36aa0e4c14d0a26287c56f8aa508d618640bf825d03922d0454f41c98a26053415d82b922721d7c3c88e7f25aa1a3c1c283b70392042c5fe804d0f1d2a968ac824915c1186617782ed05c6186415c82bf01da2bac0268a9f0f1f1e3c5724a1f818a02f479c817b0eb21d7c72e8e7f24064b54571868f04ba4aba506c6ab0709273e8888758939b03a458d8b4f04be46544e689cf141a1ddc50f9109009244b456f4a1f8a2600d40a4917f08d644b456f804902f22ff4571810b143e1fd43fb87830eaa480c00491c6943f144c8e74a0d953e27565b289d18fea1fcc3c187651b55273e4e683f9139d27368ca808505de0bc44e889cd154d27468ca825f15d2144c4e881871e6a1d9c3b587830f2239a457d8049221205e45ae832f241d274604282ef05e227361f9804b1399273e8ca91c2939b018c79f49c98d3e485a3c7c425017d070e3ad87d50eae40b2074cb1b169e1e3c07481c313922ee44e5c423170927261f980af010e27240268f3f009e272c4e68aa9015e0fbc5b287f50fe61f9c87787df0ad22acc20c85532295272e4e483f3010e013479f804f15a2013415c82bf005e11fc07580ed0216052483249c9970a272408e805322762b3455c8ad9212e0a043a887550fbe1fdc56b927f010617ac2a985e31c9a2b724e4c0af153a2a840af851316ed070e0748b4f15a22dc405782ef05da0b8c1788aaf084a44ea09ccaf515a103a63c78b4f01d23c347a58185002e04e44e481c28a6f1a7c52141c38f420bbc17682e305e214dc57e8afb139e070a29bc7a10c3e184429b86b713962d7c5ae8b67139f15c48bc815125d1272e4e58b8d16ea053c19791792382050a4e5c32f05761a7c50f49c982722d3c3c780e91e96005c5a78ff508961e8415c82bf1606440c311861101be302a0f5c2b9057e440a09ccb4f0f1e02bc17182f1018a04e40f5844b0aca096c15d887d021e273c1978b5f0176108c4e8487d85760ae45518aa505fb0b0c1978a0c83d702bc17882e3018a04e40748f4b009e0a040f58aa923422a9a0f5c2bb0062043c43e89cf13960bf45b580bd084608e40f542fd821e109421489d081d303a40c280af05c60bc415d89cd05fa04742bb89c902722bf408789cf065e2d7c12d85650eee2daa4e4c0490f422cec2f38b8c85fb27345c8842305fa01244e442fd939a2e440298b0b212e1d4c3c1902081d30bbc17682e305e2273417e8b9117520fbc211805308a202c400b87a101d215c44e48b0b21ee425a4e4c7a10a6e2e5217ec11d1702114405880b5002e013c3d08b8d0bce0bf44e680af05c60bc415d813915fa00c408780bd13aa21f44e78293046627223c7cb4f05da0bc426f81ab015e1e3c17e8b4905da0bc426f81ab0f1e0bf40578b9907de108c883913b0fea1fcc3f387df0ae22b5a5a4c50f05722aa4563913b02ce3e0421287590ebe2dac72e8791009a11fc5a442fd80923c343d08537172a2e345af824f05f92e561f7811d176e4b945b449cd815e2ad408e8aa88f1f02bc5cc80af05e20b8c09c82ed09be06ac3c789cd1e1a441c3fa878321be2c2c08e8afc8f1f02bc2878b9b0f1e1fd4927842303122e525cdc75b0f062e6c86f8ab8981715242084c0580921e825fac3ef21dd2b5e5638ad7023a49fc56c855317770a04229857d0be2176a5dcc0af1731273615c8423084a2bf45b5810f0aca2734596825b05862d7a5cdcf3922722a825ccc2ef05da0b8c1788aae972b39a457e4b77806e3c82309c0590c252d06022812d17f92cf6130910895b702f48564acb80e62b6c64185e702ce489c3fa87f30eb62b2c0454b3b82a24baa58ac00d23752b6e0398e029597001c8dd4ac3a3363f1a51dc74f0ffe11da3c0c7812041068e3278626828f179c2b583ed084a449422d4073815e0fbc0a3811d0346012429b87a100e62f945ef8beb049e1a7c561910480e7068c0a380490f4214dc08e83ef00e63fd42b28149048a2c2469f8a3b1a55166e29a80bb0f6101ce0d1814700921e8408e80731ac6108c02485370ad6179c5658adb0d3e44142cd825526463492584d1f51a792b6e69d80c11a452b2e1f78ac3a37620f20d1c11d015e2fa408e81a3189a4af45044a518eb218e423691f70f7d2826017842307de023496387590fbe49fc20bc5bb0f7d0cee0178f3c8347355c08ec14707de02bc19d81a3009214dc3d0811d1fea15940a4824515b6294423f91e1083a144c2f383ef267904760d1814700921e8429b833b015e282456584171586302c289811d08ad2b0e5658ac294a301243d080af0aee14dc605832f0fe217543d7800f14a12b6e6ee92e51831068e19d814707de02bc56d8b09083a068c858841725da3082584c33b015e2824505816716ca1fd43ad808b00722fe256dc33b015e28245058241181928260d1833b828e282402485370f420cec2258565207e) (ReplayFast.packedGroup 6 0x18fc4f485131a5220b433f86b702ee46424f4c085044222944f3867f0cf21ada1e5cda507be0f541e5924d0e4634a43e48513142e29145088a410b3f48fc43991628a6f146c39a83df07aa34a429b8d768127051462f8d71089e286c6d285f313d215c44568587010a088433c8d770d3e093c525859f140e3a5433f88430126291c59d85510ff635fc51a83fb08b519e6110817704b605e469485650cf2026250dc6970a223e4c22e49fd8bd64a1a0a2cd8b028a36847a9889387de444a11ec221083a108c5fc80af008e40a4654840b19ce11ac8b78037234a1d6485085050a221d946948da521e204cc84341459ae215f411085f1028a16cc12e8d77089e0cbc11e8893111748cc8e4423d9ae215f411085f1028a16cc12e8d770b5a2d04227832f0442023c3ac8e5d1f2e050c65481871a5220b45928446828b35c42f8868f111609746bb823d0d4e18fc6d28e97065e051450d8701143908f64458d7104ba35dc4fe8b410be215f42278221065e3a5c44a867f0d661b2c04785dd0eb209bc11e49fda48a0cbc449488b8d1e2d046b885f10afa113c1108b39166a40f4445888d13ba281c32384470cfe2c6c3598da5028a0de438389fc968335c42f88221048a454c3478b411b4a05142888d9296831aac1534b3fa3d6364a59dce950aa21042592cb39166a14d487c8d7f09f6421258dc4c90996111422786cb0bde46fc2d885d70d4e43ea416c02307e611046c591331afe32a427d882d0a3a46c2416c2210eb21f4c800905318be3a3c67346798086339c6bf8bf9168e11ea2c7c14902c645f467345278a4e163c33c882c8a67056c7c0414582b64b5440888191cba1d8c56e808f0002000c017814517f214cc65480af1ae114ce3b2822f0149084610885330ac52c2e0c390f094a3056c1f690db1e1229448424afb8df24c7a57bc6570a4a4502278c5eb1bc913b627884ed088d2b960b9909495bb056c0454ab5889e3da2550c78b0f5e3e6254fc0e916d9280e01c92c693ef451c93f485b966a019c12b803913ee178c2f585e7011a1d843ac875b0e8a1fd45d98baf0ae24c0413780e9220e2e9422786cb0bba056c7d28445030a216a4fbc03900ce095c96349f581d207ae02681ea8ae71e0c0a0438388963a3a00ac1e9065e00f405e842b002a3f3a07bce592175019e03380f716e1098e0228e7881ef019c5d58b4f01ee2d8c131806725e20aec19784291429098e0338bab169e4bc4131807580ea02fa07bc263007603a415d82b907a609741c280f707061a3c0a4808b0ebe39fc98d8bb287070aec15c838284c7188c308854d04c50e0e1e9825d0705098e131825f15a10bf62278f7c84c72a7c56883ed01d2424c226817304c605dc81e842505fa15cc4fb8af08ae70ae42b983ed0aee091c8378af88ae727d42b98a0285fb2c2c5b482fd167d2a7e0748a9f15a2098e849919502e605dc1314a9f85de0b8c92d4a2185720afc0248af6941b11347474a05a25643924fdc17723e521f657487610e8a152e59a907d175d105e05780aa815b0aec15c825b015907ae09281ea80cf2eac0338b34857b3fa40478af1029239e207bc2bb057209745064067889203dc03380e9057a2b4401c8b4f144207a404687610eb21d1483e8baf0afa17c42a58b6302b2105c728844f1749152e1e9825d055a39542d844178072188c1778fa104de158c2ed42bd889249f47478b6305fa2c0a157c2191e5103de07b8b4e84c721f455040f780ce2ba45d580e90c460bbc59a82630206159c15780390492281404687610eb61d143fa80f6855f413c5684263a09e2b441228b3507e60af415f80870056013c31182ef0ac62eec5c28613007202343ad87f50eb21f7c3b08745083203de56e881d175d019e20b806715d102b61e9838280cf105c0338aeb1756011c056826f04ea2d3c17782e3045603a412e83d3054a17c45d740ad815a011c01682ef05da0b8c17880f715ca023471c8aae81ef011c17782e3045603a42f8825d252d02b6023802d01d20aec15c80ad04ba0f4c1c1814901161d843ac87450eca3be454f8aa2815b00b4572887b0aee2d6a033caeb166a105c0568ae88017002c03340ad805a092404687610f8e1d143cd8afb009a012c07481b1055e0ae45d58b0316c61124161816b04c641f40f48baf015a07e42be85f10a6a16b4347835f170a1d643b28ef90eb61fd43ef875d00a20fbc2118fc924fe1cfc22c918d0cae03dc383854a84c7098c4fd4a9f953e41f455a4417882e2bee0238b98882f105c575c04b15a10bf615d82b905f9105e510841695cb09245924417969e272c20b4ae38a0e469220bc0171e962e1401692c7011a1d643ef83ef24fe105c5d747b7906e1eda570c8131edd2b76309845a95b3107c8424613810e0bbc17682e305e24bc45c28b710846184c5574ad780ae2b6a55bc04301312ace72c93008c331e1c81041c9884e1ec2074c0e91636072430c4aa98a7a28aa29bc5130a6d186630c8ae8954b02141f9804b1e7d29f623f91e08c3318640a68a7d154a022a53ec1870c3205343ac8e5d0eca46b24f7c41f017d27b60f4811f807a047a4e6c44b0aca3fd48148a7c8c332b4417682f1034e061c5d58619029602f428990ad23e200343c38e5d0ff210b440889cd244d18665d58085030e0af415f86190086221c442802b009e))) (q (q (ReplayFast.packedGroup 6 0x317e1898ee0905316fc4144503883a140a62cc75d0eaa1d643b291da96d7056c5b54c578266109c0404a51810200647de8a5098a3173c1444c4b8b163bf261fce61214904d601a842100a6459409a87f50fe61fdc3ea87df0eaa0ffc8b8807108da03d41889265091930ee05f8c72986f44e40b38f9093b3061c85680a300222762618c7d30fae1d943ef87f721e246342718458981713341fe45c18c5a199a1cfc5c10dd20e7c33388730d852ff62b892068b1b1a6c6e8428b84160a2a112c08708a639ea06ac15701a9088e0998fff044a088c2c681a103364a8c9a28e3a8b1b3ffc099935d03ca3e8c1e4807b0b1a38ea5fcc3790d690806019806c83f7080400281fa97eb0cbc99981e91f6e45ca51eca3d0f592ee6020935a976f3a4c1554ba990e646d21d5c60d07564e025d2c1f501252e76550884497330fcc87c90b496d700ec56e9285210a3f343ad8b6b17312e6e878912b22c92e663fa9164972b00bc813919c972315f4227907496ef05b45bb42358e7e08d42164b8d8bc642025c2c535012b02547e34b8180a604d25bac44521012db61258fee96d74e0c3ac4b6980ae39f25b3c15d0082414c239903a96c30614810476395ba056c8ef43c59c6a4d5c6fd43c184161d8a16cc3c505b20f025adc63116933bdc8da4b479d423a7a533cde114ce092c62b4b41a49e44ac8524b3fa14a44ac9554b3b8a7a024a0a5c18902950f7629083dc823b06c408e46d587e61b5259cc1cd264902b60bb80ac966f17d48d14b3386264952589c0e9162515be0338b9c8a7714ec2b74b25821e1d3a1cdc12907352c6e3b287df1d7d29ee028901f239d29e62718dde81df015c365844f0bba175c137855301dd29663b287bf001a4292528c0192105292e22980b3050a392a0a5d0df0a1e052c0878f8487bb0f748384a47889e3d32522c3df1ba5290620f9384947b205426c4a3588b62d8484c4a1b806a1d543eb902b1e25285e0178fb2826b108c09a46218c4215224f4c41f1fe12786023905881ab00fc06a40198032404a442c12502ea0772416c16d1d063fa240bc03901191ed62e783b30dad1d8e1d892a28127024c6c9474f82c642a22e1c17923e514de02b90d687a306548108e5b21e108861e881e6828b43140b390d7103200043b19136812705145fc80931b36088429b8c5f0b86011c21390290816339c2358ae28b87024c6cd853718be35fc86d875b0fea45b48834537828a2fe429b8da1232a35c229bc14517f2010c0498d9b0442170c6948ae5212a02646738537029205dc283824509ae35dc40b88110d3e210c72e8e51220a408465490611b45170e0a28bf90086024c6cd8221036206246b880af013206a412d888513c105163da87f5028a36845fa8d8a8b1f14d48ec452782de36fa0a2c7b50fea1d6c0a2853318bd05163da87f50faa204c0498d9b16662cdc0a28d7f07da109401a840107fe18e423692c9141a34a42c78efd0a4e1f9a0a2c7b50fea204c0498d9b0a0e051423589e909ae35dc0a482610a0105160498d9b0a0e0fe43da87f70eaa1fd440991e123b210742a28d8b00a605146bb815d0b86135a0a2c2610a0205dc0bc81451a51170e0498d9b0f6a1fd4409850709b218d43f987df22e2122424391e700a60fbc4168b33166e0cf414186951b4a170c23b87ff0e9e14a629487e68b87024c6cd85070f6a1fdc3aa87f5018a00c484b82d700de34a408580cf0a4229e426085ef0e261f9c6d185c314f520b64168d70819300c406449e988d611fc26b816f19cd22668ec85ad08d641fa416c5e30f6a1fcc3fa87d50442097c8278d7f07da109401a84010a6a28f42d847b5a356024c8838d9a8bfb0a047f5452d808e3f9c205864d0a5a1522153c44f0bc2176c36585fc828b425c67340939b26051462f882d17f200bc049823d8fea07b63ad8adc8127024c6d1814518be08f44168bf90f6a32a401781ed1b42116422d857f1ae214142f18da514b235dc153808d1f421d642df87df23ce362a3dac02f03da36842bb8275208a21ec3b48765054e1d543f98d711e2615fc10c87b51b4920b650b8d7f084e088450b8d7f008e102c7f3823d1132051462f8b39166a11fc673916f105a27a487c903320e908f66b8814518be364c50b8d7f047a362a50bc4fb028a317c0498da316662cdc5284a0780760fb43df875915b927a63ad87f50eb21f7c3b280931b4611446548d931b164da422d482d99ce051462f916f0eb2024c6d18da11b160f2e1f791ba828b0f2c11086790126368c2bb882d0aca02646bf814507da403a416c3cb04b635c233cc1791d190f2e1e582211d1a012404c82450292024c6d18d8b07de35dc2bb832f15421fc21e5cd7719ce0f2c6548679002e012c0218145226635fc5fc87d91a521ae482e46799aee0f2c65482210132025c12280931b4615dc6738d7702fa02f419792a71f72480a1e5c22107961f540a28099048a1e9c0498da304ea15dc7b3453788d64b248048d7e8797024c6d1876721ca362a0a2c04b008635fc5fc92c9167d024e0498d71236605241108e8d0136339c12d816f1aed024e6c9814518be02146b8844f04422ce459a80931b4215f43d0825f0be2006c81e809b22a619fc2238647163619e435940939ae2051462f80930bc617ac6d286cb089e161c29b808509be088428d83cb0e6e) (ReplayFast.packedGroup 6 0x1f6a08dc62f0236201433342df8e0a0efa0ddc1bb019a1be48ab82df1da1216e1918ee2877f0c3c0df83bf1b59205e1d893088fb718dc1a882c48d33132c27c462586fe3b1208cc0f502310b4e388837307c5041e32282d28203041c080462386e61c8c1f1411781ea045a309c0f508c6033c2478eb7022d0db61b687c88b1f1a7c882456f8bd24a1a2b0c0050121152e235858e8a9304f40568b708a5f15342d644118aee1fc2056c0ad1b450cee12f904285e315ac3f842bd849e0bc2056cb9715ea2b440748a2103d615c40568aa315e210941f6906e815b2d3c07480ad16c62d3c07480ad057a04f40f591c305e307a429e85710f5a2ee473b87db068e2ff215ec24b049e2ca2151c2750072092443d41eb83d6368c6ea8af515a22d3c0578a21015a0a8c5738b7b165e2da457f42a38c2204f431284850c46161c2a78b4f015e4bc41518afd165a2d9c5af42a385462b7c57c805702ba0cea151c2bd1652057415142bd88e614f451941eb96e204f65a7813d035f06bc4fa8b2f00c600e40d780af15ce2dec85081eb162506be2978063015e10440d78ae715fe2dec1e88b92835f109c03186230c22019c2c385491fce10bc21a80af0a961d843a2862305de158c041861f05da0bc40d783350db2175c15e452f80c602bc208813313c2013c2138fff0a3a056c574852f0eb2152c8b78afe8a97019c8a68b348a5f020c3b2852f00ce2cd40518257030a29a414d81e48a5f2bfc5978b7b017a0fbc828441181d22c4c5738aff006e42845bd43cb8a0e40c209ecb97169e018c42d82ef05da0b8c17889cb155d018e031813d15910afe86885031e2104f6025844b0132096c12f861f0c221adc15d8ddd1bc615ba031c0e900c62b442b2804b089602b404b82450292019c6cf8b5e80c72bac1f98063010e3cfc02783cb157602bc54e803301d20fbc03382b9057e092c2b881e91cfa40143f887bf1fee2ae43d7881104de45cc953832f027a2b34560850702ea429c26b43cb87e6021c79f804f01d2112c1c180ad012e052419dc2a307de019c73e91f515f10a8e1f7806723ea2ca2031c0670b0e188c30882ef05e22b44552852f00c507260e980b081072d3c6d280830ade0f2c19d80890c22188c2a4856f048a187c31280e9015a15940e482a31442121435b824b16522bc434f847315250f2e2b780830796094455d43cb8106092c2b7433b84962cba151cb2b158a095454f413984de4a9a041cda3172e0a8c2c386990bee020c4fc813905260a7c0578b450c3e0bb407492a70dba0cec17782ed05c60bc41e5433b8c46187c308825b0896012c2a4840d08221adc25885210e650a8e2c38699010627e409c82930ac202bc5a286230c3e18441768547172e470c21480e9254e1b740e48a91151a171c53b41398b0e27e404180af168a1a6430f861105de0b8c15d82b90bee152c5cb91c3027203a405683df0456072435b82a314c209bc5948a5316b904e68e18139158a0cec553454b93f2020c2b280af168a0bbc17682e305e22e5c1e5c613155e0cec56841c99bb2024a07fd07d1cb24112041cb97168a019c0e4808323862dc407f80928107024c34c808310fa205a15ec54b15d1020e0e48b450bc6019c17782f100c62a9454e8ac701060fbc97141c9968a072458182bd15a22ba401c808d0ec21d147f742bd808e019c55d82bd0eb20f2c5964b0383922dc409c806683932d142f180e900ce15ac2c386230c2215240e48a2101262dc45818dd91ff12d1634c8bae9427142c274426385720afc13149f98d322e5c03385870bf11a666d28bab1baa0b8c3088b4f0be62d146d086230c3e0bbc05686b10456152415c8bb316c6024c34c89f9142607d45244de38d3e3db26ecc53d16e12d166d085e3168a15bc31186110a9207240498b710ae24bc49904dd581d22e5a6e9c8b31b7f1bb44574da79cb202926d0cb45169e2b442b785710be615bc2f18b35007236845d94b458b0e17c40338b449b4b161c6d1c067172d368634b8f46953f2a7c0568b5c96d30fbc5b44d9f885647d26cec1771fe90af607482b9057e453415e461d89ee0ed408286d90c3a125a62cc39d01e61eea50bc051011a285c62c9072973315145cc4d9b80a23f926ccc6f70cd534a66948d3498cb09446324d9387e60fdc2a64d8f87ea0fcc2424d8b8d1a3de26bfc2a11dca0fa26bbc85f1aed35e61d2829907d135de18986689ae30ea436c4d6f87521c5c1f44c479ade311a61ac157186935be0b3816d19a5313e128937a9883313c6204a27944e31e26b0c19514d5148e78b852285f70bec96849e782ce33524f2c9e713c9311e6238163186934fe21884430b6920967988a26874313941d092488a33209428c4d2d8872484a695c4491fb9349e3758d26980f377460384231ba934a628585071a65349e332887390e648fa692c44d0b5927ae0ae8de093cf05244f389ea9a4305746d44ce782ba377a144c28721720a22667cdfb00ea3262654ce0b023a38b2649c0af185601d465b4c91825231d263bc07317c531d60ae8cfb02da31ca08dc4e7023531c68de8c7889e337842788ddc946305740a88d3c8edf4b84518876f1bd531be1f985a58b4a151a521c24f18dd134e26984d1131128de05f8cb694634b8460649e789a6134451849e593d6279c26689e493d727ac51b84cf1485)) (q (ReplayFast.packedGroup 6 0x26ec37c896c9773008c21c82911d112ece0b288ac97572eac4d289a70dea268a46fc8e311be1bd44704bab975626f438089c097571bec37b89ba973325e44c186fb12fd2e4e09480ea92bb037419f890d12b61bc4381895f248e25725bdc68f01ba242c1af894b16d71bc43818951248e25325afcb5f0de21c0c4e14b6396c61bc437e89c496c726fc37389bc96bf25cc374896e878b0f144b886f512dd0f1638186fd1381059645786f51161037606e8c991c2a05941e28e251ace29b46124b2d831e42720b2c1651c2904fe3b387830f4e04fa0b2ce2501ba0f145968c5316c60fcc6a68165088610c40ad8b6b1f9a42145bd8ca2965b38941e280dd02ca110c21883f316be31f420f851322f21fd43f988130f061f543b28b2d1b5630b426c84170d1e16d429a8c63008210025afce2504822d7a5bdc5e30a6a16c420b49e98052006c011802711411e763688b3486f7193444e416581ba32640b2846b16be09145bd91c50eba1f5c4f48e2482cb1e740a6816501ba0f140bd888282cb006c013816506f604b45af8245238a1e745bd803b0eba1d5408591d70482306a5bdce0917261e740b38b7a97273854666879d26e22d7a5c8c44108724bba599c7650fbe4da22b3c20d0acd16f645485bd1165059670a8e2502ca37441f98dfb01ba27bc64c4165878a359c7128b331bca05945bdcdd1048a023c3ac87df08860fcc21c80af14662dec6f68c0f023a49fc6ff85531fc12dee047875d0fae00ec9ac840115ea2dea519c023087228ca5bdc535011e1d7c73f84430862144c12084d9209a3862599c0dd19312bfe218801b0132025c3d0922c8ef310c400d80988a4725041a3895281bb006c6e887a101b90eae1a0833f121503766e88779078a10c400d809904b6379406e8b9115fe225a06ec3c51ba21e743bc84310036026412d8de51726223c04b8887075622542918897053e0a6c4568889040a0374448834716f5037691d80dd249a22bc43f88b10ca60c4c5998ac110d5148e0da833f17310eae1e28dd10f3a10c400d809904b60cdc1d58523112d2e6643f8b9781ba22421d5c4310036026412d829f05360eaa291c887088200a400d80230872009c0dc81b51142148c43f4b938862006c04c825b012e0a4444b8b91110e06d443f80dd11220cfc1a888950bbe22c25c8c333112a0d0c19f88b111223c5492547798862006c011843901623a2404c809705221de412d8897112a37941a18b7b8d6a22c25bac431003602641ba809693a3144c4e84b63878a0fcc6a9841f1a991e761e28d66843f31643ce821e96bb0b4407543c596be37441f9801b1c4a2dd45b180890f420f145ae8428878b0fcc1f583c512f52d8e7128b751ba20fcc6678b629523110c218825d15212dd61f98b7526b237b42118c0e96eb006c011902e96cf0fcc3b792d296bb10c47128c991c2a4254572841f029205dc5ae8d1e96c70fcc9ac92d28d73055435c4b5f87e637ea5aecde50d7300fc35c4b5b88922e62333c0f5062a3b743334b4982ae30e2296c4350a592d16288937895cf29843fa47bb95ce05a43dd4b3584263acc2eb4b2fa3063f5251bca3719591036549844908192cb60a88c52842b08542b14b2b84fe291a2d1d1e10f6211ac29a85a309b52ca661f8f3896070fb43f84aff9e2a48f257ec5a90e3e1ad240bc325102d2be633e863f0e161ac2578c0cf158d2bae18f82a11e312ba618a80cb16b52b9e66887bb02de30ba56fc6830d6d2abe1288d10900324f437c893a8f771eec0b38aae8f77334462247a3862a3b7431786688c6f03cc1c987ba822f118c08b880108ed0b1631b81f1058a1e8c9294829841220a2568c72310b50b6e07a82da94a31c9476a43ad8b563efa1b6c3ad06d91f361be82d08ef30da41994045808a29421e1c30f07861f342e045ff884e3d22246c3150dd603d487387790efe3a74435848d0bfe199a566c6310dd62d22248c64310b50b8632c82e1101a1242564d0b7016d2b1e1839250958b195c56246d78dae182c42d4ac584123162560c0f323f52aee020908895730c5c1b783e28427175c10985dc955f058c0b48c32954f112420542118422158c1fb802a93a3274422e4a978722081418590aa952b14549bc4679889619e240fc66126891fe6283828108a61fe42758185016e013c20c911d220d1fe640f87f8902f082c40b4a81952a2a5c37c8a808443392c0908220954b17c48a94aa381a20b1a54fc325064e131254ec2e91d0d0dee1bd80e6952743e45c84a918d4a16ca3ecc57104961672356c6a10d4e3de2352c6a50d5a3de235cc0bd08e6414c3e987d91cba1ae473f9186951b108c5b2431b8412171c42840dd81ba0c6a07ec0fd092d180e43a8e9d0d7e180c2474a778722455a534c7d70fee1f743ab87d30eca39aa530c8130fce450c26c4a5384be4422519c2931d11288621382238a3a088a50dc50723a91fe63fc910693f309d412590d28ed3113c3e98b7510f900162b5825104ea21ec00280011b4e43b207bc275014a1da407b4243884a441c3ef82428daf1c5c36b49f586ea0f924e5cc4f1881216642c91cc8ae715cc3b3487d883e1f4c3eb91b10fee14148b24769884a014450d87690149115e7ca8456900b15c41278fac892b0f5439841a7892a069a298c5310ac51f6e22785ef1ef90efe15883930f66) (ReplayFast.packedGroup 6 0x19be18683f70c6e2b1410288a91de22222328c3b524d112261fd899e878b26b41fd898e86fb19bc06e436b87e60fd43288484852720044b989710dca259a04ec6b10526027449e81490036009c1b3d25701d90a4e75d809c82cb05944de8707134d059637e86ff134502764578911013904ae32582e2813b027451380dc813b027449e836702ca04ac06e83f707e625bc4a9865305660dac1e289711bee16ac31586910dee25ac4b386f911d61b541da861d09e616e42e789650db20a4c30582090a8e25a429288511bd637d4419848910550dae0b2891112dd027649e816501ba0fcc1b5896f12e61b844b8837d013a1abc4ae409d81ba05941b5896f12e61b8404e897086fb0df449e436b81ba19ec1b58911813a290a1b5c0dd0cf605943e4893d029204ac1b58a3302920fcc1fa8b730c922dc4242436b82561ad21b3c12b01ba39241b3867b0d0635cc5bd436781ba05947248b5f127a052409583f30036009c4b7896d12e61b844b8868306ce35cc4a080ed12c6034435a8eb506d625a45b589108f93270c7d846f98276254a33dc7c90df21bb44e2437d829219ea04ec12b127a05240b280dd08620fcc00d86b506fa2eac04e8a030dda24425d5c2b90c960b8c21883f300360df404e8a031251290e35786b0936f197433e80831ef11abe49e81490036009c076864902ca04ac06e86af16e219f44e189b712cd1ac6521893c86cf192c34183670d6128ce21883f300360df404e8a3296e7052400d802716e52dee095893d0292006c01386af0c962dce0768a4296d707dc6704a4387e60524218801b012e2572519ca031249270e4e189a90dda26924e1c7050de6270a513c6f9116126de3758972927b24f409580dd07e61a5c6fb493d910622c409586b507020fcc513812b0d6a0e043bc454f8c9e153a49dc3f707e619042a749278c86363a471c0dd0036009c07280ed03b612d45d548df888610e41d2936e8cf710c400d80968c2310c400d8b7501320dbe14f83e682cb04ac06e83f30036009c3088b7516d637dc0b2867b14660dbc1bb88df03b6039452148df87e6006c01388df1dda257246fc8e311c21bdc46d467b87a60fcc1ba837903b2319449289270dee24720b2c12b0c2205941ba83f31bee2dd433d888c82cb04ac0b2861116ea237c14f893a91bf04ac1f981651bee2dac3088b7501ba237c632888c91bf2dd41b7837707e6006c01388af1162220c3708c47116603941908f1882cb18440b2837911be2dd409583f31b620f4c49dc3f3127a37da0b2cb6b01ba059446f861116ea04ac4db893a938313cc757493b9382248a46fcb6b0c222dd406e83f30036009c1b7837506ee2eac46f8b7301ca076c49d8c7896e72dd41f9895c96e3006c01380e5095e03b25b5c61114660dd41f9885b0c862dd4013801b1d7603b4521c95d110528ce3088b7502560fcc513c88d140719ec6fb49c1937a26b41f9859918f609246c0461187e6280c308843100360a7c04c812b138222322d5c3f70b55280e06e812b07e622b46fb85eb1bdd27069108251148526ee48389b1174a253a4dbc3f307d525760ad8c34927b31e449d8251119d24ee1f9814d1a8d07260118439039117361fb85cd1c85072e0e581f103e62522496c2071d9d200640089c50de6269a400c6ff0dce26a23e4c9c30dce270236ac0dd12e225bc37086f712e629bc4b3466f8df222ba308c3f31b6104ae1f9812b1b6116ae2e5855e8a5f0fdc4d58ef112050b8e32e867d1ef10a6e221843915d60c7c6bc85e085272004496424d885212e403c413187ee0fcc320854c825704c409589b707e6375c1f9801b0f4231e41f9824d052602bc51984290ede244a149c3f305c62234149888e83af12f403c4131936e04ac221843103ae16c42d6825f0c22091429785ab07e6375c6fc809318f20a6c0b885bf1cce04c2308c12b01ba0fdc2af83f3136a37e42f48dee8b570fcc5b841d781ba04ac0eb86d48a5f0fcc5b941d787ee0fcc2a685ab0c820f143088bb903ae0b8e6fc8275196d075e49c893b0dea24f2095c9b701ba110c1f984390be245ac1718b710256075c59a8a030a5e2eac1e2860b1ae20ea451341d782560fcc1718b71136e375c21c84430be245ac21883f70b6216b4122825f2496024c3478c790536056c09887610f8e2dec1618d0103ae158c17987c912ba3dc20ebc24501ba110c21c8ee90bb6175c3e4829103ae2574380896e82570fcc1718b71136e375c21c84430be245ac06e843107ee0b9c2b185db1fc2175c1378cb70a5e1844501864b0b62097c148828f012631e4194829b02b626ec09882c31c7234040958c0c8c23110c21885b305220f12297c44308620fdc1f9852f1ef10b8e21c84430be245ac21883f707e60b8c30882e70cde158c7bc85d70a5f19f42974611888610c47548ee30c8216b2171c2e30c223b8a513c51d07c9280e33e8ed2936f0fcc5b9825d0862006c5b585e30132280c4db496b92d626e2501c431003602641f98a270126092444649b787e637bc0498c790492280a4b5c9b70df225aa5b5c3f316e22a420ebc01b004e19f419b902512ba03ac076896703ae05fa4ddc0dd16d6250214dc24501ba26b414d896d17fa26ec37689bf0cfa0cdc762895d12952ff691d863f12963de4341895c85370a6c926890503ea252a1e2c3c5137a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6414f8d3f0132228444685151395041e20e81650646039c6bc813100fe0274083846b07f60efc49a83a91e322bac1f2829f12060cf448f83050589041e0b280e700fe041c160841d02620c8c04e8643077e3c64575829f11fe072c27d410790b60592076c205040e24da073c165060603b425680e70212041c30f851d1d21042603f88b2820f0f1c19e81d9004e12b40ed81d30646196c01184a302120bfc1018ed7112a3aec08388e90276234a083c1070276221a083c2b311ae233445a88d907320c1c0798af10cb21eca073c1d9004e006c0ed80e70862025c2828c7505c103b6181807f08820fd421c80ed05ea0bb41d483a70746041c1e389a912be23dc27f8645092e25444ce834714f103b6076830306460f8c00d802705260dd455c836706ea0c0c49389e909a2133446b4293860603b43bc81311a7e0a4c0ba8b47123a249c2668914852701fc18180ed026234fc1498ebb07150a4e3bc8b47052624a20e8c91d0df6248a076c0dd00360f4c07687a1061503b606e807f01da0d241e483030dae03b41818443086210e40e882910bb63af42d681d107a609aa1a4c9bf0df626a2185c69b0d2e37820e8c3d3060648ec0e881d50922006c0138faa83a30f4c03f8443086203b42d9830324760d2419b88e303a103b604e80ad07a60f2418183230cb601fc014801b0046009c098829f05320a8469f8779247603b418581cd069216ac10b82ff021212747d54349925225441ab8a668617006c013908303a20cdc49488e506b2299a0e8c30b069103b6181813107a60a7c91d87791a7e0f240e881d50606006c01381df0c1a12d418580ed0693299c63a88ce86170c2c467834b12190c2e1ac834911a905960b288968607059444b80dd115e1bdc03f80290036008c01388a101ba1bdc17081d3110e22cc09d829311290bde104888e85c327a40ec888285270ea476b407f80fe22c406e86e1115d08a618b83a306c20f92083c44308820bdc1d18d8a80ff1aec06e829300fe08a425682e1020e0c2c4a7809d094612dc25d899b130623241fd830713624a6c75e8907060626e2083c4ad0572041a185c0dd0dc601fc11484ad05c202744a584a3096e12ec4cc897f118a0f14183929b1d7a24144da830380d6104c30942e193221b8c4c7422984521b8c37289a2845326f437789a680ff037403f8229097a12dc25888c9094e269c75d89911336253c27080f5019e0c1c413880f0a2a1422114c13100fe0b844c1407f8262020c14986bb01ba1b94114899f095a041c25d8131129212dc256801b004e03ac256898b1186033c4bd84a3132e01fc29784131a0d01fe00d8023043201fc756422981ba1b94098829306461aec221844108620fcc00d8439004e08a425e84b7096223042538ebb1312265427c894701d6033c68a86bd09ce134c34b8f891a3a23c446d85b50be22ce2114c0dd0dca0a4c181822909222622114c08305261aec2568107097612b44a2801b0046024c0fb81f5122a23fc14f807b04510c0e33b80dd0dca0a4c32a809d07f60c0c4bc41078cb6110c220801b004e12ec3228f790d1a0e8c1b0916101ce041a181c09d07f618cc25d8ebb094622f44a189770562118c18186070a72024a181c307013a0fec3a6877f24be2bc416d8913067a06c41b742938d76059404e80dd052612b44b18131096e25a41fd896082cb027406e83b702ca1aec37382930cf612dc2568131130626441fd89b082cb059445842e19d7626c404e83fb1322190c33989ba82cb037437f837d06060b8440081650f6a182c339859885c30c0c1be809d095a04c41a984b70b9a0efc25183b30b9e1ed453786db0c1619d434384df097619cc1c7869107260c2c47f898d117e261c170895686170fec48189ab1186265c4ac82e18616081c07a841305660b821c7c8fd12ea25ec45e897712aa25f418582070c6a03d432c846305660e3c8e943538262037437e809d078a1aba181c37d013a0d4c18184ad0c3a169c25b8131077d169e06e86fd013a128c4e08a6f0ca219d425d84b7026216e42d3897f11fa25d44bd897712aa172c31a846305662bdc4be45a7878a172c35883fb126a240c4d588c3132e169c4ac46b1926223fc4c688bf130e255c2d3c65700d603d42d3461d813a4a6c25b83bf0ca2182c33943bf930a26cc1fd89928607037437f809d07ee2004499861d0722265432c859925363aec3398ef1133e251c32189a105620c0c4c4820907f625e425e88c101ea47921a9c37d01ba1bfc1a9893311e20efc2ccc5990262267a2d3c2b3152d16664808ebb174a251a1dfc39101ba1bfc04e83f725363aec3398ef1133e251c32189a105620c0c4c4865704120fec4bc84bd0daa23021a9c37d013a0fdc35884b70b4e09140988d3f095a0d4c75d8ef109761b642cc91dd125e23b44be8943117a195c104830303ee03cc1df46d9931624d447989ab1292230c1c8865704120ac418186d59e0203cc3d943538d62169c1be84b7013a006c01184bb1d7601fc970835311fa24bc4a1830b05891ac61be80dd0dfa0fdc1fa8b63127223d425684a30722263c4cc86590d6226b494d8641120a12ec752830b040a23144ad81b505660d0c1ddc63707751ac606e86fd013a0fec357c4b712fd169e1be84b7113612b404e888d113a0fec45385a712751a4647983fb11dd) (ReplayFast.packedGroup 6 0x10e41448f8722d6205a0cbc8a70b2622b20b2c4e719cd039e03b84390886039c2ee8119116222cc44788ad11521b8c7978879106a218c93188a7026222bc8da88910c9e364a073c07701ce0ea40b286cf032e1c5445881bb112d065e32e80e705da0fdc1fa83a902ca1b2431381971161039e03b88b100fe039c38e871700fe1b7c32e843900463a2422083f30052006c013888f115a2284457862b051a04640d688a90d8e16fc104866510be20c4931855b114e0a3c22a8ccb1bf221f4605428f87ee0fd45d08627099a0dea146c44307ee10e40de41ad8c5601fc36f83f30dba0464454866510be20c4931861b114d04661fb856681cf22c403f807703ae110c014801b004610e40138897111e22b408c81ad0376039c38a85db115222842df8dc50a1e372a0ddc88f0722110c1fb8439115e06ec0decef10bb506ee187862b00fe1b7c1d7828f112906b60eb83f3040601fc32e83f707ea06b208cc1d707e6080c458807f0cba0fdc1fa8119035b1b1c313851b032f01dc03f80290036008c01387391142190c1a94119911e01dc456807f0872008c74481d7088600a400d80270232065c45080e70bb622a42df8dc50a0e372a0cbc52100fd046665081d71a6a00a400d8023004e34cc08c8d291141046669883f31a5e107c44d8c310dbe141438a84ab09722e6c457889d10fe065c8298ed080ef01dc458411386120b248da410587ea041424b4077835a046408986bb00fe00a400d8023004e01dc39988a109620d4a03bc1130232225c1ca81ad00ee21fc1f9842900ca01fc36f81d7088610c439584a1095622bc44f889d0c5649740dd866710be220c06280cf10ea22448af931705aa16e42da85f8835b044c1fb8ef101061aec22183f30036008c21c88a911362d9c03d81ad037a205c2f0888f0b8e100c6fc41bd91521aec1fa8887172203f444f841309ce382a0d6c661113e104c5c44119822619dc35d807f0dbe0fdc7788083088200a400d80230872009c18f872d0e5e04645b3807b115222bc450862b0cca217c43a8299035a221c44783c1102e227c27c84e1174d046603f872f0e5a0c7c08986770dbe0fdc778808303ae0fcc014801b0046009c214807700ca22a445788a110fe0c546cc885f10d221d43a58299035a221c44783a70782227c2708119247e06c40de889507c20d8c44141ad8b8e459a089c07f06860d2403f811311661c640e08897036200a400d8023004e22840dc81ad110d01de1f98076838300a400d8023004e070203bc0770851044e1a488b300fe0fcc3898719051a0d54214807700ca00a400d8023004e22bc44b88a1111e21fc1878a771b320cf41a8886911221d2c18c82cf018a044a1aac28d00fe1c4c00d802316ce01ec4578897111e29dc19e835506a22e5c441434983ae10e40118e8904160d2445941c1912e22840e0887e86871c6c459429d968e2232147c3432279075e5b380af03ae0fdc77888b100fe0814456844308620fcc00d829d051e223404c85b30b2e37dc64a91dd017d0a7645488ad08860fcc00d8439111e176c2df8df91c460e2405f8c970f420fac7198593114d081621883f30036008c21c85f5052e0a74744888d0132280c1f58825114e02fc63841d7840a075c45742059162081403f88890cc618ac148873106ae0d82148c88907ee17cc2af8b6711520194496420583ae081445741d78036008c5b381d700f9081603f83db07aa222431583590522223c10283619d9e01945b343599112223404981f183e207cc448910b114d0d5e1fb8205040e223c2e988a886a7133444e434b86a20d0c49f426384c63f5a1a4c3b318a10d1e01a91d6864318f455142d387520b4a185c31d0c450c1612e923683770d540dd430387de1042162c0af18110ace01d840085331b941d0429387022942118c72917f108a631f8ad0842f0ea49a54203815a2d0a03fc68f00fd076e20f823083a700bc7ed4109889a2262005c0010015041e72e933881f715ac29d40ed83622b2a073c3f71de101fe06e810700fe00a400d8023004e22bc37b88a080ff03b425c807f1166059407d80e701da2bac1f9801b00463b02076c0ed01f703740838bb281db059407380ed063e35fa076c10702ca039c0848889113616ac1d4865d01060274014802303a60c842528d79042e0bfc07d88af0c5612bc07681db1d3a35da0edcecf0842227c44388571139074e2d588af0c56074c102877b10fd074e31581d3053222e449b82070ef5074e189862b1e320f9c18b833d03a624ac45c86691d9221844848eb106ea2b1c06588d083a73c6417383a918a1041e04e8107095a074609884b70275072e0e5890311f607dc47c413b914e226c1fd889c820f059424880dd020e04ec5cc80e702ca0c8c03f83491ade196c1d483e5013a02b4548893b013a03741e286fb0912262209dc4bd09620374083813b1d76251c37d894a82770b0407381650646037403f8107069235bc32d83a907ca02740568a910036009c075813b1312230406784d30d2e236c4fa81d1127633a40fb899e82771bec266898e820f0594073807f020e04ec4d48a2f096213344c9413b95d6226c1f9801b004612f4760410782ca0c8c098841d020e04ec09880830cb60594073807f013a110c22083bf12a2190c1148d8a8277059407380dd086200a400d8023004e)) (q (ReplayFast.packedGroup 6 0x7040f38b1300ee110421c82e3114a220c45981ad01ce3d6458b41ad87ee0fd43518fb482cb229406e807d0196079c0e0807702621c140b2820b0de62c4c03b82e311ca133c4c9416581ba01dc3248114826301f444b411980fa259c03b87c9134a0b8c381808313450396041896c8197032c1f982030052009c00d80231142039408a80dd00fa225c44181bf067a01dc22083f707ea10e435182e30cb63d6445988af072a039c16f8b17113a04a41b58118822b01f444b80770e0e1bcc45680f3936e22ca072c07d112e01dc354863f01ba038638288ae81970394648888280fb032c03e80770052006c0118027113a04540d88131035a038476d831705a621fc06288b301e60c2c1f188af0dbe1c9c3948315115a2284073848d113e126c44d84550a3219aa079c0cb00ee06b418b82d3116604c403e889d01e6220c22083f508720bd41d38499110e125c0b2889e835b045403b807d113a192407981188263045403b807d113a1924079837302330fcc00d83f5004e3bb4242411580ee03cc44180cb0862006c04b8fb506ca0ddc44a888d022a046409883e9074a08bc447413185d61a945a3411980ee01f444e864901e6220c218801b012e3ed408a82e311660dcc448833d07e600a41fa8023004e1ca439188a1115e121418480c5159904560a88b12819710c400d80f3012e032c1ef83d501cb3ed444140cb80ee027405681150c920b8c45981d1087206b4150829f013a02b403b81150c920b8c08c80dd003603cc1fb83f5004e1bac457865b026212d424e86270d3249340e580e510fe039c4488883019633920e8c119114906b60e8811901ba06b445241d1813a02b403b81150c920b8c459411981e601dc1f983f5022a1924242924d16e1041632d88ae81e701dc0798119020a08c457f8ea6820b04144524119820a01dc39488a4820b04640798ea700ed037e06f8104835b1bbc456411981e601dc1bc84310036026408a83710c9206b40e892a5023222ca0e8c7110efa0f9a08cc119115906b603b87270c210466377889101ce22544398118822b01f444e41058c92363a079c105039a07540d8807706f2052403e889d05c221fc44388ad06e219246c780f31122031418381150efe21ac08c86df0dde409433e88b2823301dc06e91b50e4622ba082c1cd03b201dc1bc814900fa110421c8727113a0b84443902506e21a0c33e88911daa225445984ff111a13941a28dde804b0fdc012855e80fb01f403b83f70052006c1fa8023004e041406e81190cba19f410b81d11142075c45681ad0e02189c105c63f115d075e2dc80770cfa19741fb83f50106172c31388a90c8e18fc32588a7115e224442a886722c5074603b8119075204148a884df00fa11ac72784ef110e227c07c81bd18be22ba0d6c0ad0139046608280dd00ee22cc0d688ad0dd204620d6c07707ee0fcc0d681c98c8e16920d6c46b020a06b4452809d00fa08641f9801b0046093409d41bd83a202720d6c0dd00ee1bac08cc229115d041603e80770052006c01180270e4e1c443948723115a22cc45088af062618bc073839f1a4e223c44a83a519ed039e08280e680fb01dc1fb83f30052006c0118027111201f410b8119116606b445685bd037a1b7c3948723114222bc317866510be20c443a81c9114e191c5d78bb10d5a151a0e4c119115201dc10b88b3004610e418d8851111e0b7414a83a505161b0c08280b0837b01dc06e86e91dd622ba0d6c07705421c9c2fd407d911201dc1fb81ad01063bc439388470536037445781bd00fa0b8a0dec8b31a5a1bac76181c9114906b6444802511be06b418f807708860fdc01184390e2245441f491331d8606f20d6c44307ee10e41508295037901f603b864b0c8e182415083f71de2020c10b8ee722ba16e419e8b7506f20ddc3528b471242242c48488cf123e0c2410483210f6e214203cd2f91b9901de03b801b00462d9c03c807d0966227445884cd00ee2d9c00d802300f201f425c88a4820b137c2708105113d068e3188112832f01e45b340e789ca221a012c443003600940118439004e084c10885d680ff242c763892480ef01fc0d18587116201dc0eb80e704da0a22073c07f0346161c0eb84310036099404c407f851e068c458807700fe04c40cb407f85aa0ba414681ad070a039c03b88b100fe1cc41d987390346161c10581d7004610e414380b109e60d0a146c0771162068c2c381d7059e0a264568597111906ee1fb83f30a9d06b618c82d4834701dc2218431051a16b40d181ad0632442a0d6c43100ee110c14688b100fe0a3c2d681310e62068c19b82c90346075c6d441a381ce01dc458807f051e110c218828d0b5a04c439883b30e7206ec36f820b03ae008c19e82891f0e1b1414c81a3070e0aec0d688af112221fc574888283470fdc1fa82b903450a662798a9d044d0a3614788b100fe039c105807703ae10c400d802305320b5417482e5064e0c643988739051213cc1a18099051a0e321a1c1d7059e099c1c3817703550a360a488b1051e0b54193831903ae0fcc446828d112207dc6dd8db318d62b646e142d581ce082c0eb8226859f10c400d8369012e099a14cc1d704ca0a62164c34b0a450a66218801b0132298c446428f81ce082c0eb908e851b225c4578afb112106ee32d865d0e6106b610584430046) (ReplayFast.packedGroup 6 0x3bca03ec131004a03746df801b00ee191c0794029804e11ac0128023037a130a013c131004612dc25084b9004e0c3418788c6804f01dc01380290c8e229a014c1310036009406e807707ee0fcc01486ed0b4a26ba014c01b010601dc1718d931365009e31c81310036008c03b80270052034406788b5118e0a4c33488b710c23ac471e4029804e031403b8029129a231c32580cd11c20dfc16b40298262009406e86ed00fa009406e81310dda00a203ec01b010601dc45d812b119500a60128077019a22cc44188910cfa1892013c01b010601dc01388af005205941714029804a037409886ed1165009e45786390262006c01280dd004601dc334886110d23ac43a58e3d0c760cf41dc834f004e23641498916804f006c012807705b63b5445b401b804a0374011807d00ee006c013807f112e22b444880290e06393c4578887095a18fc25d889d05c621fc07582ed019e06d48a8851d15dd01fe03b82b90c960b8c014c02501ba01f444b88ad0de222ca012c02300ee110c1fb83f508721b7c392870f026200942a985d700520c3c03f82b90c9622b445985bd072a2ec435686270cea1afc43c88630b82039203fc02300ee1c3c45980290dbe01fc4488ba902620e54014830f004a154c01180770e1e1c9436f88ad0b7a225435f91b5077a180442f834d106222342ac85df05ed01fe098839500521b7c448830f067e0ef2014c02300ee1c844574025804601dc3878725004a22a2011c077003610c403f8099012e0e0403e844100520fd40118439004e225c45080cb01be16a457e8113115e1b7c386865301c2224407382b1236a1a0c1b685df10be154444384ff111e3a7444e90c90cde227c43f84a910d9038603f80cb01be01dc218801b012e0264089870d116601f444b838115fa22bc36f85a90052009c01188a10c963cb407186b710fe227433a811524b9037e01480270036008c450807d112e10c404c809700ee22b438380dd230a037c4488f2d0f9a065a06fc077003610c404c80970702037c31f807d112e01dc1fb83f307ea080c6d48627067e1a0c44a40cb80fa225c03b801b086201fc04c809707021e84070923b0d6a2be431f8afd11221b7c4598adf0d6e22b41ca88950cea032a03fc07d00ee0fdc1fa807f112e038432d863f020a037438f870b115a22cc2a483950c4e1ab435186750d0622540658891063a3a8a072c1bb114d038601480270036008c450807d112e01dc1fb83f3115e1c1406e80df11220ae432582e30e6e17d42a388a7040a18b414840df80fa225c457830f0e0a01dc8da886b0f9e39143e88887112a0db444181bf069e0b62065c33f0fa237746f087cb0bce490a03fc07d112e032c03b80df070236a403b80cb01be01f407080dd00fe461407281b101fa0464356807707022254341836d15be0eb4443863f114e0e4c1e188ae82330aec44a40fd80fa038406e807f230a01dc19f80fd0d5a0ae444840fd80ee032c06f838104d9037e03e80e101ba01fc8c2807707ee0fcc1fa82030d461ab406f864b15be06b206fc07f07ea01f407080dd230a01dc1fb83f304061a8c6d486ad01ca06c406583ab01be18fc49d8adf0232243206fc3f500fa03748c2807707ee0fcc10186a31b520eac356873705c6191c06f8119123e03f41c983c282330d34531894b0b2a252207ec90d06da239a06fc94d069a249203fc0e101ba039406580770e3e1c34098807f023201f403b844107ea10e4073836d03ca13fc06f80fd115e22cc443889d0236227a073c0290036008c01388a1115e22cc44a80e70b3e224208cc07706fe0b4203fc1190262038403b80cb00fe0dfc03b864b01ba1c3438f808307ee0fd475181a305d61ab43138b470cea249447c8929123a247c08a926080ff046403b83f707e601fc0e481ca80ff032c07280e10232060c0dc80dd00ee1c7c03f818082370c3c08d407f81ba0cf43558b4700fd06e6072801b004e2e4a0c1c0dd00ee1c7c03e86491b1e037c06281750652060a0d1c3f718dd060e457888d112222240f881a2823301dc06583811d95038e0718d8e822b0e5442f887501ce1b02070c07d022a225c07088a4822b01dc31f810482270e0476a40e582260394082c11511490396072807d00ee0fdc1f983f501ba041408c918504061a8a08cc18300ed0416072811300ee0fdc1fa811905761a0c08286268233037407280770232060e38f88ae8233060c08c8131035b36a444683411129060e1f98202823301f406e918500ee1ab413440e5822601dc07280dd03062c4c08c83f707ea2c3c35141198226039406e8183162601dc08c888d0226039406e8183162601f4331807705c63b2c39b4119961e310c6d486ad04b234e2072c66300fa01dc3e4811905c61c0438280e4830701dc065807d0382037c79688a5112e1b7c03b830f037222744488dad110e18bc430836d1d62225419f82c7018a060c1c086ab0539044e03b863f022622bc45280dd00fa1c1444b41138196044c03b81658c962242089c0770d52060c31f88af018a01dc35386a90dbe191c314807d236a044c18488611d6209b41638165123e0d344b4416583ee2232065c07d00ee0fcc00d8027019607040f381650dbe06b431486490d52191c31f864b21161a9c3dd88b511ae237447088d3019e334c66c853d022506b60b2807d0196))) (q (q (ReplayFast.packedGroup 6 0x45e402981690fea1fdc03f88130faa1d5420083ff00e214fc23681ba84ef010404941d5805207546e78c69234233c422685c31b5205a455b8245037d07560ea803500822fc20eac2771802107c01491790fea1f541ff84010fee1d543f987df07de014c93f807103aa16ec3f341d5805245e43f987df24fe468463681d519e909de600841f005245e43fa87d507fe10048d0874913ee09dc0ea887719e909de01491790fea21dc63641d5805245e423684710fea204c28985c31b5205a45908b5903772bdc34a84d883071a3c12e85ae805300a46a840fd8306291a014c029189a03f40498d631126453207ec1d501fa109c023844921622a9c7f3846b0c9a11e407e8543005234dc0ea82770be215f462680e9163e335c3138ae30376356c21f879c84ef313405780930072328495e808d0ec21d140498fef1ac909b61e5926d0b1647fa134c5eb0a224aa2132c3ef26150406213812d00323c1200dc01b0201089600d8224849b006c276423d803619fa118c01b088d00ae00d802a845f277c8a641f18fe647fa07ec0fd03e22bd46a340ff907e201207ec0ff03e234dc07e822f1a9103f66a381f1083e34dc03a841f01fe03f405f841f0be215f401d8bbb0502114c2a985dd0d761fe45f392c117de08f48b2422f97d6105c4f740fd883e03fc07e80be8453091c7f74211a10214443f9916483e300a462641d1a3060ff2014c1d51a6e273401441238586109c80481d1141d00a66a881d5008634dc3d082110052096c53f8099085e10cc6a380830462107c1f7857120de335a014cd4703aa084469b80290246020c1f792fb1bbe087c691412380861e846f0841f07de27ac041820d1aba35a42f980ef0ad210d409187f101320914550402983aa34dc10881f11aa2010c3d0822904b629fc04c842f0866351c1f7841f010608c49858029045e336a118c41f19b23574117c87d20a508a602187a1045e34ec6a48d4b0bce08a2117c41f00861e841f78d6326164bec6a04229a1ca3c74402421f883e49cc29e80410ed2178c94c4217883e0f32109c47309ad08460f88ca0841715f4105420d8d3614447c98458841717bc077420594c21d9a041c1950105080e2b7869b0a223e4a0fbd01d028507c607f8d37015e03f47a580170f422fac786818517c607c45ef825b14fe15945e48be10ede3e2a0f8c3ef25f50796345833883b310ac97d41d581fe2fa20e8c47d05ad06fe2bb832f15420c0a07fcd5100a6108c049803301fe07446b281d5189a095c8a692c720e63c8c3b087590eba178c2f5821b043a1d143b287df0eaa359c8b8806f01ea076465081ad21e21b2c0df41d996322c7404f813a83af15c48a741d59aa2024c07f8d37084601940ea856504b63fd40a483ef161107562c383eb08522aa46a341d19aa2024c07f8d3700e627e465041cb8066014c1f787f301e607263f980f90fbe195c93f41c38cbe4d020dfc4e31ab506e63f081c30fc903fe0dc8d63012634dc6a880ff0afa17c40df8ca10b72108c58e8b1901f2116488385111ab603bc6b341bf81fe34dc6a88aab039103fe04981bf1942359407f8c4c8393108c5dd855324fe1f843f1875b0fee3d7c22c884f0a224b0462941bd80661fd43f987f70faa1d5420083ff00e207bc0644115848e04520dccd370372413c6b141bb963e2a4c6ad41b99ac6021404980331a6e3544211825f089a07242dc8aa5207a15f42f886470a6a15342958bbb194206e422d8459220e14440dd81bc839334dc12f80650852024c0198d5100a6108c0df8ca11aca351c0e092ad08b215fc59985051ace1d443e9807100de10041ff8219021614d40f9846b14be2cdc9c341c187de1fcc3b287df1cc649fc2e287be837f34dc082c1051ac903e6019805308460fbc3fa87f30fee1d943ef87551cc643c493f917100e208241ce80f9043a1f0c41d85290ab106f66a280ef1a9906e600d805308461fcc3fb9081035a1d5421d844f0ba219f40388219037106ee0198053084610047f287d30fba1f5c3ef87570fee49fc8b8880900e106e615287111ae106d62838b76835b014c3b287df014a4cec93f41a393ee08242118749146a0c4410f4197a18e2b220c1c445156905e6883850715cd0596211929921124ab44fb87490a4a18e43fb82070eaa1e7c1888346827707a4125857104ee4c02098c40116661f4a095c03508464ab43a49299211227dc3f987f70c7211cc29287df0eaa15048b88347105e03d418885088237112481e80870502114c5dd8a931d660be417382f3019904660b88fc0822b09d46d38fee822701443f987f70eca1d54736410580e6354207ec0af18ee2fb2079c2b5056e1cea073c20d1d65039602b89d881c706540ad909c81c315c49a740df955e30e206dc6e70dda293206bc0db0006035a06ec057215a000c85040d19f8a145a067c30d0c6e214a066c1ab1591032e5df816d17ad02760b38b2c8107141c5cd407fa2ca447420c407d996605e464e4077a20e21243f940299c3e331c4ea8d5e804f081c2ac40258aee281a011cddd083e376a00dc025004600a4013889d0036020c03b864905c604c40128dd301b900a625681bc804f11ac012809d004e008c01484bb00fa04ea014c027004600a4251807f00fa11ac0988025013a037445383bf07f61bb44c0407f804a008c03b83f50cfa) (ReplayFast.packedGroup 6 0xa440558cad02e606c414883f908520fbc6008035022617e403c8a5d255a48544fb874725324224103865708da133c91280fb038204aa089c0350b720a4c6e68b51169a068c2f192f70226441c1078dc6852716e40e591071b9a087c6e3429181122834015428f84160634359412b806a1fd43f981cb0faa1d943ef812b23d61004731919d08e220a2144c20b1ba109de0e5910684cf161c97d84f0841f2d2c077418d889e0632104c5051fb1068e01a80530846116c8aa92992112068c3f98b1b173506fe0ae81be836717cc726418d89961614118418b806a4afa098c44d089637da088c32f142903963a28e850ff620f493790cf083a440206dc041083e04c403ec41f00824a62015c02901ca00ac03e80db0316024c0c6820f04ce2efc213824b0ae2044429681b3041209bc6478a471931099e1448c78841f144c1338b47140215c40d9820918ce146c6e8418b805601f407280db031627e464b42098bd61a5c91a92268317039401480db0a2600ac03e8c61140a3f1a088cab31cc50396015807d0052036c0498c2b01ca2efc0578c6881cb30ac569851307de108c0298a8d00661fd43f987f718d22e043d387df0eaa01cc088810d24fe01c4103827681b700ac64a807d81ca01f406d802880fb039403e8029041e024c1f781e90496062c656843d25ca29fc659418b8ae20fbc05793431fee373c13785b681cb01f4107802901260a240c580e5196d062e0578db081ff03fc913412f994a02bc6b5407d80520a3c03e80db8a2627542818b0b21aa36d203ec28f0052036c6fb807d00ae144c20f812f008245e45cd807f16821fd43f9818b0faa1d943ef83ff1cc6463441c926280fb489c3f987652446398c3ef8057167e144c1f7841f025e010403f90eb231a14e407986570412209c3b9880b106e01f491240db81b63602147c20f199202bc6e6428d997202bc6d9428b883e46da107c0290126083c02b818d13b23082107c0290126083c6108289181a0fbc97d8c09155a3002144cb3b025d083e014851307de108c0298a8d00661fd43f987f717021f7c3aa810f0222043493f80710436083c9a186570f4e09de079813a841f33246e68d1b00e638cc53f84531bc2091c083420587f22cec1f584291455080e9b990d523dd06ce1f7910d26e5063654687f30eca398c3ef927f0412195c21191710fee1d543fa88132246062c0c680571682144c1f780331e264264079821d036642ba0f7c2550b1d070e14081c2837711ac6da41ab889e462c7ac40e98af61f9a03ec5750ab100ae014802b00fa46540578c2b00ae03a463c844920522b6c61e40e9815e30ac01480db883e275203ec029005601f45df842300a62a343f987df24fe154c06d8c970afa17c45dd8c2b168242042278c8e81b72a343f9876500e64394615407d889a097c04280290a260fbc074807d0be2016481e8535012604bc06d8c0d15622f1c2808a93029230741029372825f107c8bc80412525036e22685f104be454c3478513151a2b843fa407d84be00a404980db025e01f46118c0d178e015c0d5841d21622b6c5eb41ab940a2d9203ec25f025e144c1f7842300a62a340198b810fea1fcc3fb810f0222043440987650fbe1d5493f917100e2195c10d81ab0a02052403e91f9168203cc857407d8292113412f83ef199601f41018a610bea33320d5d12d196d04be03985651bf1036e014851301d20fe420f91a122f2010421487f50fe61fdc3ea875508020ffc23580db021227545e341098a6a1f7c226825f07de014c5c0807122e2042c0f981f503de121c532873b0986191405c865b1d7617d423440db80e6301468e4059889a097c88d402b81b606ec6348029089a00ac02c8261156d0166021844d010a03a46d88427201240a42358059021204bc6e38537195904be0b1816919f504262068aed15ae2c1202cc04300b239cc2db402b812600a401585c30a2609da015c029012636c40158289180232b421180531682082c6e3402b8052024c6d8804b089a02142be80e908a6089428982890dbe17bc42e916b051610745b287f50fe6204c3cb87df021214d42a18a93166a101c1078685066e43642308467146200ac26c84d7009e017c030868f0c6a10640d582ff237e195c1808671048a3fd40be80c5025e11dc07588031dbe0b0443081fb0cca081c4eb8a1d158227ca145c57d22d647843d8847d08f2150c8068b348513144c1448277980233c401982768513144c53e841d16ca28c43fa881309b216346d4428798121a6c6124277821e2e020ddc0db005206ec13b8c6883ab11ac0ea4277812600a422685131b62109c8148fe719e2487c13b873d195909de804842700b22784257849f147107564098db4837731a404983ef089a144c6008dcf169a2d446d88423151a00cc3fa87f31702204c3ef810f24fe45c4678855514fa170c05d81690fce36d426c85750c6a118c51d40db805207540dd8c69012601042be841f01b6144c8bc87f510261f54200853504ee349206dc41f0bc617bc95687f50ffa204c3c991a10a26036c4ea8c9d199a170c7b7869b1965036e2f78043089a417c2db8ab7212a49f405981850b9e16a40a4922d02fa071c73a8227064e374406d8a2484ef1a3c7b741bb83aa31a401481bb234233c20ddc2770b8616e420f8029012630046d48b4d0a26)) (q (ReplayFast.packedGroup 6 0x15c1f78427021237348588cf10223056c3d44109884e015c2c3914d0a5a1d643ad87650fbe1fd405290f104de061415385530836121c5ab8dd125ee4a1a07dc03900ae038a07cc171050503662be87da80bb401c17e403d9802015c1f78423007a00bc02e81491f02430c5ca909d0eb21d743ad86570eca03cc3aa87f500de11640db81d30f522d5202ec03d0b7200bc2118a6d00520174017842300ae0fbc3f987f703961d940798755164e21c202ec4590a0a07b47ec403d884600f42dc802718d6315455e8abf01f2116488385110512319a01ec03d1802052402b842301a600bc7c08fc9213a1d643ad85e30bd61f7c0d687f51ba2463422c86cb09c6371a01ecc01084600f40d8913b005500f6211802901a600bc01e8423164e2c8c02e853281a7009c634403d84ae00f48a6405d8eb6074a01ecf230eb60822013c089004e00ac20f8423083a017401e80d301b230348ca8df681b3036490280430edd03662a4841f083a017406c80af1a0232dc11183d11be9036620f83ef25f6301a069c565209e1ec48f08d9d1fea091429a846b0292036468d8de101f6034c04940fb97f602f44f6905b240503666ce864d05ae413c1f780d9015e03ec0498e9513922da465940fba5f633ea06cc2d707de042406c80fb03fe3a544e440fba5f62fca06cc3ef00ae083a01ec03d1df6009a03ec5071f2647fa01ec0d90112009c015807d089642540bb841d009601741f7809301f600f4777813319662784027809881f73bbc64e40d9811200ac225807d212a05dc02e83ef00ae36a4049817919e1034e01e8de1058602f462b80d904321dd43cd81fa80fb009c2118c0080c7161c102402d88520ccc0884027811200ac03e80fb005a012c902808900c60fbc01380d325f643bc3fa91071442377a069c04b240a378401380af1fea05242b2824500ba0fbc19781bf1a3602f409887670fc21fd4883845b08b214440978cc8804f009c025920507de034c97d820f00ae014c0ffc2c51785034e1f78565048a012c90281b10896017497d857121de2f3c66f80bb0f7e1d4c3f087f500a600cc0f487b10f2a01bc8b891070a6a1a040ff4027809648146f08565048a06fc19783ef01a602f47e781310f0e1d4c3f087f5085a116c22c85790a2217b442688351842014c018927f004e01c2097c05703ee398c8ce918d032209c4302407d811200ac07d802d00fa085c113820d025e092c146420d841a0fbc02b820f1bed089e10b8043240a02bc113828d03b232ba113c2170086481410683ef00ae083c6c081791bc1085e60683ef041a014c10b803102ae02f41198177044e2772119c1310ea61fd4038845b08b208642f185111f3e099c6fe422784663f3c3c287870469085e106803100a60fbc12d820f1b0202646f0420f9cfa024a106c05d1a0104d6549903c805b03ec82780fb00fa0174044802b1a0202f43d0802d212605248ca83ef181a014c10680990baa04d46c18059194908364fd8dd6826b0f4405e83ef013217541068d7d1b06082c6c241318f0643bc09a41238a2600a207dc07d024636c404480fb0055048e044802b026201f402e820f008605946d48db10246024a107c089005604c403e8db1009605946d483ef012600f46008053013105e601e809882cb05dc59e4135a406378207dcd9d24e901f6044802b01f601f2084d2fb179d03ee2c380fb00ca081207dc3ef01f600fc239908908e641bc0ab858b0b122cba07dc0fb07de01740848bcb00864bec9028cde82130fbc0ce927281f7017407d85870156326a07dc3ef261601740418cdd19ea087c67740d380ba346a04cc155017a07a4197873f1f1d01f604c80fb041e017468d806703620174226825f2126052409a807d193a27ec02c83d91a32377c0698ce480fb097c226803500ca019c1fc83ef0a0e441c50d81790fe61fdc23585e30eaa059403e8429021104d601a808314d204d48f584010a6a14441f782170fce15a42d885f51a3d085e3b387e10fea4a5495640fb81320fbc098905308e602f483787d3206e397411d8fce8133026407d820fa0a61f5c3fb916503471444095c6b901aa0f7c1e98de481f70264033805d01f60f6409591951a3504ae02e8bd917962f0484989fb00ae05245e7820d17ba082c08a8bda81f7017407d9195015e327c0418d1681f701745ec8bd517961e844fd8083220e005c5e7812b0fea3d2c3d3882117b502660d180fb00863d8c04c82170d7203542888da907ae374204cc05d19e6326c22689fb013236a46908245037e08341448cf481f7017460189fb01f5068e09882170d72141c6d489fb1b9104c602e8cf082572f04283821681f72f3435c8da880f31f4c829405d8112012403c841d005605cc07d81251eea0114040801900ba4a2c53f822681f7107453e876e80f304ac03c8049011200ac0b98e8f240a03ec22584291bae05744f1412b80f2022401583831b61044e1c18df681f70e0c572813100920fbc90292fb1bad01e6089807901f6105c6648cad14fe32cc15e8092822701e407d80890056024c5728435085e04940b981130256141428881e704c60f7c5da412b824a11645cd87f5030a1f540ee9273175a098a089cdcd04ca49cc1458dcf171a1f4a07dc07901121134572802a80f30224015817305220fe4214807914fe08144f589e280f3) (ReplayFast.packedGroup 6 0x441c0e08082819701fc049803300f6009c5678ad300a6108c01e8c2b220e1fd43f987f70f4e1f7c3aa91e722e201c42a982070916087443b8c97177604ec64a40c188461d443aa8b330c29020e211827680ff024c03d802b007a009c06583f9083e2efc6498083191e030464a807f192e17c42be820b089e084464c407f804e2efc1fc841f1926147409980c1192a015c0d880db0a6a01fc0678c990a22034a067c3f9192602bc59b8115187501fe1fc8027083e2efc6498057159e2b4c2f185f5255a2aec64c87fb0fe611cc288881b0eca1f7c5cd807f13a6398c8c6855701ea1e8c06785c70e11030620f80270182087c64b408387f200f4013841f0106324a079c54907b1032e01e807b004e282c065807b005600f40138c79177e32546158549084e088c8588c8f07a230f2069c5e9147d032e01e807b004e282c03d8027019631e42138bbe819700f403d802b0a92009c1f78bbf1856088c02b81d7191d01ee049807b048201ec01480cb01a6107c3ac875d0eb61d543eb87f51fe2090c15940cb807a01ec06580d384924712065c41f00ea02b405f809f0c2e07c203dc093049200f4088807b0072428401c808d0eb61fd43af8e7f00f606c401e813d14da49e45b285e3083a032c07980d301f22f1c5588c211812047412e811b1845034e3ad87f516ca107453681670ec21d143ac803d045e034c07d8bc7183a308c6128281148e03f42b481851f4903ee2c380af0a5a33146658179199903ce01e807b0072032c046875b0fea2d9420e8a6d0a261d7c73f833d01e603e45e38c21183a04748588c2317ae4b04143882c81f302bc023812e81e700e404685130ebe39fc08c40cb807202343ad87f516ca107493c85e314da144c0b3875f1cfe1d843cd8759218a3bf4936826d08d61a3c2b480cb01e630846048449246103ce0578047154e3322065c0cb01e63082065c0af008e076a03dc249007a00a409e8039011a1d843ac875b0e8a1d943fa80cb0376398c137807b156203e460480fb183a14740808c21089209740848c250a2215bc48c8135184503e601c808d0eb21d94731826f0ebe39fc3b08745067a03e460e81011842042461282872635042606c907d1845040601c808d0eb21d9487881851cc609bc11781b5184603f461240f982e200e4046875b0fea1d843cd8759220e47fc936826d079610742f1856918421a3c079c449216216b40b58bd680f700e404687590eca43c40c28057027a0fbc02384270266088c19a807b01e603e40718ba71bbe3e8c44287a91a2903e6099814902da04040ee83d319f503ce046875f1cfe05c40798e2f036a2d140e98e2a81e705c43ad87f50ebe39fc3ac850701f209b426b81d31c69032e01c808d0eb61fd43ae87550eb21f7c3b08745007a00a409e83ef021207b406581f10846014c83991e722e201bc22d8f2301e6087410d865701ea14440d6881d0c0906b6117813a81971d6c3fa8759027a00e4013910723fe49b420e84230bc615a45e38c09035a3084224825d216216cc065868f079506b63ad87f5220e108c55891ff09be1d6401c8587045e17ac13681ad184a052422980b3050a148411041ed807202343ad87f50eba1d543ac87df0ec200a401e81ed03e2108c029907323ce45c4037845b1e46087410d865701ea07ec2888a090c0907ee3e38745045e4a0c09d41f1978e0f6460e41ed82e20cf43ad87f50ebe39fc01e8507220e47fc07c83cb0846178c612868f07be148439c8a2324760d4450841098eb23974057926d0aee15c40848cca83b705c408c84d71992074e2358aa6837f04f41954111807204445368c0d015e428465b4111849200a401c808d0eb21d6c3b287f5037e32dc73190f104de06140e9876f022230320e9c08d0ebe39fc2a483351bf614440da8fd31e4637dc2f1841d044637d407c8dd7039709748c741bf8a9202bc1ec876f220e37d20ddc423022106d628885eb1fa506b601c8c27229a1d6c3fa8759183e056c136416b8a6a27b206bc2c302d6035a088c05700720fbc04687590fbe03cc8ce86570222285a01ec027007a31a20a9c35f06ba0cc41969168807b024c0a981ad0079054e0a9803d1e16107c3a083f916a210a460081b922e2121c8348cf103b604a428284bf08d6056c9424153807a054c1248a4082a700f40a981ad848200a20a9c03d083e0fe451b8f631b8e441c8d387f4807b009c634803d1b9e024c0a98c01049228220a9c1530125067e3df81f082a700e46d88047084e054c014822f226e144c6e6875f154e39fc0dd41539b62109c0a98cad045e3734858921b19e104c62898167255100f601e8db081a717ac286403d81a600f40498039169e2d4c656808708a604c46e68449033e011c2138153205210340148cf12182371a0cfc4490afa2d4c5a78c010846067c678903f1526371c30b8adc833f108c0b6916f16ee06d47e487590a22371c2f187df1ba21b2c93f85530bad04c604980390b0e453412b87610eb21d6c3a287df0fea04c4600842702a614b4014816724f209b42f192f71b8e05e671f82fc8263108c89d89fd1e4645c488380291ba2371c2828487033e08fa097ccc9154e144c0dd4109884e011c033815319922bb42248aa721623f9c2358479193a2b8c86c8cc50da2113c28e90f916c213fa01ec0d3007a36c404980fb1b8e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c709411b900e123a08cc2c3048e026419781551f1a1e240058784822b1fd43ad8532822307a42bb8275048e3fda081d1cd10464dd206dc0db1b7104060138e1481f7146c99640f98d12222a03cc15100f101fe227807e819f17d406740f185de03c202cc58500b103c617c82fa81cf092c5fa40d98052353a069c5071c15006e00d849681931bec38087071515019e540806715321c0c54240678dfa1bec37a8a8280b3132c995403d876a0ec42ee401d803a034a01dc16300e90076049803b1b7200f42c380670192098402c844d0afa0214227801d0be203bc81e80d9166a00a43b78429049a144c51440d9889a15f4042844f046213242f8903d22d62d6a02cc01d0076016460940c7821e01443a74059807a03242e1803b00b2012c0b280291c16052c6834059807a032400e803b0ede36e413085c3089a03bc02c903d005214d4063818b196a063c89140cd809649f2064c03b1b7200ec6ed803d04be0074827876f085227fa063cd050eee37a2005c79b0ee2002a03dc33d00a200cc0f482491ebe1d843ac875d1c721e6c39d875504de09cc13890ff049207a40198f2903f20804063830701e21d0a01ec0d30126032400e80e7007a00e401d80fb0206033421282810be2382c06c91150a2200a489b81670ebe421473f8a57020201ea066c2810b0e019c01d8deb01b214442f8803b0afa112407c80cd048a097481f85ad0d1e20b4818817119f1040e07d80390a0e044421291451e4600a412281028223141c2c380670be200ec2be8deb089203e406685ad048a40fc347882d1a0d03ee01d8c1281b3382c06c8e1481cf007401d8c8301ce03ec6dc803b1826382c65e85330eb239743b2815b0072014484e81871df200a4137876f0be203640ad858700ce00ec0888e150a3a341c28880bd20a2480c124891b020309746ed40fb982632f401c85870b720144299815b0eb21d6c861909d1cba1fd410e821b0322064c944845908b614442f6884d170e1ef2073c03b0072039c299815b0eb2394465e40e78ec62f1204ec0510139038e0ca850714f5034e01d8e02803b007401d80af1b710236004909c8107144c0c38a6a803b00ec6dc803b1c06007401d8cbd0052024c8ca803b190600e450f407b8a6a4a7200ec01d232a00f203acfd5102a084a00ec01d007b00ec6dc401d8076380c2a4801d0076320c01e80930be2072c1378cbd1bd6092403a815b1cae01c620e82231c1500f6049803b003a320c2a480390492376c6f58171011a07a403a8761083a020c3cd82230432382c0fe850707f6456200ec03b1c06161c033803d008e15f4069844f0266109c038851d154e150c03d881f1cbe1034368801d0bc23bfc2ff40d3807600f402384490192109c8148aa708d636dc5718cea819300ec641403d835e00ec5c48047089217c42138c5700e206fc20580e70a86397c13f803c810710747ff407980ae032201dc0270106015c01d813d01f601e40808dc10be20444071803901a5038e5fb8d91005e038a088c449207e15f4227916b166a1b44084c0c321b1040607d90b3007503ee0418057004e0fbc03c8d0f02da1ea404940798076009c6e0904f191500ee041809f004e036c03c80fb00f2036c2a4808300ae009c6f780750076107406e8d570446034e0718e1a80f301e406d8083004e37bc6458085089a01242e1919504be283481e8aa514a61dbc6ab85350c8e1a3c0a4828f004e2c2c3b388130faa3bf42008035182901e606d8083013e009c03c80d301f71dbc05f8dee81a701e404480db0be215240418057004e37bc6878075007605b48b7909108e6107484e87590ebe14d40c287651cfe398c13780d31aae088c19a81cb104a386c07d8e2481a705b42f88b291c3603647128a950a2a37740c184dc80f3036c2f880830afa009c069876f1bde343c645847300f2097c19d908d212614d4347814903a103be0bb909281a7009c53a40c9830e07da041c57d0b0e009c1f780ef0202112409e8dc1198617c407c80af019a024c12e8c17207e16b401c80530106343c347808b03d21d643ae875f0eaa39fc26d846b0192107420440cd8be2114c140910f0afa45ac22482251776021c54980d301ce3acc7d782f905ce17f406641018b0e03bc0138dc1198637bc057876f004e330c6e08bbb015e305c2a980930372479a07ec175251503ee7408ddc80f3420403c40ef81de03ec0138e2081f7036c0138059191503e65dd81030cbe046a077c0271985036e0138dc081a70bcc7598ee88197078c40b81e6818302bc649841f196d020e0b687b880ff1b44437407b81ce08542ff407188923ae2037c521226100f636985d8805704cc4f04027807a01ec015807f0126020c0138acf15aa108c2a483d90a3a30ac0378c970392116422d85110bc632641ef86cb01de1cdc22285850b0619b499b902280df009c2a483d9185600cc56a8053084609940e080c1192a116c2bf806f0bc6326408580cf00e231e422480cb187a030c86c903e80e3009c615842303622b4c56781c108b62ccc3e987c50066014c0608071043a15fc64c845901b647ac29a85390a7e07cc0fa846d099a133c59b81531875033e36386a11489032e22483df0a3a152406280bd02ae032c0c281e103022cdc182854509261602065c57321e1020e03d8027191e024c03f84230196) (ReplayFast.packedGroup 6 0x2fc64b800b084a02fc00583ed017641dc3b340d1829e061c09f8e6e819f012427e40bb992e4114615400b8016060a05bc6471fb9002e00580a3804e304a04bc75b0f064c6489b409584a249e203dcc4b14b1014e2bb82a2801f15ac13a824b03d23fdc0069016801705ac007800a809b092c04940219bc206fc655401b80a231346478b251879003e2a4801b0042179c04b85650896091412d8095001e108c1f780970036159412d85490042179c2b58b1107b2014a007c0970036159412d82450a920084007806100f620f4742804c812f152400d8021001e03b40148c8307b2108c1f785e70ad62c4464740958052048c04a80ff0b350136225804b012e05240268139260101ee22585e70ad616740f7859a809b0134029c1b91bbd01362f38507170a0592010c00f009a01cc03d904f00a6008203dc04d001e01ec64a407d837e024a03dc07307b201ec2bb842307de31cc64787c10fce2c443a287e124fe16fc583809280f701cc21183ef0aee09741e985b9191e2c442f185e903960ab464c827904fa08ac1939048809b01348278e10809b320c007c089001e03b401483d9004e034c0178ac2801f009c017804d0052048c89c816722764aa43b0875d0ebe034420e85e30f361d143b887911c22385422490b10126341c0878e69030a01ec6ed825302c2035c007846b24ce047a03dc09308922e2412e83050d5642342b49033154e092480880171fd901361ec80270a661d643ad87f50ade382c70a85770a0e1efc29088a28037006c026807d004e32f42f3802900f6489a03ec027032604ba030cc5b0aca367412281d4809b006c01380051979006e00d804d004e05b40308cbc80f71fcc3b2904480c300a40138c8300c20afc6834061805242c420e89d4809b009c026904f1905013665f8c8500a215946ce8383048a005600a8de08037006c03d9138803700a4013854900360134030807b804e1d643b2904519790136013847f02da34ac299875b0fea15bc5c48e151c16033c084401b804e006c0b6804d197a06ec6ed404d804e01343fa875b00c345bc683404d84ba00a41e9802723fe2e0c5c38cbd0126178c03d401b82da42c420e8115220d002e08e816b0016018400d804d08a6007404381630aca112c786843d04b629f419980991bc602ea030c16b0016006c0148123009a0a040308029024600bc0b38269004e44e43af8e7f0502152470a8b891c1617cc52386cb269a4b5407d8ddb0d1e19b424a4061a27200bc0b3875f0f221d6c3fa8e7f0eb21fbc1348453218a493c03e83cb08d610742f1869d0b161efc1f880a3030a02dc00b80610816103c21a8f428147009c73481c5038e028c2758477021a0e5430187fe8037006c08e41b5837239f467e40fd88560462051c50709d1006e2a4801b01463c347a5804f002e007c229801d010e024c07e85651b3a3fd41228149039e073404c81b5016617cc2fe8a2d0e7106d60dc844b1bca02ec27886970b4504be0dc8dda81fb320c56a83ef0372292c73e8c7301fa30f2051cf4b009e00740104099889608f402ec5511d2a4762010cc95012638446ce838300660fbc6f080991a35006e7a58021002e44540268027003a44847af875b0fea27f401382850166021c5c48e0b1c2a292c09091070a4219c420e801a801705ac0b8811d0016013600e816c8017002c0268051025e1484049914d0eb21d9477c80a304de061402e80271c1615c40db412f805e009c036c0931c2a095c0da400b8016058a02ec5f300b90136005804d038207440e98027025e01b489d841d1c2e42c468541d380a2074c017909e83a7007464a404d83ae01320bdc1951ab50136665817b001630ac299875f1cfe09446508513009a4d34659404d8a661d6c3fa89fd0ebe39fc3b087451086056c01785131b6a40c42358093193a333402685f307aa15c4980845f04de164c15782aa82f7002c0ab80c502f62204615911322dd002e225804b03a6413c2b28e8f240a09147fa814903b237840058051004e005668480151b19002e64f8cab006202f4901842b05861e243c2800b013107662b282450096481401381d91bb507560ec8d7483a7076c014851303a6275480c841d0ece07548f041d3804e074a0edc17103af1e3c01441d39982007465f41d19aca072600e8d628383332c00e8cc8837f15dc41082470e8a10ac3e0417d84be11343d0809b009205f20ddc577208a1d9c3c187e70022480a0dcc24f03b101ee028833d00f609244878f5f1c720e443ac875d04de09c43b28755054a028c10c8201061a0eea0dbc50711461efa036c513021e30dc1db916f0eb61fd43ae87550eb21d9401b80511df201b4913826f203501d605e803f02a201d47ea9015036e3a620d8cb3b07d627c20d6c69f033f460c87a41939b3a058a0c8d0f30eb248ba0b2c50702c9062e0138d06811b056c9208003011903ee22280fb1f0504060808e2482d7009c6f5408f939e023a022c173024a011203ec1670a1e49e4954807d0b2205aa0c1c0271b7106062128fd882e3009c65e401b898e006c26240a78ece029a00dc465003505b60138e10813b00bc04e416b800e067a0b2c7b123b211ac20e845682c7009c641415582ea3d120a9c60f0c41052e02b8b28827700bc8f141359c36009c7054133803a384a08cc033023104be0138c86823b)) (q (ReplayFast.packedGroup 6 0x1445e8419f81ee2bd409f419d82720afc09140df826e0112002c00501bd064e0028b48831700144f34183800a389a0c0c0051c4505e60028b9e82e300146ee416d800a32320b5c00516f905960028b7882c700145de4161800a31220a7c0051a1d051e0028ba2827f00147104139800a3062099c0051b2904c60028e04825f001470e412b800a38a2092c0051ab1048e0028d10823f00146d7411d800a371208ac0051911043e0028d54821b001460a4109800a37c207fc0051bcd03de0028dee81eb00146a140e9800a33fa072c00516dd038e0028d0c81c300145e940d7800a30e2069c0051a2503060028b008177001466a40a3800a33b204ac0051be5020e0028e1e8103001460b407d800a355a03dc0051c0d01de0028e0080eb00146814071800a3042036c0051b0d01ae0028e0280c7001463f4061800a2dfa02dc0051c11013e0028be4808b00146bd4043800a35b201dc00517ed00d60028ce28053001462e4023800a365a010c005166100560028c8a8017330c002c023001600140578182800b00540448021000a002c65680c11979005600a800b02c6010c8ca927d00fa36a2013c011215900860108027002a00740168e128047009c09980148043002c06d8015232a058a00ac01502d900660219204802b0054013800515ea37aa00ac023002a058c06d80450016105c00283eb1676016c00c8021006a00ec53f8029196500ee01a8029193900d669e8a7f19ad0086010850f007500a60c780348043008465040198016011400283eb00b6024c021804f003200a202dc0451ab6002c20b8cc5000a06a40c381b0809f143c01440458016010c9028b3b0126016c0308cfb008a05cc067841d009e091410c839680c30fb40ce8fd480b7024c0058043240a016c022841d0579016e049818b00a711cc0b781ac809f002c09292771ef612ac00f8127210500d60d489f08047060c00a800b02c6010c057800507d600d4014812301260064027841f004632f453f80831a0d013e3d687d714e1006659d800b067a1a7c0b4819f147a11ac239841d083e341c096801901022d74524404788e601d201ac00b03d6088c20e809307da038200ac16b000b009c6dc8005003a05b400580af02e20054013800b000a007489080350052059c93c922b0bc617ac3b087590ebe1d6c3a28e7f0fea01ec5b2841d01263854705852d02f100d600a8005003a009c890800b035e024c5c480390ae221ec036826f1fd608647948535084e17cc023805b0a5a3f9c366842f0bb9005600a8aad02c5005600a800b139a058a00ac00b000a0074013816307061594122802b009e04bc00a4005800a002c003c0af01b5001608e8183000a05c40168027001646546414005823a05b401380530052001404485651b3a018412280e51fde10dc1978cb0800b009c00580530052036c0d780051852001c2838a211975001e0138fc70fea1d6c8a68ca6800b014c003802901b6141c013800b035e00143fa807124dd001e02980291f8e1fcc3b287f50eb6179c01391bb162a001c45588a320c62b742fb851f190100163d38027006a001462d405380a6009c6de802700a636ec0138cbd0bce2742029c11d00a6179c0b6405380a6159412d8513004e11743fa881300c632fc7b28cb080c7144c22e87f50f4e009c2b2825b00c636341148de080c7144c22e87f51026009c7b28dda80a7009c029851308ba1fcc3b28163026200049474053997e0254614403584ea014c9808c84805b014c049402580d6271a005c00b014500862838d608017060c0128021001600d421283ed004e018c03b801d1e1a3d2c5c58b8f030a013c0168e0d0a0e441c3fa87f30fee1f5407487e70fde1d541ff857909d2471c238846d0fda03d4406848e805b3c3400e842507f2445407b8a7f005a378203bc063004a008400584250a92035c069802916ca1fcc03b87a10092212405d4077804e01dc70b40d38a92002c012802100c6035c07180271c2e383c226825f2126052406940e3804e109403b844d04be424c077814901a6377c0df8d8881a700d421285071e4e14d40694077804e01dc70640d7804e10941ec802901ae05f46f08b0d1c2d035e01483ed14fe2bcc05d40638016109403140bb804e00a48cf8d0a8043008400e80bb01ae332205dc021003a0094005842501ae02ec07180f7804e00a48cf8d0881c700740498051084a0fb468d81bd0346116205dc0bb084a27540e440bb809200740b99205084a00d405d83ff08d6009c07181291c1a01bc28e86b513c9035e010800b003a109410240bb806a10943eb87d50fee4c0c0c04021804a002c05d80211995034e1f691cf01ae1fd2010c02101a632743bb8ca081a7034c12f844d004201245298149006a10941f68ca10a262d943fa87d5080214d406bc8131e761f9a069c147199100862128021193a47f4095402187da283453f930b004102ee005802501a602ec21289d51ac902ee05d800a81a700d421280d3017638cc12f8a0d01ad02ee05d809281a7034c04940d794d2414c68e40d3828e014401a842507da14f43d68d9b0fa61f5c534810b0eca1fdc12d8f35239e061428281df02e606d205dc05101ed0096012800b003a058c0138af51c21009605d800b0a92058c01280d3084a44ec6b240d3884a00941ec8115220e38b205dc00b084a) (ReplayFast.packedGroup 6 0x48c0848d9d026e05c2006c0010012036c013800d0266413c0224027941a04ca006c3ed01b60024000800d02e200a401a801b82de3daa006c0ef0265000606d80290ad6003400083f9037205c453f801b006a1efc3e981b51fa9006e006802905e21ebc5b6400f822205c2006c3ed000300a4004803b0002027c0228ef5001d002603e80090052009c0164009807e036c014800d0176038c0a8850b0012038480c8859004e040c3b380110086034c226825f00a5002601f800d017605ec06d8029232a10f409180e90ad62c0c3b6878b26fa002413a80a8801b05ec01482750aee006c81087870ed602a40068046803700a413a817b20421e1c3c5876b003602a4028804e803700fc06d8029232a10f4092801b01e9010e0918139018e04ba01fc0db007e29fc0b8403f807e05a403e403f80fa01540dc803f030e0cbc02881f6807f00a42bb80db02723aac4e6878b0085009e01f800d004e00fa02ac04901b6161c2e1919514a605c40a4805500a200b4197817b03ed0156014804f065e061c0168275037e00240fb40538bea2982021cb03021100fe2b580df05e200243c5937c805b04fc01f802d005215dc13a805301fe010c06c405380fa015c1f7857701bd010e1f681870fce029a01fc03f0052014c0b8806b21ca1d9c3d382290085014e0668030807f413c018402d8062000606d80290a3a00b4000817102ee03bc1e98a7f03c6048c0d68034800b0954833400182ba000428e803f141a3e6c0c281b9000900fe0a7802d805a02b428e8473007e00e40b886b9083a088c970403982ae02f40bb83d303c6079c0c2810b0f0100b607b802d002a00e401dcd9d037900e6018813f006f413c06d4031802a00b6000802d030100ae2f285c8805300040c0401b87da0bc200cc18300e604c2002c18302660cbc7bf8820800732a40874001803a04fc00c8001003600a4002815b005600ec0388039000500ae017800300d500a606d81af1441006e0028251026a0654046800581b600740008019000a113c00d80850096112c90281b702e202646f1401b8032000403183ef00ae00a40de800107a6035c05e800500c6015c0c983ef0a3a15c43f8878b028206147ce81630062006a002c001003200141c18001000a006403183ef00ae00a60de81550052007c05c802b02c600cc8024005800a000400c804b0375001606b811507a2018a000c00101b5000e1f78190800301f4002808900320074000817102fe014c00180370272061c89c87591cba06a201bc08902fe3ed40b8801d04b209ac4ee4003826209640c38f51248201d405c812d1e090006002801d006e0004002805501ba061c00c813d012e1d9c001851b0d9617cc1ea81ab0e6a1aa407d8a4704de028403840038006040202ac001000a006404f8053030e3d4403a9029086610d4001805b1656069a001c1670a2a1a5c7a090311022000c72e937c80a70374002c00500f9006e05e857121de1fa43f887670e7e1e2c05282391f19001600c8001003a0054042844b031a00140b8805d00dd001600c89cd003a19e40ce801b00320afc002401b834601d41f781b0800b2b5c038400180fa04d400d8001031e007404e813904a20232000c0050036014c0a6800080a7007401bc0dd0261000600c8065031e03141fc850b028a1fac3ac878d10222b740e281c71dfa0004186869d00a5001600d801d000a02ec0bd8c4f10c9001600d815f026a00740028123029604c2002c005028a142c0c7807502d6059401b916f165211d423790310eb2003402a86930fde1efc509856d023500160c78089003a015c0478b290009006e00e8019003611fc00a90090cf205c402c81b90249016600c867902e2007402c8077025e015c068405982e2007402c806f80f204c202cd1ef10221d94870820300e1014e08b921c8037016400d807d00ca007400c819d0316031c02983ef00e9016602c810d01c20f44038405980320164804846b00de02ec06c83d1021d01be03780bf02a2435a05fc009219501be0718ad700ed016603183ef022a00740b680bf02c1006600e819f01b6006409580c301f21474227801d0252152400a804902e6033c747920500de3e6c09381e7086a3d6c19986b50336068413d8263053e016417f85dd0bb613dc2ae86270852120425f412b8256036a0e0c01d027d06fe0868195149d06ee90281bc8257007400c80f9025200540248173240a01bc0b886b5037204bc095819502ba0cbc34d8a550666296a07cc0f7003a03e406d41a7a6ca069c55a40f98376005409f81bf02e21a7c1f58b3b01f217cc9a440f9837e2cec1f58171089e03e41978a18837f29fc00c41bb803a06ec06d813f003229fc0dec1b902e106ee08a816102da0fb405fd0ef031e1d9c87880628033007407b813f029e006403584210595014e11b90e08033020407b80db0032027c05f8af523b9006600c80da808f061c20a4019802a04fc0a7801900a605c200ccb3b0032011c03e417b830e05ea0dbc68903ca08c202ec171067201746f141b5967603da0bac17522e906c62b880de8107060c041802301ce05c20c5c10d057e038a03cc32f00f1057e0af818a81bf1f9c3b38e6e8147037c05141ad830a003a051c0a3209e03a2029c14f0126014c09f4099810a02620d4c1591e9d03c617380f0832f11440cb41a380ae))) (q (q (ReplayFast.packedGroup 5 0x14293803480270114074825501f9003e00380150006033c122800d240a05c409f80010d3e0574747842f065e041c3e2881106b64d341db85050735003600080030a92005c0258049001a0f4c0bb825b05520ab404d842f0162061400781790246004c084400f843209bc0078021006a0114009c0cb0a0a29aa007d301045a1eac30c80e8801b000400b8f4b009205c4006800102e2012402580af01020134007832f00264cc2007c03501d2003c03a40138ae21e243c3874522e6004c216400d8306003409940038002000c01680470a92008c00c81250266114c7868f4b016607a4539805f05fe4b7c01e824504b615a40b8832f24124cca011c001000600b401b8105004603dc2b2825b02e2020c039803e804700040118105015e02041f6932f0fa61eb42108571007e4b9c0b88a7f00e9008e000802300e601b201bc001005a011c2a480af006d00fe06c80e700d9000e000802d008e15240578003006f0a047868f4b016629cc02f82ff24522eda016c037007e05c453f843d000203dc0578081005a041201fc0370372006201bc00100520404000845101e20a0402b8171005202bc01b83eb08521dbc35a813f0d3e06d454740378002114407880470a9200ac26a82ff0502015c7a58017003e00a4786843d0002112c03f8451006e40fc75981530bb649ac7c18641059a120c01f805280af0004057825b2541001e0038014809f0224027400980f6016c03b813100da0024425930080ab0924128813280a7019c06480530dfe1bdc543405381922a243828a9a809f0004027813e80a30004039806a809f03b40c040478002018403981c3028d006600c8000804b0a5c4f1802513b5010e1928327098101060438000807f4744075403b800203cc06d40398ae22ffa01bc551016e1ada018c15b032500ae0d292ce803710bc0dc817102ee026c12d80ab023d00461978010800f001c506802b01b5001e0a7801d006e001c018804500460fb400d4031829e007401b8007000204dc04a811d07da02bc08c8080800f001c025927d02e1001e0b889fb0b8601f40188007010100c607b8065005b053c970847a802315c45ce8804801700440a04007800e0006000800a8057170c0be402981660a040d98531148d009e3c487870e8a1d7c2b09172801f108415e400d826e048a004c56b0055000601880290012003401383ed000227ec00740018076003401380410002002406d8123005a11cc097803f007214146b0403f804e00341f6800f005100ee01383ed001a036c0148a7f001d009e0008009004e2834089402781b60024014802713f6413c0518170804f003400080090052) (ReplayFast.packedGroup 4 0x642002c0050269001e0278002800b000400285f3003a000c0578081027e01f408086970a2a04ea002c0010502011c2a4845101e200ac0cb8029016a02bc03f8007000a160c0068563055649ac2ec8323079e4744004400d8002114419283271de249ac2ec800989ee4b142628e5f08510016000804108a208c427a8004800f00042288281016a03c400e8003011202bc21a800509e613dc950826b079e0aac0218a9f080a10a2002c00105021772001c0070006178c00a8009027e024c0068a7f000a05c2006c43d01ee000429e83ed015e0204019857103d2092c3ec800f1d9a20f44208799033201a439d80bd00e90026003813f0002001c00a80030bc61524057808100120084002817114fe0f4c0bb92051b3a00d400b8045003603540ab92cb01e23a2420e81210049002600380150006003400080610076178c2a4800502e2096c0bb92050136005c2178f4b259603c47448e4b04de0f74004400582ba0012006c001002a000c2f180af010215c4125800f001a03da007c0331fa100367fa8d9d029205c4002c24f0021000e0038015000600349028171027e00147fa85650292091434f8571065e2a8442288190b42152c26d40058002001c00a8003001a48140b8813f015e02040078013000205c434f8571009a006c083883d1022)) (q (ReplayFast.packedGroup 3 0x3940b881550181002e0008005000e3c340c28f4b002e007c1428549016602bc0408003005e02245258121001609140068175006202443ac8e5d1eae053a006c00b000e0074001808904d5002e003801d0006015400581c1000d002e0008007016602bc14092a10002001c2f985e3000a0a1405985490242292c78681851e96005c00f80af0102000c017808910ca00240b88175006200e4069400982b20cbc0138142800f0604049806b07de000400380af0102000c01787a4800f056c001400580fa001400e80510301001609f80070002000c0a680af010200bc04587591cba00140c4800b000202bc0408003005e) (ReplayFast.packedGroup 0 0x36c0008005000e3c340c28f4b003e0074001800b02f22bd4128800910ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28882 : (runProg 6 (evenMask 217) (s28882,get4 s28882 0) p28882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h24 h38 h39 h46 h52 h72 h77 h82 h85 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s28882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R Z4806 u8 8) u72 72),Z909,Z909⟩,⟨(R Z1735 u38 38),(R (R (R Z6825 u24 24) u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2923 57),(R (R Z7771 u99 99) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3979 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,Z5734,Z1184,Z1184⟩,⟨(R u108 Z2159 108),(R Z7004 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z6204 u104 104),Z1394,Z1394⟩,⟨Z2433,(R (R Z7253 u52 52) u116 116),Z2433,Z2433⟩,Z3281⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4580,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1546,(R Z6582 u99 99),Z1546,Z1546⟩,⟨(R u101 Z2734 101),(R Z7528 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z4849 u8 8) u72 72),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1822,(R (R Z6878 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u121 Z2942 121),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4022 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1245,Z5962,Z1245,Z1245⟩,⟨(R u108 Z2254 108),(R (R Z7078 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3186⟩,⟨⟨(R u108 Z598 108),Z4352,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1426 91),Z6344,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2480 108),Z7290,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3302⟩,⟨⟨Z760,Z4656,Z760,Z760⟩,⟨(R u27 Z1572 27),(R Z6622 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2778 u38 38),(R (R (R Z7561 u52 52) u82 82) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R Z6932 u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6058,Z1307,Z1307⟩,⟨(R u108 Z2272 108),(R Z7143 u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3234⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),Z4428,(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨Z1502,(R Z6396 u82 82),Z1502,Z1502⟩,⟨(R Z2563 u52 52),Z7442,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3322⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨(R Z1630 u24 24),Z6731,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2815,(R (R (R (R Z7663 u24 24) u52 52) u104 104) u116 116),Z2815,Z2815⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z5431,Z1141,Z1141⟩,⟨Z2064,(R Z6957 u82 82),Z2064,Z2064⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z501,Z4180,Z501,Z501⟩,⟨(R u27 Z1377 27),(R Z6114 u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R Z7205 u82 82),Z2388,Z2388⟩,Z3265⟩,⟨⟨Z683,Z4516,Z683,Z683⟩,⟨Z1527,(R (R Z6517 u52 52) u116 116),Z1527,Z1527⟩,⟨(R Z2642 u116 116),Z7482,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3378⟩,⟨⟨Z826,(R (R Z4757 u8 8) u72 72),Z826,Z826⟩,⟨Z1653,Z6783,Z1653,Z1653⟩,⟨Z2858,(R (R Z7727 u52 52) u116 116),Z2858,Z2858⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4816 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1759,(R (R Z6835 u52 52) u116 116),Z1759,Z1759⟩,⟨(R u121 Z2930 121),(R (R Z7775 u99 99) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z247,(R (R Z3988 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1196 u85 85),Z5748,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2181,(R Z7011 u104 104),Z2181,Z2181⟩,(R u121 Z3149 121)⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨(R u27 Z1398 27),Z6224,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2438 46),(R Z7262 u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3289⟩,⟨⟨(R u13 Z728 13),Z4596,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1550,(R (R (R Z6588 u52 52) u99 99) u116 116),Z1550,Z1550⟩,⟨Z2754,(R (R Z7534 u82 82) u99 99),Z2754,Z2754⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4861 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6892 u99 99),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2946,(R Z7816 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4032 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1251 u72 72),(R Z5994 u99 99),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2258 108),(R (R (R Z7091 u52 52) u82 82) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3197⟩,⟨⟨(R u108 Z604 108),Z4368,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1446,(R Z6358 u82 82),Z1446,Z1446⟩,⟨(R u57 Z2499 57),(R (R (R Z7407 u52 52) u82 82) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3306⟩,⟨⟨(R Z772 u77 77),Z4672,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u91 Z1586 91),Z6682,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2794,(R (R (R Z7639 u24 24) u52 52) u116 116),Z2794,Z2794⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1101 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1937 101),(R Z6938 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,⟨Z1331,(R Z6070 u104 104),Z1331,Z1331⟩,⟨(R u101 Z2313 101),(R (R Z7167 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3241⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨Z1509,(R Z6474 u24 24),Z1509,Z1509⟩,⟨(R (R Z2589 u82 82) u116 116),Z7450,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3331⟩,⟨⟨(R Z803 u8 8),(R (R Z4736 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,Z6749,Z1640,Z1640⟩,⟨(R Z2830 u39 39),(R Z7679 u24 24),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3613⟩⟩,⟨⟨⟨Z151,Z3863,Z151,Z151⟩,⟨(R Z1145 u85 85),Z5443,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2112,(R (R (R Z6978 u24 24) u52 52) u116 116),Z2112,Z2112⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z508,Z4204,Z508,Z508⟩,⟨(R u91 Z1381 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7212 u82 82),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3269⟩,⟨⟨(R u46 Z687 46),Z4532,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1534,Z6526,Z1534,Z1534⟩,⟨Z2700,Z7487,Z2700,Z2700⟩,Z3385⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4764 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1657,(R (R Z6789 u52 52) u116 116),Z1657,Z1657⟩,⟨Z2867,(R Z7736 u99 99),Z2867,Z2867⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,(R (R Z6848 u99 99) u104 104),Z1763,Z1763⟩,⟨(R u121 Z2934 121),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4000 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1229,Z5778,Z1229,Z1229⟩,⟨(R Z2195 u44 44),Z7029,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3160⟩,⟨⟨Z582,Z4328,Z582,Z582⟩,⟨(R u27 Z1402 27),Z6308,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2449 46),(R Z7269 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3294⟩,⟨⟨(R u13 Z735 13),Z4616,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u27 Z1558 27),(R Z6594 u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2762,(R (R Z7541 u82 82) u104 104),Z2762,Z2762⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1046 21),(R (R Z4869 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1890 101),(R Z6903 u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2950 57),Z7846,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4044 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6016 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2263 108),(R Z7119 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3206⟩,⟨⟨Z608,Z4388,Z608,Z608⟩,⟨(R u13 Z1457 13),(R (R Z6372 u82 82) u104 104),(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨(R u121 Z2525 121),(R (R Z7425 u24 24) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3312⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨(R u91 Z1596 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2802,(R (R (R Z7648 u24 24) u52 52) u116 116),Z2802,Z2802⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1105 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1999 101),Z6944,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨(R Z1355 u82 82),(R (R Z6086 u52 52) u116 116),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 Z2345 46),Z7191,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3251⟩,⟨⟨(R u46 (R u13 Z675 13) 46),Z4468,(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨Z1513,(R (R (R Z6479 u24 24) u52 52) u116 116),Z1513,Z1513⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7457 u52 52) u99 99) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3351⟩,⟨⟨Z809,(R (R Z4741 u8 8) u72 72),Z809,Z809⟩,⟨Z1644,(R Z6755 u99 99),Z1644,Z1644⟩,⟨Z2847,(R (R (R Z7684 u24 24) u52 52) u116 116),Z2847,Z2847⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1160 21),Z5468,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u46 Z2134 46),(R Z6983 u99 99),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u27 Z515 27),Z4228,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1385 91),(R Z6178 u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2416,(R (R (R Z7234 u24 24) u52 52) u116 116),Z2416,Z2416⟩,Z3273⟩,⟨⟨(R u46 Z691 46),Z4548,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1538,(R (R Z6554 u52 52) u116 116),Z1538,Z1538⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R (R Z7508 u24 24) u52 52) u82 82) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3415⟩,⟨⟨Z894,(R (R Z4778 u8 8) u72 72),Z894,Z894⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6794 u24 24) u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2889,(R Z7745 u104 104),Z2889,Z2889⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R (R Z4843 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1788 u39 39),(R Z6860 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2938 121),(R Z7795 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4010 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1236,Z5850,Z1236,Z1236⟩,⟨(R u108 Z2250 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3173⟩,⟨⟨(R Z590 u44 44),Z4342,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z6333 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2460 u44 44),Z7285,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3298⟩,⟨⟨Z755,Z4636,Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2771,(R (R Z7545 u82 82) u104 104),Z2771,Z2771⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3791,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1053 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1894 101),(R Z6909 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6034,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2267 108),Z7134,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3210 u110 110)⟩,⟨⟨Z612,Z4408,Z612,Z612⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R (R Z6388 u52 52) u82 82) u116 116),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2551,(R Z7431 u24 24),Z2551,Z2551⟩,Z3316⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨Z1622,Z6704,Z1622,Z1622⟩,⟨Z2806,(R (R (R (R Z7656 u24 24) u52 52) u99 99) u116 116),Z2806,Z2806⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,Z5099,Z1115,Z1115⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z6949 u82 82),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,⟨(R u27 Z1363 27),Z6094,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7199,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3260⟩,⟨⟨(R u13 Z679 13),Z4492,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1520,(R Z6485 u24 24),Z1520,Z1520⟩,⟨(R Z2616 u52 52),(R Z7465 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3372⟩,⟨⟨Z819,(R (R Z4751 u8 8) u72 72),Z819,Z819⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,⟨Z2854,Z7694,Z2854,Z2854⟩,Z3637⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3883,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,Z5634,Z1180,Z1180⟩,⟨(R u108 Z2145 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u27 Z531 27),Z4256,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z6190,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R Z7239 u99 99),Z2429,Z2429⟩,Z3277⟩,⟨⟨Z714,Z4564,Z714,Z714⟩,⟨Z1542,(R (R Z6569 u99 99) u104 104),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7520 u82 82),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3432⟩,⟨⟨Z904,(R (R Z4797 u8 8) u72 72),Z904,Z904⟩,⟨Z1712,(R (R (R Z6802 u52 52) u82 82) u116 116),Z1712,Z1712⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7764 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R (R Z4807 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1737 u38 38),(R Z6826 u24 24),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2924 57),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3980 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,Z5735,Z1193,Z1193⟩,⟨Z2163,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2163,Z2163⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z4292,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R (R Z6218 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R (R Z7257 u99 99) u104 104),Z2434,Z2434⟩,Z3282⟩,⟨⟨(R Z723 u110 110),Z4584,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1547,(R (R (R Z6585 u52 52) u99 99) u116 116),Z1547,Z1547⟩,⟨(R u101 Z2738 101),(R Z7529 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4852 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1825,(R (R Z6879 u52 52) u116 116),Z1825,Z1825⟩,⟨(R u121 Z2943 121),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4023 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1248 u72 72),(R Z5974 u82 82),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2255 108),Z7081,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3188⟩,⟨⟨(R u108 Z600 108),Z4356,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1427 91),(R (R Z6353 u24 24) u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7400 u82 82),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3303⟩,⟨⟨Z768,Z4660,Z768,Z768⟩,⟨(R u91 Z1580 91),(R Z6624 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2779 u38 38),(R (R (R Z7562 u52 52) u82 82) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4887 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R Z6934 u24 24),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z6060,Z1324,Z1324⟩,⟨(R u108 Z2273 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3236⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),Z4432,(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨Z1504,(R Z6454 u24 24),Z1504,Z1504⟩,⟨Z2573,(R Z7445 u104 104),Z2573,Z2573⟩,Z3323⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1631 u24 24),Z6737,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2817,(R (R Z7664 u24 24) u104 104),Z2817,Z2817⟩,Z3579⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3860,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5432,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u57 Z2067 57),(R Z6958 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3052⟩,⟨⟨Z504,Z4184,Z504,Z504⟩,⟨(R u91 Z1378 91),Z6126,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R (R Z7207 u82 82) u104 104),Z2389,Z2389⟩,Z3266⟩,⟨⟨(R u46 Z684 46),Z4520,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1529,(R (R Z6518 u52 52) u116 116),Z1529,Z1529⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7483 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3380⟩,⟨⟨(R Z827 u72 72),(R (R Z4758 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1654,(R Z6784 u99 99),Z1654,Z1654⟩,⟨Z2859,(R (R Z7728 u52 52) u116 116),Z2859,Z2859⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3721,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R (R Z4819 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,Z6836,Z1760,Z1760⟩,⟨(R u121 Z2931 121),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3990 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1199,Z5750,Z1199,Z1199⟩,⟨Z2188,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2188,Z2188⟩,(R u121 Z3150 121)⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u27 Z1399 27),Z6226,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2439 46),(R Z7263 u99 99),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3291⟩,⟨⟨Z729,Z4600,Z729,Z729⟩,⟨Z1551,(R Z6589 u99 99),Z1551,Z1551⟩,⟨Z2755,(R (R (R (R Z7535 u52 52) u82 82) u99 99) u116 116),Z2755,Z2755⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4862 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1883 37),(R (R Z6897 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2947 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z343,(R (R Z4035 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1252 u72 72),(R Z5998 u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2260 108),(R Z7092 u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3199⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨Z1447,(R Z6362 u82 82),Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R Z7408 u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3307⟩,⟨⟨(R Z773 u77 77),Z4676,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1590 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2797,(R Z7640 u24 24),Z2797,Z2797⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1102 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1938 101),Z6941,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,⟨Z1345,(R Z6072 u104 104),Z1345,Z1345⟩,⟨(R u101 Z2316 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245⟩,⟨⟨(R u13 Z672 13),Z4456,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1510,(R Z6476 u24 24),Z1510,Z1510⟩,⟨(R (R Z2590 u82 82) u116 116),Z7451,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3337⟩,⟨⟨Z804,(R (R Z4737 u8 8) u72 72),Z804,Z804⟩,⟨Z1641,(R Z6750 u82 82),Z1641,Z1641⟩,⟨Z2837,(R Z7680 u24 24),Z2837,Z2837⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨(R (R Z1146 u82 82) u85 85),Z5452,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2117,(R Z6979 u24 24),Z2117,Z2117⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z509,Z4212,Z509,Z509⟩,⟨(R u91 Z1382 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7229 u24 24) u99 99),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3270⟩,⟨⟨Z688,Z4536,Z688,Z688⟩,⟨Z1535,(R Z6534 u99 99),Z1535,Z1535⟩,⟨(R u37 Z2703 37),(R (R Z7502 u24 24) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3386⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4766 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1658,Z6790,Z1658,Z1658⟩,⟨Z2873,(R (R (R Z7737 u52 52) u99 99) u116 116),Z2873,Z2873⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),(R (R Z4836 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,(R (R (R Z6852 u52 52) u99 99) u116 116),Z1773,Z1773⟩,⟨(R u121 Z2935 121),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z290,(R (R Z4002 u8 8) u72 72),Z290,Z290⟩,⟨Z1231,Z5805,Z1231,Z1231⟩,⟨(R u108 Z2197 108),Z7030,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R Z587 u44 44),Z4332,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1403 27),(R Z6318 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2450 46),(R Z7271 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3295⟩,⟨⟨(R u13 Z738 13),Z4620,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u27 Z1559 27),(R Z6610 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2764,(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116),Z2764,Z2764⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1047 21),(R (R Z4870 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1891 101),Z6906,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2951 57),(R (R Z7849 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4048 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6018,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2264 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u108 Z609 108),Z4396,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R (R Z6385 u52 52) u82 82) u116 116),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u121 Z2529 121),(R (R Z7426 u24 24) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3313⟩,⟨⟨Z778,Z4692,Z778,Z778⟩,⟨(R u91 Z1597 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2803,(R Z7649 u24 24),Z2803,Z2803⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z4906,Z1112,Z1112⟩,⟨(R u101 Z2000 101),Z6945,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,⟨Z1356,(R (R Z6087 u52 52) u116 116),Z1356,Z1356⟩,⟨(R u46 Z2348 46),Z7192,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3252⟩,⟨⟨(R u13 Z676 13),Z4472,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1515,(R (R (R Z6480 u24 24) u52 52) u116 116),Z1515,Z1515⟩,⟨Z2594,(R Z7460 u99 99),Z2594,Z2594⟩,Z3352⟩,⟨⟨Z813,(R (R Z4744 u8 8) u72 72),Z813,Z813⟩,⟨Z1646,(R Z6756 u104 104),Z1646,Z1646⟩,⟨Z2850,(R Z7686 u24 24),Z2850,Z2850⟩,Z3632⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨(R u21 Z1162 21),Z5469,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u46 Z2135 46),(R (R Z6988 u52 52) u116 116),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R Z6180 u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R Z7235 u24 24),Z2418,Z2418⟩,Z3274⟩,⟨⟨Z708,Z4552,Z708,Z708⟩,⟨Z1539,(R (R Z6556 u52 52) u116 116),Z1539,Z1539⟩,⟨(R u37 Z2712 37),(R (R Z7509 u24 24) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3417⟩,⟨⟨Z896,(R (R Z4781 u8 8) u72 72),Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6795 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2894,(R Z7746 u104 104),Z2894,Z2894⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R (R Z4845 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1791 u39 39),(R Z6862 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2939 121),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4012 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1238,Z5869,Z1238,Z1238⟩,⟨(R u108 Z2251 108),(R Z7041 u24 24),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R Z591 u44 44),Z4343,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1423 91),(R (R Z6334 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2467 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3299⟩,⟨⟨Z757,Z4644,Z757,Z757⟩,⟨(R u27 Z1566 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2774 u38 38),(R (R (R Z7557 u52 52) u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1060 21),(R (R Z4878 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1895 101),Z6912,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z408 1),Z4072,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6046 u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7140 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211⟩,⟨⟨(R u13 Z621 13),Z4412,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R (R Z1499 u77 77) u85 85),(R Z6390 u82 82),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2558,Z7434,Z2558,Z2558⟩,Z3317⟩,⟨⟨Z789,Z4712,Z789,Z789⟩,⟨(R Z1627 u24 24),Z6721,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2807,(R (R Z7657 u24 24) u99 99),Z2807,Z2807⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z6950 u82 82) u99 99),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z485,Z4164,Z485,Z485⟩,⟨(R u27 Z1365 27),Z6096,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7200,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3262⟩,⟨⟨(R u46 (R u13 Z680 13) 46),Z4500,(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨Z1524,(R Z6486 u24 24),Z1524,Z1524⟩,⟨(R Z2619 u52 52),(R (R Z7479 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3373⟩,⟨⟨Z822,(R (R Z4752 u8 8) u72 72),Z822,Z822⟩,⟨Z1650,Z6762,Z1650,Z1650⟩,⟨Z2855,(R (R (R Z7701 u52 52) u99 99) u116 116),Z2855,Z2855⟩,Z3639⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3891,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,Z5637,Z1181,Z1181⟩,⟨(R u108 Z2147 108),Z6998,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z6194,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R (R Z7244 u52 52) u116 116),Z2430,Z2430⟩,Z3278⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4568,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1543,(R (R Z6570 u99 99) u104 104),Z1543,Z1543⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7523 u82 82) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3433⟩,⟨⟨Z905,(R (R Z4800 u8 8) u72 72),Z905,Z905⟩,⟨Z1726,(R Z6803 u82 82),Z1726,Z1726⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7765 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R (R Z4808 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1749,(R Z6827 u24 24),Z1749,Z1749⟩,⟨(R u57 Z2926 57),(R (R Z7773 u99 99) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3983 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z5736,Z1194,Z1194⟩,⟨(R Z2168 u110 110),(R Z7006 u99 99),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z557 91),Z4300,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R (R Z6220 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R Z7260 u99 99),Z2435,Z2435⟩,Z3283⟩,⟨⟨Z724,Z4588,Z724,Z724⟩,⟨Z1548,(R (R (R Z6586 u52 52) u99 99) u116 116),Z1548,Z1548⟩,⟨(R u101 Z2740 101),(R Z7530 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z4858 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1831,(R (R Z6880 u52 52) u116 116),Z1831,Z1831⟩,⟨(R u121 Z2944 121),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4024 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1249,Z5986,Z1249,Z1249⟩,⟨(R u108 Z2256 108),(R Z7085 u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3193⟩,⟨⟨Z602,Z4360,Z602,Z602⟩,⟨(R u91 Z1428 91),(R (R Z6354 u24 24) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),(R Z7401 u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3304⟩,⟨⟨Z770,Z4664,Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z6674 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2790,(R (R (R Z7563 u52 52) u82 82) u116 116),Z2790,Z2790⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z4888 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z6935,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,⟨Z1329,Z6062,Z1329,Z1329⟩,⟨(R u108 Z2274 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3239⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),Z4436,(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨Z1505,(R (R Z6462 u24 24) u104 104),Z1505,Z1505⟩,⟨Z2584,Z7448,Z2584,Z2584⟩,Z3326⟩,⟨⟨(R Z799 u8 8),Z4732,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1632 u24 24),(R Z6739 u99 99),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2819,(R (R Z7665 u24 24) u104 104),Z2819,Z2819⟩,Z3598⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R (R Z1143 u82 82) u85 85),Z5433,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2093 121),(R Z6972 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z506,Z4188,Z506,Z506⟩,⟨(R u91 Z1379 91),Z6130,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R Z7210 u82 82),Z2392,Z2392⟩,Z3267⟩,⟨⟨Z685,Z4524,Z685,Z685⟩,⟨Z1530,(R (R Z6519 u52 52) u116 116),Z1530,Z1530⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7484 u52 52) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3382⟩,⟨⟨(R Z828 u72 72),(R (R Z4759 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1655,(R Z6785 u104 104),Z1655,Z1655⟩,⟨Z2861,(R (R Z7729 u52 52) u116 116),Z2861,Z2861⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z4826 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1761,(R (R Z6844 u52 52) u116 116),Z1761,Z1761⟩,⟨(R u121 Z2932 121),(R Z7788 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3992 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z5774,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2193 u44 44),(R Z7013 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3155⟩,⟨⟨Z570,Z4324,Z570,Z570⟩,⟨(R u27 Z1400 27),(R Z6296 u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,(R Z7267 u104 104),Z2443,Z2443⟩,Z3292⟩,⟨⟨Z732,Z4604,Z732,Z732⟩,⟨Z1552,(R Z6590 u99 99),Z1552,Z1552⟩,⟨Z2757,(R (R Z7536 u82 82) u99 99),Z2757,Z2757⟩,Z3469⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4863 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),Z6900,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45)⟩,⟨(R u57 Z2948 57),(R (R Z7844 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z346,(R (R Z4036 u8 8) u72 72),Z346,Z346⟩,⟨(R Z1253 u72 72),(R Z6000 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2261 108),(R (R (R Z7114 u24 24) u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3202⟩,⟨⟨(R u108 Z606 108),Z4380,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u13 Z1450 13),(R (R Z6366 u82 82) u99 99),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u121 Z2519 121),(R Z7409 u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3308⟩,⟨⟨(R Z774 u77 77),Z4680,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1591 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2800,(R Z7642 u24 24),Z2800,Z2800⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1103 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1941 101),(R (R Z6942 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1349,Z6082,Z1349,Z1349⟩,⟨(R u46 Z2341 46),(R (R Z7169 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3246⟩,⟨⟨(R u13 Z673 13),Z4460,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1511,(R (R (R Z6477 u24 24) u52 52) u116 116),Z1511,Z1511⟩,⟨(R (R Z2591 u82 82) u116 116),Z7452,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3339⟩,⟨⟨Z806,(R (R Z4738 u8 8) u72 72),Z806,Z806⟩,⟨Z1642,(R Z6752 u24 24),Z1642,Z1642⟩,⟨Z2839,(R (R (R Z7682 u24 24) u52 52) u116 116),Z2839,Z2839⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1147 u82 82),Z5454,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u46 Z2122 46),(R Z6980 u24 24),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u108 Z3090 108)⟩,⟨⟨Z510,Z4216,Z510,Z510⟩,⟨(R u91 Z1383 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2411,(R (R Z7230 u24 24) u104 104),Z2411,Z2411⟩,Z3271⟩,⟨⟨(R u46 Z689 46),Z4540,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1536,(R Z6538 u104 104),Z1536,Z1536⟩,⟨(R u37 Z2706 37),(R (R (R Z7504 u24 24) u82 82) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3390⟩,⟨⟨Z885,(R (R Z4769 u8 8) u72 72),Z885,Z885⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6791,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7740 u99 99),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z982 91),(R (R Z4839 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1774,(R Z6858 u104 104),Z1774,Z1774⟩,⟨(R u121 Z2936 121),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4004 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1232,Z5847,Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u46 Z3168 46)⟩,⟨⟨(R Z588 u44 44),Z4336,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1404 27),(R Z6320 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2451 46),(R (R Z7283 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3296⟩,⟨⟨(R u13 Z739 13),Z4624,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u27 Z1560 27),(R Z6612 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2766,(R (R Z7543 u82 82) u104 104),Z2766,Z2766⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1049 21),(R (R Z4872 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u101 Z1892 101),Z6907,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2952 57),(R (R Z7850 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z350 u72 72),Z4052,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6022,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R Z7128 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u108 Z610 108),Z4400,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1495 u85 85),(R (R (R Z6386 u52 52) u82 82) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,(R Z7429 u24 24),Z2541,Z2541⟩,Z3314⟩,⟨⟨Z783,Z4696,Z783,Z783⟩,⟨(R u91 Z1598 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2804,(R (R (R Z7652 u24 24) u99 99) u104 104),Z2804,Z2804⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,Z5071,Z1113,Z1113⟩,⟨Z2028,(R (R Z6947 u24 24) u82 82),Z2028,Z2028⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z481,Z4144,Z481,Z481⟩,⟨(R Z1357 u82 82),(R (R Z6088 u52 52) u116 116),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z7194 u104 104),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3258⟩,⟨⟨(R u13 Z677 13),Z4476,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1516,(R Z6482 u24 24),Z1516,Z1516⟩,⟨Z2606,(R Z7463 u104 104),Z2606,Z2606⟩,Z3353⟩,⟨⟨Z815,(R (R Z4747 u8 8) u72 72),Z815,Z815⟩,⟨Z1647,Z6759,Z1647,Z1647⟩,⟨Z2852,(R Z7688 u99 99),Z2852,Z2852⟩,Z3633⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨(R u21 Z1164 21),Z5472,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 Z2136 46),Z6990,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3105⟩,⟨⟨(R u27 Z522 27),Z4240,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z6186 u24 24),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R Z7236 u24 24),Z2424,Z2424⟩,Z3275⟩,⟨⟨Z709,Z4556,Z709,Z709⟩,⟨Z1540,Z6558,Z1540,Z1540⟩,⟨(R u37 Z2714 37),(R (R Z7513 u82 82) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3418⟩,⟨⟨Z898,(R (R Z4784 u8 8) u72 72),Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6796 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2900,(R (R Z7759 u52 52) u116 116),Z2900,Z2900⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3752,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R (R Z4846 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1818,(R (R Z6874 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u121 Z2940 121),(R Z7809 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z298,(R (R Z4016 u8 8) u72 72),Z298,Z298⟩,⟨Z1240,Z5954,Z1240,Z1240⟩,⟨(R u108 Z2252 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z593,Z4344,Z593,Z593⟩,⟨(R u91 Z1424 91),(R (R Z6335 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2468 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3300⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨(R u27 Z1570 27),(R Z6618 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2776 u38 38),(R Z7558 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4884 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1896 101),(R (R Z6913 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4084,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6053 u24 24),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2269 108),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3219⟩,⟨⟨(R u13 Z624 13),Z4416,(R u13 Z624 13),(R u13 Z624 13)⟩,⟨Z1500,(R Z6392 u82 82),Z1500,Z1500⟩,⟨Z2560,(R (R Z7440 u52 52) u116 116),Z2560,Z2560⟩,Z3319⟩,⟨⟨Z790,Z4716,Z790,Z790⟩,⟨(R Z1628 u24 24),(R Z6723 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2811,(R (R Z7658 u24 24) u99 99),Z2811,Z2811⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,Z5153,Z1136,Z1136⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6951 u82 82) u104 104),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z497,Z4168,Z497,Z497⟩,⟨(R u27 Z1371 27),Z6098,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z7203 u24 24) u82 82),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3263⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z4504,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨Z1525,Z6494,Z1525,Z1525⟩,⟨Z2633,Z7480,Z2633,Z2633⟩,Z3375⟩,⟨⟨(R Z824 u72 72),(R (R Z4753 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1651,Z6763,Z1651,Z1651⟩,⟨Z2856,(R (R (R Z7708 u52 52) u104 104) u116 116),Z2856,Z2856⟩,Z3641⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3975 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1182,Z5639,Z1182,Z1182⟩,⟨(R u108 Z2157 108),Z7000,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z6198 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,Z7246,Z2431,Z2431⟩,Z3279⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4572,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1544,(R (R Z6571 u99 99) u104 104),Z1544,Z1544⟩,⟨(R u101 Z2729 101),(R Z7526 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3437⟩,⟨⟨Z906,(R (R Z4802 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1733 u38 38),(R (R Z6821 u24 24) u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7767,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),(R (R Z4809 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1752,Z6829,Z1752,Z1752⟩,⟨(R u57 Z2929 57),(R (R Z7774 u99 99) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3984 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),Z5747,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,(R Z7007 u99 99),Z2170,Z2170⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z6222,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2437 46),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3284⟩,⟨⟨(R u13 Z726 13),Z4592,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1549,(R (R (R Z6587 u52 52) u99 99) u116 116),Z1549,Z1549⟩,⟨Z2753,(R (R (R Z7531 u82 82) u99 99) u104 104),Z2753,Z2753⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4859 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u108 Z1859 108),Z6881,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2945 121),(R Z7815 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4028 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1250 u72 72),Z5990,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2257 108),(R (R Z7086 u82 82) u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3195⟩,⟨⟨Z603,Z4364,Z603,Z603⟩,⟨(R u91 Z1429 91),(R (R Z6355 u24 24) u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2493 57),(R (R Z7403 u82 82) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3305⟩,⟨⟨(R Z771 u77 77),Z4668,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1585 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2792,(R Z7564 u82 82),Z2792,Z2792⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1100 21),(R (R Z4890 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1904 101),Z6936,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z462,Z4112,Z462,Z462⟩,⟨Z1330,(R Z6066 u99 99),Z1330,Z1330⟩,⟨(R u108 Z2275 108),Z7165,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3240⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4444,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨Z1507,(R (R Z6464 u24 24) u104 104),Z1507,Z1507⟩,⟨(R Z2588 u116 116),(R (R Z7449 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3327⟩,⟨⟨(R Z801 u8 8),(R (R Z4733 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1635,(R (R Z6744 u52 52) u116 116),Z1635,Z1635⟩,⟨Z2824,(R (R (R Z7678 u24 24) u52 52) u116 116),Z2824,Z2824⟩,Z3603⟩⟩,⟨⟨⟨Z149,Z3862,Z149,Z149⟩,⟨(R (R Z1144 u82 82) u85 85),Z5441,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u121 Z2109 121),(R Z6977 u24 24),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3074 u52 52)⟩,⟨⟨Z507,Z4196,Z507,Z507⟩,⟨(R u91 Z1380 91),(R Z6138 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,(R (R (R Z7211 u52 52) u82 82) u116 116),Z2401,Z2401⟩,Z3268⟩,⟨⟨(R u46 Z686 46),Z4528,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1533,Z6522,Z1533,Z1533⟩,⟨(R Z2646 u99 99),(R (R Z7485 u52 52) u116 116),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3384⟩,⟨⟨(R Z829 u72 72),(R (R Z4761 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1656,Z6788,Z1656,Z1656⟩,⟨Z2862,(R (R Z7733 u99 99) u104 104),Z2862,Z2862⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1762,Z6847,Z1762,Z1762⟩,⟨(R u121 Z2933 121),(R Z7789 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1228,Z5777,Z1228,Z1228⟩,⟨(R Z2194 u44 44),(R (R Z7027 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3158⟩,⟨⟨Z576,Z4327,Z576,Z576⟩,⟨(R u27 Z1401 27),(R Z6304 u24 24),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2444,Z2444⟩,Z3293⟩,⟨⟨Z733,Z4608,Z733,Z733⟩,⟨(R u27 Z1554 27),(R Z6591 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2758,(R (R Z7537 u82 82) u99 99),Z2758,Z2758⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),(R (R Z4867 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1889 101),Z6902,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2949 57),(R (R Z7845 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4040 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,(R (R Z6014 u52 52) u116 116),Z1254,Z1254⟩,⟨(R u108 Z2262 108),Z7118,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u108 Z607 108),Z4384,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z6370 u82 82) u104 104),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u121 Z2523 121),(R Z7424 u24 24),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3310⟩,⟨⟨(R Z776 u77 77),Z4684,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1592 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2801,(R (R Z7644 u24 24) u104 104),Z2801,Z2801⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u21 Z1104 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1998 101),Z6943,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z475,Z4132,Z475,Z475⟩,⟨(R Z1354 u82 82),(R (R Z6085 u52 52) u116 116),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u46 Z2342 46),(R Z7188 u82 82),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3247⟩,⟨⟨(R u13 Z674 13),Z4464,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1512,(R (R (R Z6478 u24 24) u52 52) u116 116),Z1512,Z1512⟩,⟨(R Z2592 u82 82),(R (R Z7453 u99 99) u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3341⟩,⟨⟨Z807,(R (R Z4739 u8 8) u72 72),Z807,Z807⟩,⟨Z1643,Z6753,Z1643,Z1643⟩,⟨Z2841,(R (R (R Z7683 u24 24) u52 52) u116 116),Z2841,Z2841⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z5462,Z1148,Z1148⟩,⟨(R u46 Z2124 46),Z6982,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u108 Z3094 108)⟩,⟨⟨Z511,Z4220,Z511,Z511⟩,⟨(R u91 Z1384 91),Z6174,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R Z7233 u24 24),Z2414,Z2414⟩,Z3272⟩,⟨⟨(R u46 Z690 46),Z4544,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1537,(R Z6540 u104 104),Z1537,Z1537⟩,⟨(R u37 Z2708 37),(R (R Z7507 u24 24) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3412⟩,⟨⟨Z887,(R (R Z4772 u8 8) u72 72),Z887,Z887⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6792,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2887,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2887,Z2887⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R Z4842 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1787 u39 39),(R (R (R Z6859 u52 52) u104 104) u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2937 121),(R Z7794 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4008 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1234,Z5848,Z1234,Z1234⟩,⟨(R Z2222 u99 99),(R (R Z7032 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u46 Z3172 46)⟩,⟨⟨(R Z589 u44 44),Z4340,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),Z6332,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2455,Z7284,Z2455,Z2455⟩,Z3297⟩,⟨⟨Z742,Z4628,Z742,Z742⟩,⟨(R u27 Z1564 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2768,(R (R Z7544 u82 82) u104 104),Z2768,Z2768⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1051 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1893 101),(R Z6908 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2953 57),(R (R Z7851 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z352,Z4064,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6030,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u108 Z611 108),Z4404,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1496 u77 77),(R (R (R Z6387 u52 52) u82 82) u116 116),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2547,(R (R (R Z7430 u24 24) u52 52) u116 116),Z2547,Z2547⟩,Z3315⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨Z1606,Z6702,Z1606,Z1606⟩,⟨Z2805,(R (R Z7655 u24 24) u99 99),Z2805,Z2805⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z5095,Z1114,Z1114⟩,⟨(R (R Z2032 u38 38) u39 39),(R Z6948 u82 82),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z482,Z4156,Z482,Z482⟩,⟨(R Z1358 u82 82),Z6090,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z7198 u52 52) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3259⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z4480,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1518,(R Z6484 u24 24),Z1518,Z1518⟩,⟨Z2613,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2613,Z2613⟩,Z3359⟩,⟨⟨Z816,(R (R Z4748 u8 8) u72 72),Z816,Z816⟩,⟨Z1648,(R (R Z6760 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2853,(R (R Z7693 u52 52) u116 116),Z2853,Z2853⟩,Z3635⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,⟨(R Z1173 u24 24),Z5545,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2141 u44 44),(R Z6992 u99 99),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z528 27),Z4252,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1389 91),(R Z6188 u24 24),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z7237 u24 24),Z2427,Z2427⟩,Z3276⟩,⟨⟨Z711,Z4560,Z711,Z711⟩,⟨Z1541,Z6562,Z1541,Z1541⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7518 u52 52) u82 82) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3420⟩,⟨⟨Z901,(R (R Z4789 u8 8) u72 72),Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6798 u82 82) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7763 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R (R Z4847 u8 8) u72 72),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1819,Z6876,Z1819,Z1819⟩,⟨(R u121 Z2941 121),(R Z7810 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z300,(R (R Z4020 u8 8) u72 72),Z300,Z300⟩,⟨Z1242,Z5958,Z1242,Z1242⟩,⟨(R u108 Z2253 108),Z7050,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u46 Z3178 46)⟩,⟨⟨Z596,Z4348,Z596,Z596⟩,⟨(R u91 Z1425 91),(R (R Z6336 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,(R (R Z7289 u52 52) u116 116),Z2471,Z2471⟩,Z3301⟩,⟨⟨Z759,Z4652,Z759,Z759⟩,⟨(R u27 Z1571 27),(R Z6620 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2777 u38 38),(R Z7559 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4885 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z6915,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4088,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6055 u24 24),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2271 108),(R Z7142 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3233⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4424,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1501,(R Z6394 u82 82),Z1501,Z1501⟩,⟨Z2561,Z7441,Z2561,Z2561⟩,Z3321⟩,⟨⟨Z793,Z4720,Z793,Z793⟩,⟨Z1629,(R (R Z6727 u52 52) u116 116),Z1629,Z1629⟩,⟨Z2813,(R (R Z7659 u24 24) u99 99),Z2813,Z2813⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z5317,Z1137,Z1137⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z6955 u52 52) u82 82) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z498,Z4176,Z498,Z498⟩,⟨(R u27 Z1372 27),Z6102,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2382,(R Z7204 u82 82),Z2382,Z2382⟩,Z3264⟩,⟨⟨Z682,Z4512,Z682,Z682⟩,⟨Z1526,(R Z6498 u99 99),Z1526,Z1526⟩,⟨(R (R Z2641 u99 99) u116 116),Z7481,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3376⟩,⟨⟨(R Z825 u72 72),(R (R Z4754 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1652,Z6782,Z1652,Z1652⟩,⟨Z2857,(R (R Z7723 u52 52) u116 116),Z2857,Z2857⟩,Z3642⟩⟩,⟨⟨⟨Z191,(R (R Z3976 u8 8) u72 72),Z191,Z191⟩,⟨Z1183,Z5691,Z1183,Z1183⟩,⟨(R u108 Z2158 108),(R (R Z7001 u99 99) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z6202 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R Z7249 u104 104),Z2432,Z2432⟩,Z3280⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4576,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1545,(R (R Z6572 u99 99) u104 104),Z1545,Z1545⟩,⟨(R u101 Z2732 101),(R (R (R Z7527 u52 52) u82 82) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3439⟩,⟨⟨Z908,(R (R Z4803 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1734 u38 38),(R Z6824 u24 24),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2917 57),Z7768,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28882 ok28882)
