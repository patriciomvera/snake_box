import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 720650715760164872) (lf 57349)) (node (lf 1335331) (lf 1144021517937393688) (lf 846766894597242916) (lf 1335331)) (node (lf 4228243487) (lf 116558702706772) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 9371972920119112007752) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 84122371432581) (lf 3506473) (lf 84667764260876) (lf 84122371432581)) (node (lf 10920724715757726105608) (lf 837761898996252712) (lf 7231970450385677025328) (lf 10920724715757726105608)) (node (lf 98531217821735768226848834) (lf 1144000077460652056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15504007335) (lf 12013060108) (lf 15504007335) (lf 15504007335))) (node (node (lf 2080579607) (lf 3424599) (lf 1062971565098647564) (lf 2080579607)) (node (lf 11879686313) (lf 878307492533633076) (lf 999920072146010204) (lf 11879686313)) (node (lf 6107619411) (lf 1035930179346415674) (lf 6107619411) (lf 6107619411)) (node (lf 15973843120) (lf 990890335318802468) (lf 15973843120) (lf 15973843120))) (node (node (lf 52228882915343) (lf 83572548526104) (lf 990876586591436826) (lf 52228882915343)) (node (lf 8120639513) (lf 1144024269602144328) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 1135002775152721966) (lf 8255152219) (lf 8255152219)) (node (lf 8389615707) (lf 120952453644339) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204359) (lf 3547567) (lf 9127854088) (lf 1204359)) (node (lf 10773348927598900822020) (lf 107215269888064) (lf 1062939679261327396) (lf 10773348927598900822020)) (node (lf 35738222010417) (lf 900812294115098664) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321377) (lf 98415417589768) (lf 15101321377) (lf 15101321377))) (node (node (lf 221195) (lf 3408183) (lf 90164651393036) (lf 221195)) (node (lf 12416524425) (lf 1116999921246863400) (lf 882808889648119868) (lf 12416524425)) (node (lf 1646729) (lf 864778000343236638) (lf 1646729) (lf 1646729)) (node (lf 1925227) (lf 12013535244) (lf 1925227) (lf 1925227))) (node (node (lf 18143619768329) (lf 3391845) (lf 8117306060842591354894) (lf 18143619768329)) (node (lf 1466531) (lf 864793392365174842) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 1026937273742819412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 974928) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031887) (lf 105562781081664) (lf 8781388857392947822624) (lf 105014032031887)) (node (lf 855787295844221082) (lf 1026938372113596502) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 1117002670294368328) (lf 16846119067) (lf 16846119067)) (node (lf 70926889558125) (lf 129754385449040) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 1071931485487415304) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 138551552606332) (lf 107764756545596) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 900825488254632000) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162274341) (lf 74772159815688) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7600770206283894702214) (lf 3440961) (lf 1048588) (lf 7600770206283894702214)) (node (lf 61026049777679) (lf 123158389948512) (lf 8707854102468317904964) (lf 61026049777679)) (node (lf 1794243) (lf 1144006674798854184) (lf 1794243) (lf 1794243)) (node (lf 200118431989860) (lf 98416626024474) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 50029859659795) (lf 3162479) (lf 846754799969337358) (lf 50029859659795)) (node (lf 466967) (lf 900827140743299136) (lf 466967) (lf 466967)) (node (lf 12618104422856248573974) (lf 1144050655263965304) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564565) (lf 96761721282608) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297071879269629976) (lf 136349106659448) (lf 882793492593016864) (lf 1297071879269629976)) (node (lf 106115557187757) (lf 1135030264486920288) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218653) (lf 9150422825756193669166) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 693629111150673928) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 738668406630367244) (lf 4765048839)) (node (lf 11745419427) (lf 954870333990141982) (lf 15838576710) (lf 11745419427)) (node (lf 55531042054213) (lf 1144039659342381156) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 87964353036300) (lf 16443547845) (lf 16443547845))) (node (node (lf 221203) (lf 3195211) (lf 107760730013708) (lf 221203)) (node (lf 1450033) (lf 900815592314437678) (lf 122054381387846) (lf 1450033)) (node (lf 5302181903) (lf 1026916383021891630) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 98417028759584) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 121508719730843) (lf 3506553) (lf 1062927585975828494) (lf 121508719730843)) (node (lf 1564823) (lf 1144021520621748288) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 963864889532268584) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 135802839941188) (lf 974951) (lf 974951))) (node (node (lf 88521223381137) (lf 878304192119652376) (lf 8707863089876363362336) (lf 88521223381137)) (node (lf 139100905971869) (lf 1135043458626453624) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364451415) (lf 7822320312737077985344) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634616894) (lf 8190993954647226564616) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 90119) (lf 14167680482238421467200) (lf 738665111048454152) (lf 90119)) (node (lf 15235063971) (lf 107213659275304) (lf 8117450188125295378468) (lf 15235063971)) (node (lf 12953575583) (lf 136349912006776) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 9150621006130030886998) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 110511187435657) (lf 3457327) (lf 738678302235164684) (lf 110511187435657)) (node (lf 92919941079177) (lf 900812293779554344) (lf 8191237171017337569328) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 6862999526919656341528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 16576544780) (lf 16711999717) (lf 16711999717))) (node (node (lf 10268893331) (lf 3391835) (lf 129750962896908) (lf 10268893331)) (node (lf 106114751733905) (lf 963869285632622644) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698586323) (lf 900825489059938368) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 1112518861339328548) (lf 1007699) (lf 1007699))) (node (node (lf 86441664369572614550765582) (lf 86871083409438) (lf 990876586591518746) (lf 86441664369572614550765582)) (node (lf 16711622837) (lf 1008922877850550356) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 1135006073687605300) (lf 6376087579) (lf 6376087579)) (node (lf 8255135803) (lf 122057803939910) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3178761) (lf 8117360100739585015816) (lf 1335435)) (node (lf 125906229436579) (lf 116561320050772) (lf 8707854084876131860516) (lf 125906229436579)) (node (lf 70922862534705) (lf 105564660170816) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778806307) (lf 806229004821676040) (lf 6778806307) (lf 6778806307))) (node (node (lf 147335430619140) (lf 3522871) (lf 1062939679260966924) (lf 147335430619140)) (node (lf 103365905588388) (lf 1144021519011135528) (lf 103362683519036) (lf 103365905588388)) (node (lf 647179) (lf 1035914786183626782) (lf 647179) (lf 647179)) (node (lf 7449960547) (lf 882803942785318926) (lf 7449960547) (lf 7449960547))) (node (node (lf 31338296188937) (lf 3408231) (lf 107761669537806) (lf 31338296188937)) (node (lf 4094074917) (lf 963872584167505978) (lf 4094074917) (lf 4094074917)) (node (lf 14832804037) (lf 1035945572509204566) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 14898937907) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 109964250185800) (lf 10738073632) (lf 122608365592719)) (node (lf 1126004372998078618) (lf 1117010368419266646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605909) (lf 1008923975818674262) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 135805658841168) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630814725) (lf 3227925) (lf 1062924286098538504) (lf 4630814725)) (node (lf 2751782947) (lf 878294296917508126) (lf 129754989428796) (lf 2751782947)) (node (lf 869299194305118384) (lf 1144019868133081152) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 990890333439754248) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 88520417992841) (lf 3227973) (lf 990888681219162124) (lf 88520417992841)) (node (lf 11142328850567594819598) (lf 136350985707640) (lf 1071964472044535876) (lf 11142328850567594819598)) (node (lf 1925259) (lf 105564660269120) (lf 1925259) (lf 1925259)) (node (lf 16980484331) (lf 738678303241830432) (lf 16980484331) (lf 16980484331))) (node (node (lf 10404369013426501148682) (lf 3482023) (lf 882783600880680974) (lf 10404369013426501148682)) (node (lf 516119) (lf 963877535526600768) (lf 516119) (lf 516119)) (node (lf 15101255893) (lf 900814494077878302) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 990888681219186736) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516225560) (lf 139647641542782) (lf 990879885126320160) (lf 10625756967207516225560)) (node (lf 103916399665309) (lf 1035953271707844708) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344076) (lf 9298276001523035996206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1139548161054572732) (lf 792708304429219848) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 78070023307276) (lf 11208302727)) (node (lf 15503515783) (lf 1026907585788018718) (lf 14898937936) (lf 15503515783)) (node (lf 125908377215173) (lf 756690509506084888) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081079461) (lf 90163376324620) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161240211) (lf 3178833) (lf 129749620408332) (lf 14161240211)) (node (lf 167130062790702) (lf 1008901983371526190) (lf 999920069864292432) (lf 167130062790702)) (node (lf 16040845519) (lf 1144009973333737518) (lf 16040845519) (lf 16040845519)) (node (lf 17114718443) (lf 87969520574496) (lf 17114718443) (lf 17114718443))) (node (node (lf 990895282853224602) (lf 3375485) (lf 738675006653104154) (lf 990895282853224602)) (node (lf 2023575) (lf 1008916277022687304) (lf 2023575) (lf 2023575)) (node (lf 15101141145) (lf 7379535391378320605224) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 1112510067393658948) (lf 2023655) (lf 2023655))) (node (node (lf 123705863938193) (lf 900827138058944536) (lf 11006427172) (lf 123705863938193)) (node (lf 9298023808194401697948) (lf 1144052856904466556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105784551419033653416149022) (lf 9371846814931498893376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140203773386943) (lf 6493947543058389352456) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 738665114269679624) (lf 286739)) (node (lf 55528088969251) (lf 95667981738030) (lf 882795695508586532) (lf 55528088969251)) (node (lf 17114325179) (lf 94568604368926) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329633) (lf 9372063005305799114848) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7379382255801213173892) (lf 3309873) (lf 990879885126008844) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 963862688562855976) (lf 990888681219424304) (lf 101716705222821)) (node (lf 44535120453641) (lf 9371810764144247308312) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 135804450734092) (lf 2040037) (lf 2040037))) (node (node (lf 10671546515) (lf 3277149) (lf 8117261024846317568014) (lf 10671546515)) (node (lf 7084346957107568115856) (lf 1026919680415924276) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 1026926278626541632) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 12616958003) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282395) (lf 107213659177000) (lf 84670985928730) (lf 105014166282395)) (node (lf 12416524441) (lf 1035944475614822484) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 900825490133680192) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 130853897093190) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597603) (lf 3178765) (lf 7231970428395444469768) (lf 1597603)) (node (lf 99517145063557) (lf 123158389817440) (lf 1071946879858491428) (lf 99517145063557)) (node (lf 96718788228421268288241712) (lf 123156846215264) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789603) (lf 12013600776) (lf 15369789603) (lf 15369789603))) (node (node (lf 9961593097067773902854) (lf 3473723) (lf 12616957964) (lf 9961593097067773902854)) (node (lf 129754989961380) (lf 107214464712756) (lf 1071964470836248644) (lf 129754989961380)) (node (lf 1679555) (lf 94569275555880) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 999897533097164814) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893321) (lf 3539303) (lf 129751902421006) (lf 10268893321)) (node (lf 134702859460773) (lf 1026927929907249210) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 1117015863360159840) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 15973376110) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104910) (lf 117660831580246) (lf 10738466848) (lf 8191210140627843104910)) (node (lf 68723570860085) (lf 1144031966183538774) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489067610) (lf 1135030262943416416) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419772) (lf 16576938064) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 107763146489989) (lf 3424537) (lf 8707854069482969071624) (lf 107763146489989)) (node (lf 6912532515) (lf 878297595452440606) (lf 120959433146436) (lf 6912532515)) (node (lf 869298094524989600) (lf 1135017066924834888) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789637) (lf 1071955126732570632) (lf 15369789637) (lf 15369789637))) (node (node (lf 792721505079378056) (lf 3162439) (lf 103358791122956) (lf 792721505079378056)) (node (lf 131403384938639) (lf 139649520590974) (lf 130849266335814) (lf 131403384938639)) (node (lf 15906611405) (lf 136350985846904) (lf 15906611405) (lf 15906611405)) (node (lf 15906676909) (lf 792721498770374688) (lf 15906676909) (lf 15906676909))) (node (node (lf 102814874558611) (lf 3506547) (lf 1071934784022298638) (lf 102814874558611)) (node (lf 1564857) (lf 1026927930309902400) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 1026915283644481566) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 882808889044140092) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 711652313336627224) (lf 87969520730144) (lf 106113677910173)) (node (lf 106115557138605) (lf 1135032463510175844) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298154428528259072156) (lf 9298023803242437673012) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 74772159496200) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3522851) (lf 1062927584632881164) (lf 1122313)) (node (lf 22542605918217) (lf 1135014319085289502) (lf 122060555403356) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 837755302798901272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 417804) (lf 1892455) (lf 1892455))) (node (node (lf 3556974597) (lf 3293521) (lf 122052099571724) (lf 3556974597)) (node (lf 11879702701) (lf 1035923581135798318) (lf 1062971565098647632) (lf 11879702701)) (node (lf 1513262256791076936) (lf 1026919681556774964) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114718415) (lf 792723702357032996) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 3539325) (lf 10335420442) (lf 1302559)) (node (lf 3825639465) (lf 1035937874786959432) (lf 3825639465) (lf 3825639465)) (node (lf 1008923978503880856) (lf 9371810772940340330536) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 1112519962998456388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454617) (lf 1008913529116033048) (lf 130852890460196) (lf 123708011454617)) (node (lf 1564735) (lf 86871888756766) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 9298276011418640646208) (lf 140202699612319) (lf 140202699612319)) (node (lf 1148553160883421374) (lf 8707556831907562078216) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 9127460872) (lf 1204357)) (node (lf 55528894275589) (lf 107214464581684) (lf 1071946878650204196) (lf 55528894275589)) (node (lf 1581121) (lf 1008893187614048286) (lf 1581121) (lf 1581121)) (node (lf 70925010214945) (lf 9372081021903331885156) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 11006148620) (lf 7379454317793767399556)) (node (lf 12416524453) (lf 1026913083346157608) (lf 8781641067768174051376) (lf 12416524453)) (node (lf 1477224663142137864) (lf 9372080980121890029592) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2040009) (lf 135804584968204) (lf 2040009) (lf 2040009))) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 6493992582353198022670) (lf 7895918115861830975622)) (node (lf 417827) (lf 1135006071473012788) (lf 417827) (lf 417827)) (node (lf 64327672045637) (lf 1008916278163537992) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 1466438) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282383) (lf 107214061830190) (lf 7231862355198526914592) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 1144030862913814612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 1135012670757371968) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 135804450734160) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 73733) (lf 3293453) (lf 74772159971336) (lf 73733)) (node (lf 125906229436549) (lf 126456924700774) (lf 11811815472) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 139649520631934) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930162520101) (lf 1112496869227397128) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 96217938927759) (lf 3277117) (lf 14764703756) (lf 96217938927759)) (node (lf 61026184060967) (lf 109962706640968) (lf 1062957271447371844) (lf 61026184060967)) (node (lf 1695939) (lf 864783497901375528) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 10335182874) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 12416393353) (lf 3244397) (lf 792711604440793102) (lf 12416393353)) (node (lf 1098979476296319140) (lf 1135009370007896122) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641372183) (lf 1144039660147687524) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 882802288551682096) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749209) (lf 125357412974692) (lf 8117360113933724549152) (lf 35736342749209)) (node (lf 1423205656265465914) (lf 1035951072684589152) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 121510733455517) (lf 1135043457082949752) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180221) (lf 120954869743667) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 8781713103371979554824) (lf 1543626759)) (node (lf 11342766243) (lf 864777999202385950) (lf 13154385988) (lf 11342766243)) (node (lf 1614019) (lf 1035951069262037088) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 98415820259340) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 792721505079378056) (lf 3408201) (lf 990899676335603724) (lf 792721505079378056)) (node (lf 1071953480082833550) (lf 837765197531136046) (lf 1071977664975962182) (lf 1071953480082833550)) (node (lf 7449747535) (lf 837765198671986734) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 1112496870838009888) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8043618171440365453450) (lf 3408249) (lf 78073916162062) (lf 8043618171440365453450)) (node (lf 1564851) (lf 1116999922857476160) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 9371846796239801221150) (lf 16711868569) (lf 16711868569)) (node (lf 16443416757) (lf 990895278289027123) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954585) (lf 107213927677976) (lf 1071944679627030560) (lf 123705863954585)) (node (lf 139101174472877) (lf 1117019164512288870) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690034719) (lf 9371846811632964010042) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023595583) (lf 1071931485486940168) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 9740205143286557491204) (lf 3375401) (lf 10334978060) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 783718703467708456) (lf 130856782774366) (lf 31338833158153)) (node (lf 56630151028807) (lf 1026906487148806168) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 103366105989132) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1243039680132481042) (lf 3490133) (lf 999920069864292364) (lf 1243039680132481042)) (node (lf 12953460911) (lf 1135014320159031342) (lf 129750962896976) (lf 12953460911)) (node (lf 184724396580936) (lf 900822190525055034) (lf 184724396580936) (lf 184724396580936)) (node (lf 1958125) (lf 90165322604580) (lf 1958125) (lf 1958125))) (node (node (lf 52229017165839) (lf 3473791) (lf 882790194729222170) (lf 52229017165839)) (node (lf 4362543129) (lf 1135017066589290568) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867118911640) (lf 9371954888128416448552) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039993) (lf 5369282611) (lf 2039993) (lf 2039993))) (node (node (lf 8265006124671624773784) (lf 1116999920173121560) (lf 8117360116132747804708) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 98966516662324) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 9371900862525073948744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808609) (lf 6493974564656153624584) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90117) (lf 70926889394241) (lf 90169080578056) (lf 90117)) (node (lf 6644080675) (lf 86871888715806) (lf 8117414159328276348964) (lf 6644080675)) (node (lf 8523341855) (lf 117658214334550) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 9372062992111659581512) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 92918464454789) (lf 3522857) (lf 990876586591076364) (lf 92918464454789)) (node (lf 10920724719606218145800) (lf 878304193193394216) (lf 882802288686039088) (lf 10920724719606218145800)) (node (lf 98530627489893313900199942) (lf 864785696656195608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 16576462860) (lf 16040911015) (lf 16040911015))) (node (node (lf 5838675991) (lf 3473751) (lf 1071978764487606284) (lf 5838675991)) (node (lf 106114751766673) (lf 900827139937992756) (lf 1062970466929311836) (lf 106114751766673)) (node (lf 5839151123) (lf 1116994972639232058) (lf 5839151123) (lf 5839151123)) (node (lf 958563) (lf 1112510065246175268) (lf 958563) (lf 958563))) (node (node (lf 52228882882575) (lf 107212585435160) (lf 1062934181703106586) (lf 52228882882575)) (node (lf 12953526453) (lf 963886877818667092) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 837768498280611892) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 120958292295750) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 3383707) (lf 7231916385199915925512) (lf 1335431)) (node (lf 10773348927599102173188) (lf 109961632899144) (lf 1071946878650286116) (lf 10773348927599102173188)) (node (lf 35738221944865) (lf 1144006673993547816) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101304993) (lf 74774776741896) (lf 15101304993) (lf 15101304993))) (node (node (lf 1171595) (lf 3424567) (lf 90165322481676) (lf 1171595)) (node (lf 6789194545579406164104) (lf 1134999474403246120) (lf 990895278289109052) (lf 6789194545579406164104)) (node (lf 647235) (lf 963857192145567774) (lf 647235) (lf 647235)) (node (lf 7449976939) (lf 806232303759261710) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214797321) (lf 3457381) (lf 8707601871202370748430) (lf 2214797321)) (node (lf 1466515) (lf 878307492936286266) (lf 1466515) (lf 1466515)) (node (lf 14832804051) (lf 1117009266290393172) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 2023504) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076303) (lf 107215269789760) (lf 738678308409212960) (lf 122606218076303)) (node (lf 1126004373065261234) (lf 1026938375871692886) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 1135017068803883080) (lf 1810525) (lf 1810525)) (node (lf 70926889558109) (lf 129750358917200) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 74775381196808) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 139648446849150) (lf 12617039932) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 1008911879311720512) (lf 106115557105825) (lf 106115557105825)) (node (lf 64328208785445) (lf 98415418146824) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7600842263877932630150) (lf 3522881) (lf 882802288551657484) (lf 7600842263877932630150)) (node (lf 61027123585039) (lf 125355869429860) (lf 990899678751719492) (lf 61027123585039)) (node (lf 1925315) (lf 95669055619118) (lf 1925315) (lf 1925315)) (node (lf 200119438647402) (lf 98416626106394) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 50031738740763) (lf 3211631) (lf 882783596988366862) (lf 50031738740763)) (node (lf 516147) (lf 954868683447631936) (lf 516147) (lf 516147)) (node (lf 14967038163) (lf 1144052854287220860) (lf 14967038163) (lf 14967038163)) (node (lf 7852564533) (lf 98418102419504) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089471455674392) (lf 136352529252472) (lf 882793493264105504) (lf 1297089471455674392)) (node (lf 106115557187741) (lf 1144037459983581280) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717709) (lf 9371846805035894243374) (lf 139103053717709) (lf 139103053717709)) (node (lf 139104127525053) (lf 720650709317550088) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 79187223900077411688054791) (lf 3473695) (lf 9529573388) (lf 79187223900077411688054791)) (node (lf 15503515811) (lf 963857191004717086) (lf 15972810822) (lf 15503515811)) (node (lf 11953868501719538221060) (lf 1144040758854008934) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547813) (lf 98417028366348) (lf 16443547813) (lf 16443547813))) (node (node (lf 679955) (lf 3260747) (lf 5369282572) (lf 679955)) (node (lf 35737416622121) (lf 900827139535339566) (lf 1071986461069115462) (lf 35737416622121)) (node (lf 7449862223) (lf 1035923582276649006) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 87968916832288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 121508719763613) (lf 3539321) (lf 1071934785230585870) (lf 121508719763613)) (node (lf 2023615) (lf 954873085252239432) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 1144008874627416104) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 107764152664132) (lf 974935) (lf 974935))) (node (node (lf 106113677893785) (lf 864774700667502616) (lf 999887086797176864) (lf 106113677893785)) (node (lf 139100905906333) (lf 1144050654123114616) (lf 139100905906333) (lf 139100905906333)) (node (lf 52232909938719) (lf 8265042170506912530496) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457101795695841518534718) (lf 8707502788712033533960) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155655) (lf 14167680482238421270592) (lf 8117306057544056471560) (lf 155655)) (node (lf 1017911383462019235) (lf 11544002699) (lf 8191237164420267802660) (lf 1017911383462019235)) (node (lf 17114341567) (lf 138548935262332) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 9150612004428334268512) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 110512261177481) (lf 3178801) (lf 10737680396) (lf 110512261177481)) (node (lf 11342766245) (lf 900827139132686376) (lf 8781532981377116962864) (lf 11342766245)) (node (lf 1646665) (lf 9150395792063801491480) (lf 1646665) (lf 1646665)) (node (lf 2040039) (lf 120952453488652) (lf 2040039) (lf 2040039))) (node (node (lf 10671562903) (lf 3490139) (lf 130850474541068) (lf 10671562903)) (node (lf 12953460905) (lf 963877534721294388) (lf 12953460905) (lf 12953460905)) (node (lf 14295916691) (lf 954868684588482624) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 98417297588260) (lf 1007667) (lf 1007667))) (node (node (lf 86441664369572064459407374) (lf 107212988088350) (lf 999883785980477466) (lf 86441664369572064459407374)) (node (lf 12953526441) (lf 1026937272601968724) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 864793394579767354) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 129754385449030) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 3211529) (lf 8191147077034557440008) (lf 1597579)) (node (lf 99517413531813) (lf 117658214293590) (lf 990882086565675044) (lf 99517413531813)) (node (lf 70922862534689) (lf 109962706681928) (lf 70922862534689) (lf 70922862534689)) (node (lf 7181492323) (lf 806232303356608520) (lf 7181492323) (lf 7181492323))) (node (node (lf 17985282058) (lf 3359035) (lf 1071946878649925644) (lf 17985282058)) (node (lf 1062952877965025444) (lf 95669055479854) (lf 990899676335620164) (lf 1062952877965025444)) (node (lf 876635) (lf 1116979579476443166) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 98415820718094) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330428900450345598984) (lf 3424615) (lf 9530032142) (lf 10330428900450345598984)) (node (lf 7852236853) (lf 1008908580441292858) (lf 7852236853) (lf 7852236853)) (node (lf 16443482325) (lf 1144031963566293078) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 14899634270) (lf 1859763) (lf 1859763))) (node (node (lf 7010483411371519295630) (lf 116557897359444) (lf 120957017227296) (lf 7010483411371519295630)) (node (lf 1548349) (lf 1135024763170685014) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1117010366875762774) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 8590590003) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 1071931485487497224) (lf 11074084997)) (node (lf 3154452519) (lf 94568604327966) (lf 12617515068) (lf 3154452519)) (node (lf 869299194305118368) (lf 1008916277358231624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 999897532694511624) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 97316511015049) (lf 3260741) (lf 1062946276330831884) (lf 97316511015049)) (node (lf 97318524477583) (lf 136352529481848) (lf 120952453726278) (lf 97318524477583)) (node (lf 8634058124478226382986) (lf 109962706780232) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906726061) (lf 738678307805233184) (lf 15906726061) (lf 15906726061))) (node (node (lf 10404369013426299748362) (lf 3359091) (lf 990869989521670158) (lf 10404369013426299748362)) (node (lf 319511) (lf 1008911878976176192) (lf 319511) (lf 319511)) (node (lf 14430150857) (lf 954857689606422558) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 96765613596720) (lf 16712114389) (lf 16712114389))) (node (node (lf 1297089473536073752) (lf 139651064135806) (lf 999887084515278880) (lf 1297089473536073752)) (node (lf 103916399599773) (lf 1117018061242564708) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265136760400524181660) (lf 7084387492795500675124) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1139548160517701820) (lf 846751500762972168) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3326241) (lf 78070694395916) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 1026927928028200990) (lf 15838576720) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 94568470216728) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 98417296834572) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 945853788618670227) (lf 3211601) (lf 130849266253836) (lf 945853788618670227)) (node (lf 167130062790696) (lf 1008913530592428078) (lf 1062970465587003472) (lf 167130062790696)) (node (lf 14966972559) (lf 837768497206870068) (lf 14966972559) (lf 14966972559)) (node (lf 16040943791) (lf 11006271524) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282853224602) (lf 3391869) (lf 8117306067439661121562) (lf 990895282853224602)) (node (lf 9076653869361316282518) (lf 1008916280780783688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 7379562412976084877352) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 999906881429028932) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454621) (lf 954846693215076376) (lf 11006509092) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 85772108693528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862871) (lf 9150593972437638709312) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 693629114103578632) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 96766150443016) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 95667981148206) (lf 90165322760228) (lf 55528894275619)) (node (lf 12819226783) (lf 810734804009386014) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 9372081019704308629600) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 999887084514967564) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 963877533915988008) (lf 1062946276331094064) (lf 97318121808009)) (node (lf 44535120437257) (lf 9371846792941266337816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876169) (lf 122052099334156) (lf 1876169) (lf 1876169))) (node (node (lf 14429642899) (lf 3293533) (lf 6051252710184853962766) (lf 14429642899)) (node (lf 1466419) (lf 1026927929504596020) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1116998271174115392) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 13154803780) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326811) (lf 11543904395) (lf 8191345245313766752282) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 1117009268907638868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 954868685662224448) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 130849870561350) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 882780298453483528) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 125354795688036) (lf 103365904662576) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 125355869470820) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8634112179769926238370) (lf 1112485874110955528) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105863866925062) (lf 3506491) (lf 13153894412) (lf 9961593105863866925062)) (node (lf 1062952877965025444) (lf 107214867365946) (lf 107760730030148) (lf 1062952877965025444)) (node (lf 1794253) (lf 783718704608559144) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1071955127135223822) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349897) (lf 3441003) (lf 130851414065166) (lf 101715631349897)) (node (lf 846777897163571364) (lf 1035930178205564986) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 1135030261869674592) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 1048627) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 123154967126112) (lf 7231916398394055458848) (lf 8191210140627843072142)) (node (lf 68723839311925) (lf 1026943869671735392) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567320846287716436) (lf 1144037462198173792) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658288700) (lf 999920075568562268) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3473689) (lf 990866693402886152) (lf 1105927)) (node (lf 3154436103) (lf 810734803673841694) (lf 122058944790596) (lf 3154436103)) (node (lf 1597507) (lf 1144024266179592264) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 1112519958971924488) (lf 15369789605) (lf 15369789605))) (node (node (lf 87970662170760) (lf 3211591) (lf 1062952873400696844) (lf 87970662170760)) (node (lf 131404458745999) (lf 139651064365182) (lf 8590590022) (lf 131404458745999)) (node (lf 1695823) (lf 138550009102460) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 846764694902824992) (lf 16980484269) (lf 16980484269))) (node (node (lf 6862900449933387776138) (lf 3539315) (lf 78073916080142) (lf 6862900449933387776138)) (node (lf 1515687) (lf 1035933476740448320) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 1116987276192055326) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 1112496872717058108) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954589) (lf 756688309610414104) (lf 990879885126402080) (lf 123705863954589)) (node (lf 106115557138589) (lf 1144039659006836836) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976408625308) (lf 9371846808334429126708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023825007) (lf 990866690986311688) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 22541666164743) (lf 3195173) (lf 1071934784021839884) (lf 22541666164743)) (node (lf 26940786663433) (lf 1144021518340046878) (lf 129757136912476) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 864776900563173400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365639) (lf 1466380) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5704687641) (lf 3342673) (lf 129749620490252) (lf 5704687641)) (node (lf 106114751783081) (lf 1035935128356700206) (lf 1071978764487606352) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 1035926880811532340) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114718383) (lf 882803944261713956) (lf 17114718383) (lf 17114718383))) (node (node (lf 18144022454287) (lf 3359103) (lf 10335813658) (lf 18144022454287)) (node (lf 3825639449) (lf 1035937878545055816) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 9371846801737359360040) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693419988264583224) (lf 107764153057348) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454609) (lf 1026904287253135384) (lf 11006902308) (lf 123708011454609)) (node (lf 4362592315) (lf 92369446895656) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579599) (lf 9372062987713613070400) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023841401) (lf 693629117995892744) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 120955406614536) (lf 1335429)) (node (lf 10773132748219717271556) (lf 102265051504698) (lf 90168543985700) (lf 10773132748219717271556)) (node (lf 35738356260913) (lf 1026907586123563038) (lf 35738356260913) (lf 35738356260913)) (node (lf 12987084341976450695200) (lf 9372081032898448162936) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1138699) (lf 3473717) (lf 792723697592205324) (lf 1138699)) (node (lf 11342749833) (lf 1026927928699289640) (lf 8781713125362212110384) (lf 11342749833)) (node (lf 1646789) (lf 783713207050420254) (lf 1646789) (lf 1646789)) (node (lf 2039977) (lf 129754385448972) (lf 2039977) (lf 2039977))) (node (node (lf 1253401) (lf 3440993) (lf 7231862345302922264590) (lf 1253401)) (node (lf 417811) (lf 1135014320561684532) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 1135017067730141256) (lf 6241820741) (lf 6241820741)) (node (lf 2007219) (lf 974918) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326799) (lf 107214464483380) (lf 738678304516898848) (lf 122606352326799)) (node (lf 11585104751532957909018) (lf 1144030866671910996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 1144019870012129344) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 122057803939920) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 990866690986786824) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 136349911965816) (lf 120958090969136) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 864786795630952494) (lf 106115691421873) (lf 106115691421873)) (node (lf 55531981545509) (lf 74771488727048) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 113810124972175) (lf 3309885) (lf 14898937868) (lf 113810124972175)) (node (lf 34637904994319) (lf 109964250415176) (lf 1071964470836330564) (lf 34637904994319)) (node (lf 1794255) (lf 1008898685977493544) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 12013748250) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278472) (lf 3260781) (lf 8117360104038119899150) (lf 828750302635278472)) (node (lf 1098981675319574692) (lf 1135014320964337722) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104422856248672326) (lf 1117019161895043174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566565) (lf 882803945067020336) (lf 8389566565) (lf 8389566565))) (node (node (lf 53328528793625) (lf 126453502009446) (lf 7231970441589584003104) (lf 53328528793625)) (node (lf 1423205656064114740) (lf 1117015862219309152) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 139103053766813) (lf 1144050656337707128) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 120958292590684) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2617368583) (lf 3277083) (lf 1062924287440945160) (lf 2617368583)) (node (lf 11745435815) (lf 878307491057238046) (lf 655430) (lf 11745435815)) (node (lf 1728707) (lf 1117015862554853472) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 135799215603724) (lf 16443613413) (lf 16443613413))) (node (node (lf 96767761850504) (lf 3457353) (lf 999906875724562444) (lf 96767761850504)) (node (lf 1071961176731410574) (lf 878304193596047406) (lf 120954869743686) (lf 1071961176731410574)) (node (lf 5436465167) (lf 954858788983832622) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 98417028677664) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539877081226) (lf 3424633) (lf 8191345238716696985614) (lf 8043618172539877081226)) (node (lf 1466535) (lf 1135012668542779456) (lf 1466535) (lf 1466535)) (node (lf 15101239497) (lf 9298275992726942973982) (lf 15101239497) (lf 15101239497)) (node (lf 9298276040562678857908) (lf 990895284127760444) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677910161) (lf 783709907374686232) (lf 87969520812064) (lf 106113677910161)) (node (lf 139101174472861) (lf 1135033563021803622) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701911) (lf 9298167921729048674362) (lf 69825498701911) (lf 69825498701911)) (node (lf 69827243663455) (lf 74775380721672) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9740205152082650513412) (lf 3408169) (lf 846761396367736844) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 878297596123529256) (lf 14899216478) (lf 31339370061833)) (node (lf 43435608825863) (lf 1035913686403563544) (lf 43435608825863) (lf 43435608825863)) (node (lf 13208400238163494748198) (lf 107756703342604) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1243039680132431876) (lf 3539285) (lf 1062970465587003404) (lf 1243039680132431876)) (node (lf 11879702673) (lf 1144021519413788718) (lf 130850474541136) (lf 11879702673)) (node (lf 1728595) (lf 963872585308356666) (lf 1728595) (lf 1728595)) (node (lf 16040960177) (lf 98417297195044) (lf 16040960177) (lf 16040960177))) (node (node (lf 17044242358287) (lf 3309953) (lf 8117450182627737239578) (lf 17044242358287)) (node (lf 8120705081) (lf 1135017070347386952) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 9298275998224501112872) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 12013142086) (lf 2056315) (lf 2056315))) (node (node (lf 8265006124671624773776) (lf 1134990678310223896) (lf 8707655926492527198244) (lf 8265006124671624773776)) (node (lf 4228341807) (lf 102265051545658) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 8412724213885960978504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808577) (lf 720650711867850760) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 6493992579054663139336) (lf 155653)) (node (lf 10699552943005363372067) (lf 107212988186654) (lf 882795691616272420) (lf 10699552943005363372067)) (node (lf 12953575611) (lf 123155772473440) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 9372081006510169096264) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3359023) (lf 1062934181702746124) (lf 92919001325701)) (node (lf 10920724719606218129416) (lf 864783496760524840) (lf 882802289357127728) (lf 10920724719606218129416)) (node (lf 98531217785703672605851654) (lf 900814493675225112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 12013142028) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2080563219) (lf 3490135) (lf 122054381387788) (lf 2080563219)) (node (lf 12953460909) (lf 954862086377865268) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 1135009371148746810) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 1112511164757819428) (lf 958547) (lf 958547))) (node (node (lf 86441664369572614550798358) (lf 10470162571) (lf 1071941381092065306) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 963886881576763476) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 864790096044884020) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 120954265763910) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1597575) (lf 3424519) (lf 792708305905909768) (lf 1597575)) (node (lf 95119098552483) (lf 109964250284104) (lf 90168544067620) (lf 95119098552483)) (node (lf 70922862567473) (lf 98967590404148) (lf 70922862567473) (lf 70922862567473)) (node (lf 123709958095008) (lf 135798812934152) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1269899) (lf 3473719) (lf 990882084149297164) (lf 1269899)) (node (lf 103915728511141) (lf 1135014319756378152) (lf 1062952873400778812) (lf 103915728511141)) (node (lf 745551) (lf 1008893188419354654) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 9529876494) (lf 7315742819) (lf 7315742819))) (node (node (lf 3825475609) (lf 3539301) (lf 738668412804562958) (lf 3825475609)) (node (lf 1482805) (lf 900827140340645946) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 1135023664799907924) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 14764703795) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592731) (lf 109960827043851) (lf 107762877497376) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 1035945571368353878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 1144024268058640456) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558077) (lf 135805524607056) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 303109) (lf 3326223) (lf 990866690986868744) (lf 303109)) (node (lf 8412526040113757855876) (lf 139651064234110) (lf 12617121852) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 1116998270368809024) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426180) (lf 74774777298952) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7600842271574581174410) (lf 3547567) (lf 96761721257996) (lf 7600842271574581174410)) (node (lf 11142328850567662002214) (lf 125357413204068) (lf 999906878006476868) (lf 11142328850567662002214)) (node (lf 1925339) (lf 98967590502452) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 135800021450778) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10404224882845061103626) (lf 3285391) (lf 8117450176030667472910) (lf 10404224882845061103626)) (node (lf 417831) (lf 954870336271843392) (lf 417831) (lf 417831)) (node (lf 14967038103) (lf 774711505487986718) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 96762392371248) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516225560) (lf 138548129915004) (lf 8117450185926272122912) (lf 10625756967207516225560)) (node (lf 139101174472891) (lf 1144037463741677664) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 9150593962542034059310) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703836) (lf 738665108095467528) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 792711602964119564) (lf 9597689991)) (node (lf 11745419399) (lf 963877533244899358) (lf 1048646) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 1144050654458658936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 87968916439052) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812127763) (lf 3293515) (lf 120952453644300) (lf 1812127763)) (node (lf 1369129474381430824) (lf 954870335063883822) (lf 129750962896966) (lf 1369129474381430824)) (node (lf 6375989263) (lf 1116988375569465390) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 135800424103968) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 103364831715482) (lf 3187075) (lf 87971265249306) (lf 103364831715482)) (node (lf 1368215) (lf 963880280748900424) (lf 1368215) (lf 1368215)) (node (lf 16711852185) (lf 7084360464600666636328) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 135802840023108) (lf 2040055) (lf 2040055))) (node (node (lf 123705863938201) (lf 878307490654584856) (lf 96768029491236) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 1144050657881211000) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364451359) (lf 9150485886046581620800) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 639585922467348488) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 286727) (lf 14167680482238152835136) (lf 8707601867903835865096) (lf 286727)) (node (lf 1351717) (lf 13087637660) (lf 8707745998485074772004) (lf 1351717)) (node (lf 12819325103) (lf 139648446890110) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 9371972933313251541088) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110512261243017) (lf 3211569) (lf 882793492458504204) (lf 110512261243017)) (node (lf 97318121824393) (lf 954855489308098600) (lf 96762392526896) (lf 97318121824393)) (node (lf 44535120453701) (lf 8265006119719660945432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892553) (lf 120958292295692) (lf 1892553) (lf 1892553))) (node (node (lf 10268893319) (lf 3178845) (lf 693632412638461966) (lf 10268893319)) (node (lf 11879653521) (lf 1008905281906409524) (lf 11879653521) (lf 11879653521)) (node (lf 14430134419) (lf 963875883843240000) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 11811577904) (lf 811091) (lf 811091))) (node (node (lf 88521357615255) (lf 92368640737291) (lf 1062934181703188506) (lf 88521357615255)) (node (lf 12953526425) (lf 1026937276360065108) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 900822191598796858) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 135805524607046) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3227913) (lf 8707655911099364409352) (lf 1335443)) (node (lf 95119098552453) (lf 117660831678550) (lf 8707863092075386617892) (lf 95119098552453)) (node (lf 70922862469153) (lf 116559776448596) (lf 70922862469153) (lf 70922862469153)) (node (lf 6913024035) (lf 806234502379896840) (lf 6913024035) (lf 6913024035))) (node (node (lf 147335430619140) (lf 3391803) (lf 90168543707148) (lf 147335430619140)) (node (lf 129754184655012) (lf 107214062059566) (lf 999906875724578884) (lf 129754184655012)) (node (lf 12175328519692063621130) (lf 1134993977985957918) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13355992209000642732130) (lf 98415820800014) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 88520954929289) (lf 3457383) (lf 9530114062) (lf 88520954929289)) (node (lf 93091568025198314593337380) (lf 1008913531397734458) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416773) (lf 1026943870812586080) (lf 16443416773) (lf 16443416773)) (node (lf 1728691) (lf 15839158380) (lf 1728691) (lf 1728691))) (node (node (lf 8191075032088930599054) (lf 116561319952468) (lf 122056528871456) (lf 8191075032088930599054)) (node (lf 35738222026805) (lf 1135024766928781398) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861204) (lf 1144031964640034902) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 12013535312) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 74775381278728) (lf 13221568645)) (node (lf 6912548903) (lf 107213927727134) (lf 13153910852) (lf 6912548903)) (node (lf 869299194305052832) (lf 1026930675867746376) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134604257418382180388) (lf 1062947927477813256) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 97317584773263) (lf 3293509) (lf 1071953475719790604) (lf 97317584773263)) (node (lf 105015240155279) (lf 138550008963196) (lf 122052099571782) (lf 105015240155279)) (node (lf 14832738501) (lf 116559776546900) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 10737836064) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102815008792731) (lf 3391859) (lf 999877188910628878) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1008913531800387648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 963864888861179934) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 882808885621522483) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357631641) (lf 85772108652568) (lf 1062937480237989920) (lf 88521357631641)) (node (lf 139100906021037) (lf 1117018065000661092) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 8264979113515059462196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9335178535360133824700) (lf 882780298318807048) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3359011) (lf 990869989521211404) (lf 11208351879)) (node (lf 1384489) (lf 1116999920575774750) (lf 15972810832) (lf 1384489)) (node (lf 125908377182341) (lf 783712107270357016) (lf 125908377182341) (lf 125908377182341)) (node (lf 134705543946405) (lf 90167939727372) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5704458259) (lf 3244369) (lf 8590508044) (lf 5704458259)) (node (lf 106114751783085) (lf 1026916381881040942) (lf 1071977664975962192) (lf 106114751783085)) (node (lf 16040714383) (lf 864790094971142196) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 12013830180) (lf 17114718439) (lf 17114718439))) (node (node (lf 120958896808090) (lf 3416479) (lf 8707601877799440515098) (lf 120958896808090)) (node (lf 1515577) (lf 1026930675532202056) (lf 1515577) (lf 1515577)) (node (lf 16711753881) (lf 8265006128515753967656) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 1112511166905303108) (lf 2039929) (lf 2039929))) (node (node (lf 106113677861009) (lf 954870333587488792) (lf 120957285662756) (lf 106113677861009)) (node (lf 9298010295745849426076) (lf 900803498022076440) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862815) (lf 9298167925027583557696) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443678910) (lf 693629114774667272) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 107761266884616) (lf 1106053)) (node (lf 55528894308389) (lf 107214061928494) (lf 990882084149575716) (lf 55528894308389)) (node (lf 17114325167) (lf 900806796556959774) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 9298276031209849946212) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 1062937480237678604) (lf 7379454317793297612932)) (node (lf 11879653541) (lf 1008898684836642856) (lf 1071953475720052784) (lf 11879653541)) (node (lf 1477224663142154308) (lf 9298167903037351002136) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1876137) (lf 122057803939852) (lf 1876137) (lf 1876137))) (node (node (lf 14429708439) (lf 3342685) (lf 8781370833098833657870) (lf 14429708439)) (node (lf 434227) (lf 1035935128759353396) (lf 434227) (lf 434227)) (node (lf 6241820755) (lf 1135012669683630144) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 16577495108) (lf 2056437) (lf 2056437))) (node (node (lf 88521357582479) (lf 13087637648) (lf 990876589007536154) (lf 88521357582479)) (node (lf 1531963) (lf 1135023663659057236) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 1008911881190768704) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 12013535302) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1089541) (lf 3244301) (lf 8117450172732132589576) (lf 1089541)) (node (lf 99517413499013) (lf 125357413072996) (lf 107763951239216) (lf 99517413499013)) (node (lf 96718788228421268288176160) (lf 136350985748600) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 882780298319126536) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598986) (lf 3522875) (lf 573452) (lf 9961593105864873598986)) (node (lf 1433647) (lf 105564660129856) (lf 990899676335702084) (lf 1433647)) (node (lf 1925325) (lf 810740302372831272) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 98415821193230) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805780617) (lf 3178861) (lf 9530507278) (lf 10805780617)) (node (lf 9002857885867424759972) (lf 1116994971498381370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 1144037461124431968) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131109) (lf 1466496) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140077751713934) (lf 123158389719136) (lf 792721500045443104) (lf 8191210140077751713934)) (node (lf 1423172670715281460) (lf 1026943873429831776) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1567320846489067604) (lf 1117018063457157220) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 114852565098911132447113276) (lf 1112511168515915868) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 8707863076682223829000) (lf 1006706695)) (node (lf 6912598055) (lf 878300893987373086) (lf 129755526299716) (lf 6912598055)) (node (lf 565315) (lf 1008923973939626070) (lf 565315) (lf 565315)) (node (lf 130307497681093) (lf 98415418540040) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96766755192968) (lf 3227975) (lf 107756837699596) (lf 96766755192968)) (node (lf 855780697969049742) (lf 810743599766863918) (lf 999920069864292422) (lf 855780697969049742)) (node (lf 5436465223) (lf 139649520730238) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 846775146974248992) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043492070650799079562) (lf 3252619) (lf 990869989521752078) (lf 8043492070650799079562)) (node (lf 1515671) (lf 1035935129564659776) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 1144008873956327454) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 103358791122995) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357598865) (lf 878294296514854936) (lf 999887084515360800) (lf 88521357598865)) (node (lf 139101174472885) (lf 1144039662764933220) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826911) (lf 9298167918430513791028) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 999873890375270408) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 78073915621388) (lf 40134926082057)) (node (lf 31339370061861) (lf 94569275416616) (lf 130856648556636) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 963856092365504536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 974860) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1243022086067339268) (lf 3375445) (lf 130849266335756) (lf 1243022086067339268)) (node (lf 11879702697) (lf 1116999921649516590) (lf 122054381387856) (lf 11879702697)) (node (lf 184723389923400) (lf 1116991674104348724) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773452463) (lf 1112496871106445348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52229017165851) (lf 3383707) (lf 7231916395095520575514) (lf 52229017165851)) (node (lf 8120639541) (lf 1117002668079775816) (lf 8120639541) (lf 8120639541)) (node (lf 1117010369560772760) (lf 9150593959243499175976) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756623416) (lf 107760730431556) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7084274890716363292816) (lf 1026927927625547800) (lf 7231916400593078714404) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 11544002704) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 9372081002112122585152) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841377) (lf 6051252706886319079432) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 122054918258696) (lf 1597573)) (node (lf 10773348927599102173218) (lf 107214867234874) (lf 990882084149657636) (lf 10773348927599102173218)) (node (lf 70922862583857) (lf 1144001176435408926) (lf 70922862583857) (lf 70922862583857)) (node (lf 15101321437) (lf 12013461516) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3522869) (lf 846766893925957644) (lf 106507)) (node (lf 101716705222793) (lf 1035920282600914984) (lf 882808885755805756) (lf 101716705222793)) (node (lf 13490495625) (lf 810734804814692382) (lf 13490495625) (lf 13490495625)) (node (lf 1646761) (lf 135805524606988) (lf 1646761) (lf 1646761))) (node (node (lf 2214797335) (lf 3514795) (lf 738668408912248846) (lf 2214797335)) (node (lf 1482931) (lf 1144013270727770164) (lf 1482931) (lf 1482931)) (node (lf 7852499029) (lf 1144024266984898632) (lf 7852499029) (lf 7852499029)) (node (lf 2056439) (lf 655411) (lf 2056439) (lf 2056439))) (node (node (lf 122608365609119) (lf 102264246198330) (lf 738678305187987488) (lf 122608365609119)) (node (lf 105016045559963) (lf 1008923973604081750) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 1008916279237279816) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607277) (lf 135804584968272) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 999873890375745544) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 136352529350776) (lf 129754184122416) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 900818891184865332) (lf 106115691421857) (lf 106115691421857)) (node (lf 64328745918533) (lf 98415418064904) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 113811198828687) (lf 3350935) (lf 15838576652) (lf 113811198828687)) (node (lf 61027123601455) (lf 116561320181844) (lf 107760730112068) (lf 61027123601455)) (node (lf 1925327) (lf 1116985077034582056) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 846761396367941658) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269787) (lf 3309933) (lf 8707655914397899292686) (lf 1269787)) (node (lf 516153) (lf 1144021520219095098) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 1135033560404557926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 882802291974373424) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293663) (lf 126456924602470) (lf 846764695573987360) (lf 53330676293663)) (node (lf 1423205656265465908) (lf 1117015865977405536) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 139103322218709) (lf 1144052855360962684) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 135804585246814) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 1071931486695702536) (lf 4764852231)) (node (lf 11342766215) (lf 900806796221415454) (lf 14764703814) (lf 11342766215)) (node (lf 1859779) (lf 1135030261064368224) (lf 1859779) (lf 1859779)) (node (lf 15906676933) (lf 98416625664012) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3490121) (lf 1062957271447273484) (lf 1204243)) (node (lf 8781505959783715618958) (lf 864786795295408174) (lf 1062971565098647622) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 963865988238589998) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 135800424022048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 103914654638235) (lf 3449251) (lf 8707854072781503954958) (lf 103914654638235)) (node (lf 1466519) (lf 1135014321366990912) (lf 1466519) (lf 1466519)) (node (lf 16711950549) (lf 900814494748966952) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 1112510066856788028) (lf 991351) (lf 991351))) (node (node (lf 123705863954577) (lf 878297595049787416) (lf 8191345248612301635616) (lf 123705863954577)) (node (lf 103915996946589) (lf 1144040758518464614) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690001951) (lf 9298185936127558189114) (lf 53332690001951) (lf 53332690001951)) (node (lf 69827243532351) (lf 6051171642093026263048) (lf 69827243532351) (lf 69827243532351)))) (node (node (node (lf 84122371432583) (lf 3424553) (lf 882790193923571724) (lf 84122371432583)) (node (lf 10920724719606218145828) (lf 810740301231980584) (lf 15838740588) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 1116978479696379928) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012120989734) (lf 107764152565772) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1243039680132481028) (lf 3359063) (lf 1071977664975962124) (lf 1243039680132481028)) (node (lf 106114751766697) (lf 837768496066019380) (lf 8707863122861712195676) (lf 106114751766697)) (node (lf 5839167571) (lf 1008908581582143546) (lf 5839167571) (lf 5839167571)) (node (lf 1958065) (lf 90167940087844) (lf 1958065) (lf 1958065))) (node (node (lf 52228882915351) (lf 107215269134347) (lf 882790197950447642) (lf 52228882915351)) (node (lf 3825541145) (lf 1144024264971190283) (lf 3825541145) (lf 3825541145)) (node (lf 6376104027) (lf 9372062974519473537064) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 7986610246) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624741008) (lf 1135014318682636312) (lf 8781442902787499622436) (lf 8265006124671624741008)) (node (lf 4228341791) (lf 105563586428992) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 9298167929425630068808) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 8117288043145546956808) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 286725) (lf 14167680482238421467232) (lf 738665110377365512) (lf 286725)) (node (lf 11208532131) (lf 92369446854696) (lf 882795692287361060) (lf 11208532131)) (node (lf 12953575599) (lf 125354795728996) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 9371954912317672259668) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 92919001391241) (lf 3440943) (lf 84670985486348) (lf 92919001391241)) (node (lf 97318121824421) (lf 878307491728326696) (lf 8117450194722365145136) (lf 97318121824421)) (node (lf 98531217821732469624815622) (lf 954857689203769368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 7986610188) (lf 1892581) (lf 1892581))) (node (node (lf 5838725143) (lf 3539287) (lf 1071986461069115404) (lf 5838725143)) (node (lf 11879686289) (lf 954870335466537012) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 1144016570403504186) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 1062947929356861476) (lf 958515) (lf 958515))) (node (node (lf 86441664369572614550798350) (lf 13087506576) (lf 84670985846810) (lf 86441664369572614550798350)) (node (lf 12416622745) (lf 1008922874092453972) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 900818893063913524) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 135804450734150) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1204363) (lf 3457287) (lf 792708306576998408) (lf 1204363)) (node (lf 99517145063587) (lf 116558702665812) (lf 8191345250811324891172) (lf 99517145063587)) (node (lf 70922862567457) (lf 102266125287482) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040483) (lf 806222407751811080) (lf 6913040483) (lf 6913040483))) (node (node (lf 147335430619140) (lf 3506487) (lf 999889283538255884) (lf 147335430619140)) (node (lf 130304812884133) (lf 1144006673658003496) (lf 1071960072789737532) (lf 130304812884133)) (node (lf 876623) (lf 1026907586928869406) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 12013649934) (lf 8255283307) (lf 8255283307))) (node (node (lf 3825410057) (lf 3359079) (lf 96766553096206) (lf 3825410057)) (node (lf 64325255864357) (lf 954870335869190202) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330785989) (lf 1008923974744932438) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 14765416540) (lf 2056371) (lf 2056371))) (node (node (lf 122606218043535) (lf 109960827592776) (lf 10737991712) (lf 122606218043535)) (node (lf 1126003273486450842) (lf 1117010364661170262) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057755) (lf 1117009267364134996) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492573) (lf 130853897093200) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 565253) (lf 3195157) (lf 999873890375827464) (lf 565253)) (node (lf 1368103) (lf 756691608145297438) (lf 122058407919676) (lf 1368103)) (node (lf 7121298999747529801888) (lf 1135012668878323776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134604257418382426148) (lf 135798813491208) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7600842271574514024582) (lf 3195205) (lf 96762392346636) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 126456924831846) (lf 1062957272789778500) (lf 91277957943850287122137102)) (node (lf 1794187) (lf 102266125385786) (lf 1794187) (lf 1794187)) (node (lf 200119438647396) (lf 990890334647713818) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 10404368998033136959498) (lf 3309935) (lf 8781532962685419290638) (lf 10404368998033136959498)) (node (lf 417815) (lf 963875882702389312) (lf 417815) (lf 417815)) (node (lf 1108007568553951382) (lf 810742501530304542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 96765009854512) (lf 16980582645) (lf 16980582645))) (node (node (lf 1297089473536073758) (lf 138551552508028) (lf 87966299504672) (lf 1297089473536073758)) (node (lf 103916399665325) (lf 1035953267949748324) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053652125) (lf 9298167915131978907694) (lf 139103053652125) (lf 139103053652125)) (node (lf 1139548161054703804) (lf 9126903816) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 882783596853706764) (lf 10134560903)) (node (lf 15503581351) (lf 1008913529518686238) (lf 14764703824) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 711654513232298008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134706081079493) (lf 135800423710732) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10403111059) (lf 3342667) (lf 122052099489804) (lf 10403111059)) (node (lf 167129056133160) (lf 963877534318641198) (lf 130850474541126) (lf 167129056133160)) (node (lf 7449731087) (lf 1135002774078980142) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 1062947929088426016) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 120957017759898) (lf 3219847) (lf 7231862351899992031258) (lf 120957017759898)) (node (lf 2023591) (lf 963880284506996808) (lf 2023591) (lf 2023591)) (node (lf 16711950537) (lf 9297969753449839362088) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 990899682174271556) (lf 2089207) (lf 2089207))) (node (node (lf 106113677893777) (lf 900803497686532120) (lf 107763145932836) (lf 106113677893777)) (node (lf 9298023808194401697964) (lf 1144052853146370172) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418591) (lf 9298059838636526469184) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824383) (lf 84671522357256) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 8781388844198808289288) (lf 548871)) (node (lf 29139809902627) (lf 95667980976139) (lf 8781532974780047196196) (lf 29139809902627)) (node (lf 12819325087) (lf 756691608480841758) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 9298276029010826690656) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6198790635083801870468) (lf 3244337) (lf 87966299193356) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 954870334661230632) (lf 990888681219342384) (lf 11342766217)) (node (lf 40136939708425) (lf 9298023787849274884120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892521) (lf 120954265763852) (lf 1892521) (lf 1892521))) (node (node (lf 14429659287) (lf 3195229) (lf 693632413309550606) (lf 14429659287)) (node (lf 12953460881) (lf 1008913530995081268) (lf 12953460881) (lf 12953460881)) (node (lf 8043744303020015894674) (lf 1008911880117026880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 12013928496) (lf 679987) (lf 679987))) (node (node (lf 88521357615247) (lf 92368641548328) (lf 1071941381092147226) (lf 88521357615247)) (node (lf 16711688377) (lf 1035944471856726100) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1135009372222488634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 130849266253875) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3326217) (lf 8781442887394336833544) (lf 1597587)) (node (lf 125905692598437) (lf 123155772432480) (lf 1062939680603734052) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 117659288076374) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15504023779) (lf 9127223304) (lf 15504023779) (lf 15504023779))) (node (node (lf 1171471) (lf 3440955) (lf 11811553292) (lf 1171471)) (node (lf 129754989985965) (lf 98967590363188) (lf 1062957271447289924) (lf 129754989985965)) (node (lf 1695949) (lf 1144001177240715294) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 990890333842407438) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805780631) (lf 3506535) (lf 120955809267726) (lf 10805780631)) (node (lf 103916265447589) (lf 1026922978950807610) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 1035951070067343456) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 15972810803) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104918) (lf 117657408987222) (lf 130852622024736) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 1144031962425442390) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567305453124927572) (lf 1117015864433901664) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 114852675792889672658419804) (lf 8590909520) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 8191345235418162102280) (lf 13221798021)) (node (lf 3154436131) (lf 783713205909569566) (lf 13153992772) (lf 3154436131)) (node (lf 869299194036617376) (lf 1117002668415320136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676963) (lf 1112518859460280328) (lf 15906676963) (lf 15906676963))) (node (node (lf 97317584773257) (lf 3342661) (lf 882808885621522444) (lf 97317584773257)) (node (lf 131403519221903) (lf 138551552737404) (lf 129749620490310) (lf 131403519221903)) (node (lf 15906480325) (lf 123156846313568) (lf 15906480325) (lf 15906480325)) (node (lf 16980484325) (lf 12013797408) (lf 16980484325) (lf 16980484325))) (node (node (lf 120407194837147) (lf 3473779) (lf 1062927584633339918) (lf 120407194837147)) (node (lf 1515699) (lf 1026926277485690944) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 1008900885134966814) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 882808893070671932) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631633) (lf 107212853936152) (lf 1071944679626948640) (lf 88521357631633)) (node (lf 139100906021021) (lf 1135032459752079460) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 8265006135112823734324) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139544861982818492) (lf 74771488407560) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 747680011046158471) (lf 3457315) (lf 999877188910170124) (lf 747680011046158471)) (node (lf 26940786663461) (lf 1134993976845107230) (lf 1048656) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 810733705034629144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 135800692178956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5704687635) (lf 3260753) (lf 120952453726220) (lf 5704687635)) (node (lf 97318524526737) (lf 1026927929101942830) (lf 120954869743696) (lf 97318524526737)) (node (lf 53331750412361) (lf 1008905283047260212) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 792723697793630244) (lf 16040911023) (lf 16040911023))) (node (node (lf 120958896832669) (lf 3441021) (lf 107762474844186) (lf 120958896832669)) (node (lf 4362543157) (lf 1026930679290298440) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227720) (lf 9298023796645367906344) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693423836756623476) (lf 1062957276212330564) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 123705863905425) (lf 963853892469833752) (lf 122056797306916) (lf 123705863905425)) (node (lf 9298023808193998979228) (lf 1134990678645768216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612375) (lf 9371954901322555981888) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443547838) (lf 8117261021547782684680) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 9127378952) (lf 1138821)) (node (lf 55528088969221) (lf 98966516621364) (lf 1062939679261245476) (lf 55528088969221)) (node (lf 17114325151) (lf 963857191340261406) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313249) (lf 9372063007504822370404) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 87969520418828) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 1008913530189774888) (lf 8707854091473201627184) (lf 101716168319113)) (node (lf 1477224663142154248) (lf 9371954879332323426328) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16711983273) (lf 122053777408012) (lf 16711983273) (lf 16711983273))) (node (node (lf 14429642887) (lf 3162463) (lf 90169483231246) (lf 14429642887)) (node (lf 483379) (lf 1116999922052169780) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 1144019868938387520) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 573491) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326807) (lf 95667176431662) (lf 90170691190816) (lf 122606352326807)) (node (lf 11585104751533025091634) (lf 1135023667417153620) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853147) (lf 1116998272247857216) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 16576938054) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3260685) (lf 882780302345797640) (lf 872488965)) (node (lf 125906229502117) (lf 126454307315814) (lf 11811733552) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 138550009004156) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930162520133) (lf 882803942382665736) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 87420906365063) (lf 3195197) (lf 655372) (lf 87420906365063)) (node (lf 26941189316623) (lf 107215270019136) (lf 999906875724660804) (lf 26941189316623)) (node (lf 1679499) (lf 837761900137103400) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 720660606197432346) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416458905) (lf 3195245) (lf 7231916388498450808846) (lf 12416458905)) (node (lf 1098981675520925874) (lf 1116999922454822970) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 47834326425623) (lf 1117018062383415396) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131093) (lf 1048695) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 125353990381668) (lf 792721500716531744) (lf 1318945)) (node (lf 11658900736126696767540) (lf 1035951068926492768) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053766869) (lf 1144040760733057126) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 1112518865097424988) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 999873892657643528) (lf 4764803079)) (node (lf 6912532487) (lf 837756401438113822) (lf 130855037943876) (lf 6912532487)) (node (lf 581699) (lf 1144031962760986710) (lf 581699) (lf 581699)) (node (lf 130307497681061) (lf 135798813884424) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 96767761850510) (lf 3293511) (lf 107757508788236) (lf 96767761850510)) (node (lf 1071961176731410598) (lf 878300895061114926) (lf 1062970465587003462) (lf 1071961176731410598)) (node (lf 6376005711) (lf 810743600907714606) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 882803943993278496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043618172539944263818) (lf 3375481) (lf 1062927584633421838) (lf 8043618172539944263818)) (node (lf 2023609) (lf 1116998270033264704) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 8265042151815214858270) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 103362079539260) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 94568201674776) (lf 1062937480238071840) (lf 106113677910169)) (node (lf 106115557073053) (lf 1117019160754192486) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701915) (lf 8265006138411358617658) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726655) (lf 1062924286097981448) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 738675003700232204) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 107213927809064) (lf 14764998748) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 1008892088639291416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 2023436) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1243039678253383684) (lf 3391829) (lf 8590589964) (lf 1243039678253383684)) (node (lf 106114751783057) (lf 1135002772938129454) (lf 1071986461069115472) (lf 106114751783057)) (node (lf 184724396580942) (lf 864793393506025530) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 98417297113124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18144022421519) (lf 3441023) (lf 7231970438291049119770) (lf 18144022421519)) (node (lf 4362543145) (lf 1117002671837872200) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253129368) (lf 9298167911833444024360) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2040053) (lf 135802840416324) (lf 2040053) (lf 2040053))) (node (node (lf 8264866511433774596240) (lf 1035911486507892760) (lf 792723699739787300) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 95667981778990) (lf 4362592287) (lf 4362592287)) (node (lf 140202699514015) (lf 8412670170690432434248) (lf 140202699514015) (lf 140202699514015)) (node (lf 70927023841345) (lf 87970057289736) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 129751499767816) (lf 1138823)) (node (lf 10773348921001831055364) (lf 105563586388032) (lf 999889283538616356) (lf 10773348921001831055364)) (node (lf 70922862583841) (lf 94569275457576) (lf 70922862583841) (lf 70922862583841)) (node (lf 123710025212065) (lf 74770213339144) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 122891) (lf 3359031) (lf 882795691481792524) (lf 122891)) (node (lf 11879653513) (lf 1035935127954047016) (lf 8117450201319434911804) (lf 11879653513)) (node (lf 13490495625) (lf 837756402578964510) (lf 13490495625) (lf 13490495625)) (node (lf 1117019166727536808) (lf 8590352396) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1677910025) (lf 3375461) (lf 738668409583337486) (lf 1677910025)) (node (lf 1532083) (lf 1144021519816441908) (lf 1532083) (lf 1532083)) (node (lf 7852433477) (lf 1008922875233304660) (lf 7852433477) (lf 7852433477)) (node (lf 2023651) (lf 1466448) (lf 2023651) (lf 2023651))) (node (node (lf 87421577519247) (lf 107214867136570) (lf 8117306070738196004896) (lf 87421577519247)) (node (lf 138001394393243) (lf 1008923977362178134) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 1026930677746794568) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019293) (lf 129749620490291) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 106501) (lf 3211535) (lf 1062924286098456584) (lf 106501)) (node (lf 8412490009117514285188) (lf 138548935221372) (lf 11812208688) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 1135006071808557108) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745918501) (lf 135798813409288) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 6420178585566483398790) (lf 3408193) (lf 15972810764) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 123156846174304) (lf 8191345268403510935620) (lf 61026184060943)) (node (lf 1695883) (lf 1134999475544096808) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517284) (lf 882803943590625306) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 32437673615379) (lf 3342701) (lf 7231970431693979353102) (lf 32437673615379)) (node (lf 466983) (lf 900825487919087680) (lf 466983) (lf 466983)) (node (lf 12618104419007622332438) (lf 1135043456009207928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 1112496871911751728) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293657) (lf 136349106503691) (lf 8191201133424225517600) (lf 53330676293657)) (node (lf 106115557187765) (lf 1135030260728823904) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890928797) (lf 9297969756748374245422) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 639585914816921608) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 693632409685573644) (lf 4764917767)) (node (lf 15503532199) (lf 954849991749959710) (lf 14898937926) (lf 15503532199)) (node (lf 1613893) (lf 1144037460319125600) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 135800021008396) (lf 15906676901) (lf 15906676901))) (node (node (lf 188435) (lf 3162443) (lf 1071964470836232204) (lf 188435)) (node (lf 1071961176664227982) (lf 878307492130979886) (lf 1071978764487606342) (lf 1071961176664227982)) (node (lf 7449731143) (lf 1008901984512376878) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 87966299349024) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506840682651) (lf 3473785) (lf 990869991937769486) (lf 121506840682651)) (node (lf 1564839) (lf 1144019867797536832) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 954857690277511208) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 107764152582212) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 837753102903230488) (lf 990879887542419488) (lf 123708011454623)) (node (lf 139100905971885) (lf 1144040762276560998) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701855) (lf 9298276008120105762874) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 78074452492296) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 84667093172236) (lf 92919001325703)) (node (lf 10920688686960707141640) (lf 878300894658461736) (lf 15972958318) (lf 10920688686960707141640)) (node (lf 56629748359175) (lf 1134992878205894680) (lf 56629748359175) (lf 56629748359175)) (node (lf 16040911075) (lf 135802839924748) (lf 16040911075) (lf 16040911075))) (node (node (lf 1677910035) (lf 3408215) (lf 120954869743628) (lf 1677910035)) (node (lf 97318390276241) (lf 864790093830291508) (lf 8781650099156684619868) (lf 97318390276241)) (node (lf 6107603027) (lf 1026922980091658298) (lf 6107603027) (lf 6107603027)) (node (lf 1941681) (lf 135800692539428) (lf 1941681) (lf 1941681))) (node (node (lf 34636696870927) (lf 125353654517827) (lf 84667764621338) (lf 34636696870927)) (node (lf 8120639529) (lf 1144024265844047944) (lf 8120639529) (lf 8120639529)) (node (lf 6241869907) (lf 9372080988917983051816) (lf 6241869907) (lf 6241869907)) (node (lf 8389615723) (lf 16576544838) (lf 8389615723) (lf 8389615723))) (node (node (lf 8265006124671490523280) (lf 1143997877564981272) (lf 7231970443788607258660) (lf 8265006124671490523280)) (node (lf 8523341883) (lf 109961632940104) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 9371954905720602493000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590881) (lf 8707583853505326350344) (lf 70926889590881) (lf 70926889590881)))))))
set_option maxRecDepth 524288 in
private def p39174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20844615397861e035a9cac40b089d21464ae885095730294051811515714e4e1c18759063a0f5419b5391920624b64a4892c9297208c4a58710a71f25b444b41b586aa0d4405280a3035618840da538d8f2e1fba9c5c823113e0d329c4c975124d21f6014801f0fda1fbc37986ed0a8a21f29c0c34d265a213a9bdd33126314d56205878b26aa1fba9bac3db02d54dce393836a90a70df4141812b10fe25244294b9d803e005c9c04b69973a2edc23e8b68a6ab131c25f80a5014600ac014801f002e17ec9aa81d703554dc63ab8338a6d702940b35313803e005c5d2c4a1171f04d404a4b83891a38f25bcc11906d521f6135836a85b74dd49b5887d0dfa0b6a5b2c31d066d2aae40f885490fb265c1838aaa85b74dd416d887c957317d40da4aaf863e4c4a548c49311b92a2618f87670f2e1cba43ec9c1060e2b2216dc4b70056005c348868b0d3211cc16d8a9d15322a2443e85590aca2a449b88a8c90fb2a2400f8017012a21f4440c881249e2376247925a9103124c248924c90fb406480a8499891a405a16dc01f26ea1a6425b801700561a4423982e104960b6c24c80952032405480b848d13ce0df4141887f103a214c4408b6910fa18642a6812b02062d92440c0a30aa62d94081812b036e034c4d3487d85b6005c00f86990932025480c84b700561a442399015202e12343bb857116d22abc30685432039126616d824b0d321a2c25b801700561a4423986ff0eee0b8426380270ab215942b5850f155e2ae45bc8377050621e443d887d1102208c40c881b103e23f449388f71182237424c8b83178e2e2c5d08bb30ec213f423e860d0a752e0e5c18b8f174a2edc3a0846109fa184c2904b8387ea1d8431393050cf61b7c23e8b9d175e200c30c8bab085e1e2c1d587c696f32d4c5a78b4726e22d0a55cc01f096e005c0158473061e024c9bd4aaf80561324014868b0d2218cc34c8765155d0b6e34c868b0056132401486910c6612dc00b84730dfe1ddc3bc8765098e009c55c8b830ab215942b5850f05b62abe5b48aaf167e0c3c9b94aaf90061ff45bc8b7f0f161fb44d5c3590e5d0b6e03882db135e26ac4dd9371136d0b6e17084c7096e028c0148017060e0c3c069823f036e07842e58339155e0b6c1b8837715fd0b6e12582db04f92abe5618215155d0b6e43c887d1046206c49388c127122d4c5a78b470ec2189c16d538987ea10bc1d587cf159a200c55f4b8393ce2e0c18389d6957301d44d3830715710cd618e8334a70f4ba424992be86730c7419c53858052005c120823f07be0aba5c1c0751301126624b8499170611f45e38461171d2e0e5d0846117054e0e3c18397862e0e5a989c79726254dfe15683d104814dd6051801f002e4dd4346868b138203549bc8094a6fb12840495375a6fe028c00f801726fa4e0c25b802b003e005c04789c113761a4434c8473136e269c80b847d135e15349ba89aaa6fb12dc015801f002e4de44e086910d3215642b2847326f94dfe25b80a30056005c03880d51382263c348868b0d3211cc4db89bb134e01d44c085590aca26bc4d5937188fa1184926536b81464dc436d936b0df21bbc379937f00e203544c793851382260434c8075134d4e16051807101aa26ec4e484c7097e12dc0158017270a270434885590aca15ac23985f9134e26dc4d789ab1366176c23e846125594e16051807101aa1a644e0537fa6fe4e149bc89c0a70b028c00f801713824e0e06a9381894202529bfc0a3003e005c348869926fe025406a898f136e26ec3b080a301aa09349828927104621e49c0837d13014e0605180d5050208341568992a6ff007c25b8017005611cc2ac856526f24df604989a726f726dc4dd89af1356118423e9032a6f3028c06a813501ad4dde493897510f14dd62309014a6e71a644d3537181464dac16c536f92ea23f29b6c78b0fd94dae17d82f113254da67e88fcd091a3f3a16dc47d0cf50b6616c835f05b54d9e9b180f6a6cb081c13553639196212e4a2884aa6c3165c0aa4333863a0cca3e7c7cf0e2a1f2a9afc31f0f220e9a6b2c37b06ea35923e6c31f074111463a887cc889b11441a8844ca64f12b4056932711bd4d7620587ee927324e4464c95511914d6e1af84488a831d8c2a05359910e4d5e4ae88a297772f8c5dd87fd16ad22264a4888882230c8c0889314a6ab042c08485fb098e00ca9a9c0a301854d46020934f81524d36173934b9066259c4464815815220d440a88c908c94d262d89347906e4d164a28910a6871154320804908c921de48c8876a6830afc99c533f8b3a132a10fc041043e02a604e80a8a67b012413b848f2677015c03d5339813e02ca99bc29f01254cd61c6844ea66714f4998c71111fe4cbe4b6894c91a32594468532d92ea227a995c29301254ca609181c2a64f2594418532580ba02ca991c29b01254c8620b878b262d4c7e418931d92ca20f2096c12d06d54c6e4b2885690eb21644b3883e869324f448c8838843f087c41a895510e90d061a0834908654c6627e853ca62f1d9c2f687eea62b1da412f836aa62710441d4531188221e5c1d2530f89da031a986c3f7037a10da37ac7670dea4c2e1338684821f151c0878578a613189c3234e098ec21d8c7044dc187e60fd46e0530786de0eb421853058c4e19e23b7c75d0edd322e1b783791915) (ReplayFast.packedGroup 6 0x1c1439a853f169e11f49f3489f83721b5c16d889f014a059c50f87cb814a059c3e5489f8b82287c3e5c7fb148506e636b82db03722ce2217ca1f07c22bfa0dcc78b0ece06e40db86230c424d743f787eb07e2104420b84150db61bb49f0842f27be1f2c3a98a5f01e6294a217c75d13a6278c4ed89eb13ee0dfc12582e30e6e1dcc4ab895b1046206c49388c1260a10bc4f983ab0d9e1f3a3e5c62327c204049ef875314fa00a43a980170e9e0904398838115aa227c3e5899703d20f8c4c9499783ea0f944c7c3070559227e18a8731014a1efc0b6889e83731e2c0dc87310e6a1cdc39c898f0f921f143678b1107c228ca4c7c5c10b7a289a0dcd3bb0f161d9c0dc861d0b821fbc1f88411082a281c4e68a031436040418b889f86fe1d74508824b278506e64c793bb0f161d9c3ae8a6307e2104420a8a4f0fd617542f5899713a62a145408a79148e0e04551831703724ea442e889f03120d3416091ae932f1e2c3b38a63149e1fac2f5841508220fc44c793bb0eba0dfc4ef877312ae208c44f899713a2276c4f7824b020e0d324cbc78b0ece1fac2f593bb1546265a527c7e90c49265e1bf841507e24eec3ae80a30ee6255c4b08823103e227c42a834d04962b7452781b9025601c4069899693bf0c5c59089df14ae06e47664a63931e4eec3c587670eba4f6c3f687ef0db61bb437985d50bd64c4c1c08aa3153a298c18a831715aa2c8456c8a570ea60b8c0dc87c50df63b4254ec0a501462a145408a79148e2a7418b83f3037209541a6889f1046213c095807101a62bc60b38984931f4eec3c587670eba028c205935d27964f6c3f685d50c3a17ac36d86ed26260e0455193eb15e22a0453c8a9d062e0fec12a834d1146206c44382c505c2035c4c74af18ece4d742f593cb08164f6c2ea87ed0dda4c4c55183810db6298c189831516f20e0c56a4a638eba298c5788b3304960fec9e14a638eba09343b989571046227c47e8927069a19e4386853d16520ff45314ad58eba2b5457e824b07f60c5c9e153ed92ea255a9f5c7310e6a1ce43e487c507aa1b3c58853138eba274c4e889db13be27bc1bf824b07f60c5c083834d113e229c411881f12ae24143b987050a792ce659c931297871d745e1531385b64c4c56653e98dda105416f53e78d0e2d4a9e4c37f0eba4f22989c2db262627164e2880113414f964a4887ea7c7028c17893cca627028c18380d726260352566cab510022b3259cc6d701462ce44c981f3272d4eee05280a30bda06b25bcc767004e007c3f687ef10fa4eec2f68b78a7b702949e8c31f0f2e0ea259ccb3907ae4f444e653d983e626029e8cb390dae0b6c1e883d70782102c9e58305140e2eac22781b5142e0e043ae83150e72284450d8a0304960fec08093c3869a227c9d4c8231787255c3b94bab83e6261259cc40b14de0e0c18284489547040c0808a6294df0c1453782ae94eb1ce43b94a6f8052005c18286d104820aa236bc2db0052005c36b8a6f157e29d455193a308160c1459c82af05521124368838304812ce69d183d7145d2a8e55f8a750f161b4c3e593b5145d29d65df8bc316724f3a537c6d705b61ffc3fc93d914ea29bc9c293d115a20f649e14a75954629d459cc3d915ef1b4c3e74a6fa7b2102c16d87ff0dae1d74052837f27b62b344fd830527962bdc1258a6f17564ea49f1884f1046227c1a683fb16720c7c1e083a0a7c7029409581b702ce28fa9d4c0a506260c5418b93a916720f441d04bab814601c406a89c494df040c0808bab157229ba9f0c75127bf1be43e253dba7b2102c3b3878b0fda1b5c16d93db27bb1be43e753dba76a4eca9ecc2db100a1fe436b93a3156a2d7c369878b0f960f8c50f53d796be20145e153d592ba256a9e9c4170a8617ea5dfd3d117861fcc5df53d18ffe1fe45f353cb81460be49e653bb8052007c37686f304d54e8651787f914854e163fc830515a11b5e16d876d270a15cc25b84c70b92172c05293b502ca4e840f38993060a0abc3de93b90dad4e869e793a1157e2f0c55c93cb03f94e860148017100a4e8455a87530e9e1ef412082b0a76b0f6c1f193ae951b04ac555896086770c7419d4a7d94fa03cc546538585b614ac9da93bb02c64eac3e193b303f207fc9c293cf8ff21fec5a5538585b61db49e78abf270a2f0a9e7c2db0eda201455a8b5f270b0c1c55c82ad270a1a4c2bb53cd8de60b629e0c78b0f8d4eee9dd8abf27824e8c2e281ff27970c1c9e253c18052005c9dc93c1060626ca9e4c2830ee64f1e43f894912bd4eee3ff93a127724eea36bc029002e0aa436b8240a7874f1456853bba7764f0a9dcc31d07060cda9d0d3b927414f0e9e185c514164f1636982aea78700a400b8acd27830aa415786d104814eee9df85c5060a2b329dac4c7096e02949da81650b9e4eec9dc844d277f0c1450553bd860a275a9ddc0a502ca28ba9dcc7f9100a2d7c55a878b0da61f1a9dbc6cf0f8d4ed69d585c5145e201450f93b387b2282a9d8c3d507be4ebe55a8805157d4eb65178805143d4eae26384b70b9e4e8c0d8c3d703614ea658687ff16314e9e3b9832d274b4e3c4ac53a3a7422efc4008b4aa7431ffc4028b5a83632afc3ff8acc835b06b41b081b0a6ab1d9c9aa539f838620cc4b38866a73b1c8c3e24ab9882e2ae29cdc7530f914e660f489c09187)) (q (ReplayFast.packedGroup 6 0x1cba36bc7090a7918be204844e85b7096c16a41b982d61a6c16d869d132e1d442bc81b907b20f6c36b830b0722102c22781ed132506e64cb875102d61a6c34e857903721bf49bc8a52837305ac34d89970ea218bc389875305b61f043988715014a1fb40dc816714ad06e6317869d0ade2ae42bc83ab03720c340fd93b5138106e631789fb082221f418b835f07220a8c531820d147606e44d5c75d06ea4e9a4cbc02b099200a40b586950d1e18cc34d899706ae0e2c1c2862f14ea26aa4cbc16b0d3a1a6c4cb83630ece1dac31785770616113c0f689c4932f05ac34d82db132e18bc1ed86d6938b27144e04997940e00ac264802902d61a5434786330d3a1a6c16d84c7096e007c00b878b13561bf437c8a750f8a0f641ed840b0486172c2278523036e1cbc1ad82a300e204d404881db140628ec4e6875d070204040958855103e25844cb49ab8f161fb44ed89aa94eb028c0b5878b0056132401486950d1e18cc34e869b05b61bf437c87c514ea17142918a8907ca0ab414d80d514a529d626384b70af2172c9bc83e3136626844028ac8940f00ac264802902d61a5434786330d360b6c26384b7063a0f541f0862f0f161cbc4ed86f90f8a148c2e549db8f16131c25f895b27a61fb216fc4150de6096c16f42db82d60b6c18e838513b521f659a8b21100a2caa16dc16b0d3605ac43e889705b60c049d78ac8903b1d3c9db42db82d60b6c43e8897140e00a400b881d06be4f141a882a30d2a090a503ca0714ad207643e878b0ece0b6c26384b70fda20742e593dc94af28bc50f88051475207643e816b112e0b6c5038a57103a298e0f08a5294af028c0688a53938226cc40289a0940f02940b289fb826a15e42b9808b157207f244bc38b08160c2c224487d85b605ac317830b089a1b5c0f1881d8d3a15e236bd3a1147518be5038bba85b7029416d85c502d90b6e16d816b0d3628ea16dc2db0f164e8216dc751275a1f1c9d0816b07161d9c20587ed0df611220dccb0d100a2bfa0b5c2db13f618bc40281b902d6287c0528164866f0e1c19b416b82d60b6c36b81b90c5e2014542881d27622bfa40ec3ab06fe1d7418a87390ee62ad44ac86d31032225c196820d055a0c1c4d041b985b618bc4fd816b0dae06e443e87f9103a0f645684a478eba1cdc98c877314374fb447e487d871a102c43e83db089521f61c684c7096e1d9c9aa840b0f16153c55c87ed089e21f42e5887f8df61f1240ec38d089a112c20593848c5f05ac36b862f103a05ac4ef862e903b20745378abe903b0f6455f462f85b61b5c54a837f02d606e43ae8a0716961d9c3c58a1b14a618bc3b9895f103a21fc13e820d157e1b4c1568307136518be1bf875d0e061cc439a87370e722ecc5c38b0d0d9e153c2b1831d070e291c3e2820d0a4609f439788790c5e208c5db8b69124e19ea4fdc6d7037227ec52b4a5f84fa0d34996887894af26cc0f08a2e94a70b8c57493e3157d291e3a983389437028c123824d04962edc9f48ae893f70b6c40289fb037226840f08a1e94230d349ab8860940f4f3c9eb49fb8372078c0f68984938b26cc3fc89c882d71b5c16d816b036328bc3ff8a3e82d7271416d86d7274606e405281e3036205aa43ec767098e12fc38a871b0fde21f42fd49c585b61b5c9d18bbf081606e41c684c7096e173c0f193ab08951b5e0dc82db014a15a436b81e502ce17044fd80a301a602940b289c507ae264a4fdc01f002e024c9bc830f060e2b3244ec41127b52086410889c93df11f429f495b8ece1e2c3f548f797321fec5a1489f92da23da36bca07037215542b4855f05b61d741bf86d7144e288c51587370ee6255c41188fd113e07bc4c2489f89fa1d7444f847d146e1da44ad8a03020e4c642ea85e714861e2c37687ea92b7029405181ad021617b40d58a4308121fec50f489f814a028c29f853b020e17540d68a028daf06e416d86d703e207bc4e246d7947e20043f98a43143e0e3420593bf089d06e616d86d70372227c4ad89fb0ff61fcc5ad8a3f014a07ac0b389ef0b7e2c640798b9493f7256c1c0875d014a2a9c5f388010e662d7c4fd855b0a922dfc5d7807502061dcc4b0881f10aa04ac0db8a430b7e059a4fdcb9901e62c7452189ef814a07ac1e9816492b727ec3f989fe913f1b5c44f895b13af4f644f783d913ad27be9de844c92b71b5c44f89d317561b5c44f89d312b601c405180d31309274e2e081eb13a5256e44f89df0dae227c16d838112b628444f781b9143606d420493b30895286e26384bf142e03cc51385bd0a92180c3124a11836e07ac0ef812b0202280a4adc2db07021d7442a881f12c2256c4e8c7370ee5256e44f86d712b6274451389ef8b82274a4efc31d07aa0e0c4edc753066d27464ad82db113e1b5c2de89d113a702949ba49d1a726215440f896107021d744cbca75142d256e36b889f03720b6c42a881f12c2213c41188fd07021d744ad877303be1d7438287310e72265c58283d52771265e2a493931546294c58485e70a79256e5cc899727261ce458e489f83721b5c16d889f12b61fec4e849978eba265a4e8c9c903d2290a4adc6d7113e188c0db82db13c62a144ad8b43014a10bc0b68a1e932f215440f89610ee510be079842e92b70e043ae855b0a922cfc5a38075020604ac42788551046207c47e89610ee6) (q (ReplayFast.packedGroup 6 0x43b42ff85fb14b21fa42a292a9152a0054011805300ca01b4821836b006e04dc22081f902ba029c8c38839106220cc41a80e1123225944b3895513ee24f4407882b109218d4361801300f616ac108826d01f6486c551c32504812a5625b84af0de6031a540ca851456135426b84ef09b2129c30284b3096e12bc54092af255a4ac49598619238243540cd85ff0bf61fa42a28a950182031c06680c9056a4a0c8198037015220e448c893d11221b0c40182e8952b3d7c7b080150046014c032806d20660dac09b8a952506033422281fc952b00dc0548839106624644b3893d10561b0c360807b0f5218d41368277253a2a549024a9d806e01ea54ac32f04812a1626a84db2286454c266861322952a0626684d524b9284650380e10e09216e4a2885a820b05240a581051422062253ec04d012929e616a86f694eb08341564819926a24f44b2891910ae20e440c4a63948602a252ec2a5062129663d68a578d860d240554a538d86244e4f98912949f0c8c190803294870d243614a3b8266024251bc11b037e025413682ea9457134426784d52556135430992b2943f24644484a17833617ea27dc04309f5281e04e803f014d280e0ca819906d527fe126930493f7185427c49f7807e02b41a486c093e7246449e4601809e11d22fec601097617f24f7c4bd098a17ea4f5c6f10dd2132a4f3c76708224e323f7c7670fdd278e1e689d78f221f1a4e9c04d093a11d219bc31d066d0e8618f83a093a315740fc483d907a259441449cd8c3e173a4e4c68304d5239e47384ac93831f2c47549bb815213cc4d7c83b117a23ca4d3c6230b9d0e8620783a093430e3c2058448933b02a441a807b130b255441641b1836228ea4c0c0a3036e035a4b9d3ed12e5249e4b3893691fb1a6c2bb48f78aaa180a463c40b071e113a1ccc317073122ae05280a306aa0d440d5489992ea25ca43fc5890302051a42ac361089d208e0f5844c903f079c226481b885e02a240cc0a7000a051a3e5c967118d1dd629484708e0b051c98d883089f7029c231842f907622f446742df92ea22ac1cb42db92ea22aa0dcc75d0ee906b60b580a303721a6c0d682db036e188427d8705061a07bc06a807101162dd42178b3f13ce1a543ae87fb06f604045b68b7f02560b7c4ad86ed109e2b8436d8b711046095449393048e0b06b44d3869d02d519de20982d489f707cc34e89a685b7028c0b581b5037213ec16d453b820e291a27dc61d014a2bc2217cb3f16ea29743fd932116fd0b6e0dc86250b82028c16d816a835b06e40b580a3035a188c2e082db930a06d618680d6835b05ac34d81b9035a06d49b58a3a836b4e6451d41ad82d606e40d6838106f60dd40da82db13a60c2c22683d5142d06d60da82db93c614ec4d041b583e2275a0d6c1b5037219dc0d689d313be285c0798a26835b06e40d6876b014a0b6c0b38a1f0f961e2c2f587ef149e256a16dc677036a05ac16d8b430e6e1d7434a8b4f08c21dcc4ac881912421a3c5a986270c8a1aec21787ce85b706e431081ad036a05ac3fd870511ee13ec4ac88191242206c16d869517a50b6e39b869b099212fc05184610d1e2f7431386450d7627ec38082db0ded206e3fd83610ed6151c38c87250f8a1b4c56847058c421dac3c587ef12b60d842a3871927bd19de0dc81ad0aaa1dac0da816b13d61cdc4eb89e30ff627fc3c585eb0fde256c1b086ed13ee151c33b871912b21f1434a88190d7627cc49084610c4e19120d6c48b036a05ac34d85750a7626140d681b726d51b5e44c8397103622ba29dc30d26f106b624581b502d61a6c2ba81b9014a06b40f28166835b05ac0da869b091615d41c881b9098e12fc0d6830b03e2113c20584090c0628ac5218a030bce46b20d6c48b036a05ac34d85750eba06e436b8b4716861cdc3478b530ee611f44b0881f120a13f405280a313b614ec52c85d503b206b236bc1b502d606e43fd867712ae208c36b8a432642280a36bc8fd0eba289c51589db0d1e11f451b46778eba13ec3c587730e621cd439b87c50d9e2e2a27dc75d13a22e620dac16b0d3606e43a8855f0b7a156c2a481b50d2a13ec0f489cd037206d40b5869b0ea2157c2de855b0a921a5427d81e9144606d40dc816b0d361d442af85bd0ab615240db86950dae13ec0ee8aa30146035403881f30c421c145d38b5717961d8c1bc812b109e208c47e89270d1e2f5c23e86270cee150436d87d512b62f8a382c1b7070204ac42788551046207c47e89610eba1a3c3b987050e6a2f1c4f78ba089f712dc00b802b08e627044d389af130226dc3ae838102061cd43b98957104623f429884fb0a7e11f434789ba8daf06e40b587510b7a06d4310869b06160c344e4878b10fe256a0dac1b90b7a18940dc85490b7a157c3a8816b0d36028c2ea8695140e06d43c5889d26421f241d586ff01ae27044db89af131226044ce875d0e6a040c1fe83810ee6255c41188ab11fa1b5c1cb41b582d606e42a484bf0d36131c30181b513f6294a4e4c9a113821fec4e44a538146035c4e089c90ff618bc4d04a07897e132434d84c701461f143c586030d1e27ec38086f708260b6a4fdc30b06022b4455a87fb1591193e327872e93b7041c27e853e938b1d9c2f587ef06c2151a00fc01f002e26ae09a8090932f0c5439c89aa932704d40fc487d8a46) (ReplayFast.packedGroup 6 0x2b267ad8f5d06d52ae622d84ca94af14442bc4a4388b2013c239494da53e1e9c9504945863e4c4249ecb4d16c21fe45ac49119222251446549378f2a1fba495c7ad0d85233e9a582ea917335ec6bb87f91afd224e9a582e8874b0c7c20783a4912329dc55b82e31559219e6248c430ff2311242bc6170b61212618f83a490770d4c16b481988460ba2055c81909aa02ac92244a98cca0902055c8190156219a251c693048105264ae892a8157052440c84dd09aa02ac0cd9268820b22f444940ab89a60524568881909aa02ac7e8904909a62b4425484a7209a1ea452b40ab9032052408284a309aa028c17084d3095220ec97590f3015620e448c889111760ba417582b504da09dc0639221002a008c56487ab25f120ee40c8149020a128c26a80a305c2134c2538a431171128e26a84dd094643c49788ad50f524bd2251c4d51092028c17084d30952128c30f8591152a215c7d090f3006e02ac41c883b123222f444888bb119e0ba417582b504da09dc0639221002a008c564879b0a4e4ae424784650c6a2d2a42bc4d501460b8426984a710ae22e656a86c3126e24ec4b38945111a22e417482eb056a09b413b80c715b2428a42bc05709aa028c17084d30952128c3cd87a921ee3eb401b80ab0a4e20e441992bd1232259c24788911056205403d82e9267a18d413682b5244a2d4c063410589a60524568881909aa212405184a9094e041442b8fd1208a2964824485790320524051884909aa134c5688105084a215c935881909aa2b5487b485789aa215c3d692f890af13549774105884a1354826842509ba135497a80570836108421281b709c2137426a84d309521294251861f0b222a5497c90f71f5e3eac7d68ad5006e02ac3cd83af107620c44198527117a25944b392bd119e215c415848f08c601ec28882730b9a04140af91909093129c26a84df25ee43d426984dd25e6066c568904b006e02a441c8919127a1b0431a883512aa2124418896510ae224456a84a914b24bb405182e1129a0ba417582b504da09dc0638b532445253626e84df09aa4bcc30f84a9094a10641d783b3129a03840a5494da31e057c9b081f901ba046c07a4149903213540a4924485932534388414990320b240a488191572135425384a51742290e26a8a4297431b0c49d89451222499c2d8861724dd2e66011823e9573206426a91a894871ea43d692ee90cb247443241499032137426a92690c3a0522508c2b502e22b820a4c1491031219e26a84e122590b2626a926a8293138426a84a705920524835915710ce4562164c4dd09aa129c97a92f10f52290c5cc414989be138426a82e109a616445d0842305923e7c7d190f3157220e448c889105d20ad45708171034605248c642c98846137c27084d5094e28440b881a3174e1ea43618935126e24ec49e896512ce251448c8857111a22e441c8ab905d60ba474390810496137c27084a9094a0ee41de831706e20fec0a380e505912e9e87b8faf1f5605248c84a1188460b8426f84d509a6129c57085ff056a2e9c3d486c3126e259c5084ba78de64bea5d0c4a723ae476c84788678f521b0c49e891910722ae20a4c4230952129455c8839106220cc48c896512ce224442b886705d20bac0a381490382092c1fd80e506fa0b261a6935905912e6626e84d5157243c240cc81924852e562d78b8b921e23aa5c3c93712ce23aa5bcc2b505d1149e2668526908f259c423488f823607f2416c82d12aa223a293c4590a4e17225afc5290b9114be41b88690395149e297852716bd2dd607d8b7192aa212248dd3d5123524064ae890096db096c16b43a3863e0e8a4e6c59113992da6479886b917a21aa5afc4cb16b71adc35a872e9033206493287a924c12b860518ae096af108c0e34b53802a008c5a5c2af047d2d1e22c804d093a11ca5a1c171038d2cfe1578cc896732cd496884e325992cd626c84d725bd2cce01784ca96571fa42ff4b29940a076c5104b218f220e8a58ec45d0e5d22de4b388b696330e342234b0d8c1216c2584c38b08912c163e78c369033206492d4aff928a22e257ec8bd1075206640c84db22552bc629485ca957312a4055481989ae12a440c8ab9127a246441c80ab21cd21a64a28868957f18649324819957e068c40c4a11911a0ba240ccabf02e212a4253881920fe295c8c148198952129c25288190d86284487448198952129440c90b4921f259c4874abf957e4992574c5910bfd2b8606280c715bb019406d4acd8ea21f1a55fcabf09b62b345709068959b129c55f86c3126e259c44684d315ba2b345688fcf15c300fc5534ad18146019406480c0959b028c5688065159a031a56ec0a3094e2afc361893b128a22e449b8967111a0b842698ad521a2109417582e904da09dc15a90a1018e2b6600a802315912b5601b8aa695a3028c17080db018a2b3615a82e9084a10b48de4abf89b6453c952842501464a9417084d321d22afc4b3888d05d20bac15a826d018e00540118065207e00dc13b80a9242e20e448c88bb15930ef419282af04752afe87484a9106602aa55cc4a70d864b7255ac03701512a9e2538a62952b1dac3b38602950b12cc2578a818ed61d9c2fc4a2b82c607fa277ca2b09aa135c27784d90952129c2518605096612bc5428a810c26185497292e71f2e4b847ca91d10336)))) (q (q (ReplayFast.packedGroup 6 0x50b60cd84eb15a150ae06484ed0186280c568531989da4c62a14c0a9284f10bc2325425a80220faa11c6b30d621cbaa10c7570675507e070887ea83b2ebc39786b30995506e22c84cf09955066136807a9487133c521540589ca5012a0bc02d047d290e3358a42a81709dca058bbaa82b063c063459f8b3e1cbaa09c627049a19e43a089291216191a55cc7bd0f6e2ebc55c872ea823103448e540f95b202a2a06d33d28172b6455a540990662ad2a03c51b09f550160c080b0a37b013c33591bca807146c07b5401906602a29ffc0c900ca127c4d553fd8cba4d529fdc51b08c54fe641f93f79066281a9fac01508e54fce20c81fca7e320c405453ef809e19ac23b53eda6a6073c063464f8cb6193a9f5c6471232237a9f4c92d10e14f9e060806b06d54f8624d8472a727139c9c953df90b612b29eec4eb0bfd4f6e35986b127b31494296872ea7af160c0a553d38afa16ba096c13302594f3e57e80a8a78b197c11f53bf91a220a29dec29b011d24e60238938a7774c7405853b781c2051a9dac7550a614ece3d386c6a76318dc59053af8d7a16ca99fc4e9267d4eb63d386c2911f106444753ab902e239a9d4d31308c94e9e2478462a74704d404b53a1955604aa49cc6c112724d829ccc66526a94e4e02a93408ca70824329538d859224a29c2c6210bf54de6388827911514dde21988ad117d4dd637b85fd0ce214cc244536d856a031a336c4ab0b61196632c866d0e5d4dae0c188a8a6c3146c233535d8b064d66070814aa6af127c04b48b58e2222d41cb506b887e41aa98cc0cd059e4d4a983c58901594c1602a80b08ca7194c7e8c67f0c652f9e06682cf09da03125eec213101d2ce602a9338966b02a4000933896570a6c04a4b21840a21c252fc79708220e8a4ffc2bf264927de0c0887f001602c24edc6a3057e1b924bdc2af17e925d630f859109d217fa4b6c28d053a0daa4b5c05510624c7499c4967840a237a4b2c03714bd13ee04e84fa92bb02744fb481580862052087c76b021d02b601f80ac92ab13545f3495389aa2f724a8c4551fa1253e2748b2a92931d8c4ed487f814221fa4a0c76113fd24ce3b093048cf71d8433d467d8ec219f233cc7610cf1118e22a846288cf1154233446588aa11921cdc317073514f63b1853c92471d8c98c47718eba1dc23b9c75d0ee514fe3b1853e8fc31d7c3f047e38ebe1f8a3efc75f0fbd122622b8488828b02840a2414b8142052a240c4570901121e22b8486890b115c24241478142051a05ac09f01690cb618a832c8163027c058448388ae120a490c3f3260d247618f8b20918b2ce445ec4d5166920964628824916b231445a4883918a220a437c95d10dd20464ae8810902f22f440b484d917a2132422c8bd108922964b388a48027259c009487392ce21ca2c7c91d0b1d241648e890491f3247447c420592920812031c94900c524664a4892291b7252446d42c992da0b22453c96d114d245e4b6896a921725b449048ad92da22b2413c975104d22164ba888490bb25d442e4909923225ea45dc9191175204e4aa881291ab255446a48a192ca2282407c965101d23964b2894091c7259448b471192a61c42470c9510e21237e4a787108d5b24cc356458f9216163a453c9090b1d12b647184ac914b238425648a391ca12b2450c8df09590d36453834c90e322941a6486f91460d32436c8a1069908164378204904f21b4102482590e20812031c82700c520464128062802720440094817902e004a409c8130025203e4078012a64b138404f9324a6ab013423949d388b2274a997c76726d9180622c8600a65b1d9c9ae530f814a4d826b2c37f1ac9055e052815682a702940a94159814a05620adc0a502b502fe05180bea617028c98740c78146031a3f5c7670fd5322e1bd8c8a87530c7c1d443a7863e0e9a3f6c7670fd9055605281548a1f116c287447188b211c23f8c7670fe103ae19180ea9c131da498546858ed21a12319c45d0c6511be22c846e88ef116423b447588b211d2239c45908e5082e190820a818b028c06240c1814603022a3c76b0a8d030e27680c28e0b1d7470440ad813a038438280aca6271f2c41553118c462bc25d7c595175d2bc62668af0a5bb12bc25d85caa5530b2c9b252a1819a028c0c7936103f60084073843f088a02fc94fc2cb06d5251e48c8946a3831944330872ea37b133422c852908ed46be3ea86e4942f13ac2c8861f142d420610780f4a0d711147ae5033819e026625080988167017404f8457105620fc469807900f602c40598483020610041258a5e9fa3010c32088149ebb019c7ae4f9f8a5215c25f3c09d17cd3d76034836a9eb71a8c3724a5f953a01e41be8a5e9d0f18d43634d7b89d2164430f85fa988b4ddc13e4c4392721b02053c48d0086029c27a4be7806e2f9a417c8bd105d2f9e0538bdc97c714cc08d8570814f23ac41980a697bb124427a4bd78c1a13da04cc135053e025e04b801501312f1e3a787c6977f11642668529009e11c25ddc05715392ede1a68711265e2282122c29906d508f6122801b0479030e051806d05a2030a5d9c19f06d52ebe2c9872e96732ce426e84df25e52eae150836a91530d3446288a8974f334c0f38d9890b3259c42c4ba18e8e1f1a5a5c04b053609123bac459099a127c026877495b320ac419c9671065) (ReplayFast.packedGroup 6 0x1cbaae5c42305d557265c386c0ab8f00f42498462ab8b010c23155c3893614a4ab655c191a24c7402e9529016214cca9e55bf819a0b34165812f140607f2adec4d1098a1b242e855bb80ae1212adcc79b0d7d56de5d785c8ab6b129c36055b3825e07f2ad8c5b1279e2452ad7c01708e156b60838922ab5700fcad151e1ab3a478430691d6ab53113468555a7810e0e4409d55a58346056aad1c0a909aa5582a76c05509b601e44c294ecab43258c3b9559f80aa518aacec6190c224bc2584c32919890c261848b08a99b533403c410f821e15baacdc057091e01e2accc2950479565e13e9595a78e1dcaac9c3071b355646187844cab1f23bc279558d84e64f0aac5c24d1a23189c5db4d0b9a12342c2308d10ab130e342255587930a23b427c558585f6031a5b4c4f716d20722ac1c7732b03242c4ac4b3396660562abfc01528a955f626c84f4aaf70c0c2265579805a0902abbc4cd009a11daabac4e12a512fae5f58bf901e63002676cc7319da03cc685557380ae203aab8c4db09e555be0c09304aadb13342374c0797fe30042308c06aad717b4a64c4170fe1097e1af825f089e0c3c0494d8f8cb2013c23b4d8b998e33141d68cc89b0b0154a64807a9b07038401f885b029504360868d991b120eb46c7410d821a362c1d88d84821b0ebc1d98d82821304340848032aad3124c01e8078aacf136c99c556580aa015c755556391d213d24fbd31b263a13944fb5561906623ac27a4113822600ca42dc85b106e02a2aafc7690ece1bdaaaec7590671556e26d84f4aab3270427a5557808e118aaaac4f5008e5462aa9c739292125c64108970aaa30b6c4b4554f8086206c231554d89aa13d2aa5c03b2a93015403d53f7a7ee223240ac4551029551e6568c9d0762327a43fc87510fd55167ae8094aa87006400a8118aa831a8c26c88a0a77701549dd8830aa7f13e4360848b0c6a11d2a9ec1710bf554ee5039539a68e16baa9bd51d091a54d647587cb27f554ce2be84d7114954c641a8833119223ac23184f30a2218142e645d380ba12122e6c5cd0966174a1d2c791074954be048809304b651eaa96d3450b6954ae0af930eaa53017424155278b3a064c2fd55258f5a16caa91c583276d548623189110b5d547e4d784f6aa3b1234a5e551b80ae120aa8cc9c108c5545e02180a8aa2b13b49a95513849a0a02a88c691047d543e03a93c8aa1b16740ab550b8066293c130836a8f1f04040dd812a8f1b1e343c784caaa1300540118242aa0f0b4c0cc80c4aa0b1234279550388b2133426547c58f161f12a80c7390ee553fe3c38398a9fb07ac1e9844a8fbf1df43ef54fb882a1bcc99754f98ea211442678530a9ef1bb43f854f587ee10caa79c9eb0fd953c61f08336874b05341d254ef894e53b647684f4a9d7136c27a8845267153a63c587ee961b15f458654e78b2213a426554e5808202a2a71c60709e1538646a895290f722b443d54df8c2613c2a6ec79b0b91536e0a489010cf21c3429e49ef93de17e420b87eca9b323b44c2943aa9af23b44a9538da71a2502a6ad3e51135533e13e94cf0c8d534e066819b03f94a860af92a0a9a3057c2cb85caa99f242c43d543b807250eaa66c82f09e5532e2cb8158825f04dc097836aa9934eec41454c78b0616ba256c4ad268a16b2a62c9df0479530e4098834a98313ac0cd80c0908b211447954bf914223a2a5ec61509e520be41788f2a977015ca31c03728c5235646a88eca9732e2c2da54b789d617eaa5ac0370d820d2405454b3935e02a2a58c58311492f9e0cd8be6a7bb066c9ee544fa89e14f2a57d31d111552b698e949ca957008404a54a98b3a06ca551c635154552663ab9498a753123c01e93a8a8d30ad4a3448498f222122451c6a311465212a53d29f034f069c06053a9a67a19049d454a58b36166432a48a393e6228aa51c59b09955286024864108cd527602e949ca93f139c058549d89c202c2a4dc4a1012d526611b8334a7fb127c9fe5497857e02d2a4ac11d176d4d062739340a9271e9c30b85b4a9230dd43b8548f86ca0b5a989c04700ae123c989548d81c2051aa45c79708221fb2989d43b26264fee02393fa98b3312c62a847d18b1522631a82208cab1954333872ea90f4f4ca258845122952163209480a90718742e454818d461b02a3fc11b012951f62c0839897570a3c5d5547b827204c41b5547989c6228294fc0c1253e4d4a426c84d122951de20683a2a8eb11845a85473805a0374120832501e951c616882d306d551be0d381a906d54a7e209929ea657012c03280cb265551b628893d38c164f4aa35c4eb099551a60b880c6a8cf11c4239865127b15196114803282eb1994300414782ea16240a35081a102203aa31d40f287551861698ae0a8bf01ac036836a976706845d948f991f22382a2ed4230995516e37f80d6a8b31d343bc8334a8af024404a829f01ad51560118240a8a74e2c43c8282a67f2d6c99f54518d0e1bdaa27c8a9120d512e272944aa89b038407b544b82f202c2a24c5430a1d511e02e84e1288b05cca21d425016151062948470a67f029499f543f82462faaa1ec05500f150ee0918078a87318242d6442f885e4d82a1bc0a91097212c41b4bdd97ba03eaa1ac5330a2215d2a19c18101594ff626793fca863509499253bd80964ef2a17c2270065)) (q (ReplayFast.packedGroup 6 0x1f0c2e8568d8ea62d92b45d51f01515a26275819b01895a1e00e80310475216e18d83170086216c0a2568589d6031ab41c32f04795a0625784bd0db14f9e50193e6acff1dac08a836a87df0f9c0a683eeacfb0e0cb15567b89a21f0c0b189cca35f138c8d7567989ba23a24e0c9c1282126be4d7960aaa3b032c9a954678936519a4bfc73912fd22164ad8884966b136c59a54f989aa5472a19c5892865170e2e194f8a9bf1364a6f4a59813a2962b28c0392ca12a662708a9891830dd446056778e6a1dcaa7ec38329f9501e22a9406904b0c64412420586320812413c319104d4d860239360936f10244db564586ea59122e9c4e10ba558c61ff9630aa030dd4a8054ff87fe53faa83c4ed2a0d51262cc94489887310c232567589d606a420a80c6ac870f54b21555d870e5572a78c75329e1194e35a8652aca7010cb295673acde13d2b38cb65047959be4e08464acdb3c5c22a8043013e0c6c18c805d101e4fc2b35c60509ed3c96b2c8f24acd314441dd879b0ba12dd6021831b062a2dd4a8b5667885a0ba2b32c7c32c8d594e054883910ee594ab31c29b012d17a62be85e8acc31a8c371565f90262102b2ec31b062e4f5aa61c31b0632010ca619516ac77012cb1d565b8b22187c2e5565980860c6c18a8a070a362dd2217c043085e281ab2bc61309ed59563cd86c6aca70c6418a804104412dd65ba8834902f136c22a809f06360c6402a8493007a13d440b88f2aca30c6c18a812301e9593e18b831508460ed251fc31b062a00fc51f564d80ae55a2b25d5352979592626a84912b75520e2c89482ac8f165c0b085d0ac7f05741ce819102a558860c9859d02ba0552ae4c60b2b1f15f4a9d5589922a2bf45035551857e4d42a94d47b01295456b17960a9357019406489aaa9c706645d55337809a127c99b5491a7aa22baa3cc48d2685504626b94e29587135c56153ef80aa512a9f1c57d0b612c7622d8b1ca74b252c4b4535f894a13ca8b9c05728753cdeae4895297a700ec13b95f089bb115c2be84dd11412f3e31a846e9797165c0af9310969f1974ae14b2f8b5e135c9a2958e962319742374aed899e4fba561c60f09e52a66247952894d315f4a3c4a3380ca032ca8a49b783ae56224c0c3cd282125fe081949114361502460d645274a554a44ec5450bf522163f889e708160faa3d9c7830f651b5e2ee95ac897f1d6419b43038e6a0bfe1bf877085fb0dfc0dc420f91824f540dc40e58f0e0e5a04dc37b037100a6014816b035a2f3c04d80e517a5026e014816b01360e2c20582fd089e26dc0f38a32813700a40d68bcf02d62d3c400809a81cb1fcc04dc69b179500a6561897f014a026c0518f331e6e430489a9173136e00a48f980410dae2c440548831097e0b8417f830305de2a645a78aed06e2083c4c0824b07ea10c4460962d01c912fe36b8a33162200a456184bf055a0eac1eb83cb07c61aec5a78b2f179e0fcc39f87830f6255441cb46d795860bf453484be85fb26dc1838ac2805326dc0529173014644d48608f371e662b0c10686d705c20a9492580292c422a6450382ef10622bb498e8303169e0fd444240298052005c588824113020bf45a746d7841a2b0c4db84bf07560a9c44e8b2f26be2c4451983d707c62d3c5e783f306de1cfc3c186d706594d7e5618a6987ba28ca25fc0a3226a48fc4db80a522e62b0c26384bf249628cc40f8b4f1302108c58891b12c4207a40e78a9914d20b8c0c08aed24f64f8c2ff4981875a58fa45fc0750505227644e8bd326be2f3c15782ad07560f041e3820d169e2c441fc836f0e7e0cb49c788bf08660c1c4c056458e720cb2b21c3832c831d4c19a563f87662cbc9af8bce81cb21bc072880eac7b0b6c1cc563b852608fab1cc4150fe11f863be87e0ac6f136c9ddd3bb15694d7e05283cd26bd58d69c7832c922f1dc43d9891712b157e627395f8ac6723c427b56318f0e1f82119c3850eae08cc19c485380ea214ab17c9af140d5026a04883eac5b016402d886eac5710242255629a70204aab13c5112c4b038407d549f87122d92442c377049609f443c888527160b140bd8059293d588e57f8836910f21bc44382c4ac4308ac18082a8a7731d649dc561f970e1b0aa1bc98500ed28fea1b80f4944f289c2d58a3e936726d44d98032aa5f104ca97561d8ab22792b0dd3f705d558661eb844cac2f570447456158c0a17fab09c2e706ee0ba2b08c7c10e5d583e13b82eaac1b184caf4556f89ca55baa57d4af05cd582e30a84f6ac13130c37b55f180ae1244af8436586ca0a8aaf8d5f112a5581e1c38332ac0b0a8404b55f9abf24ce29d1c0cf27452e2e5c585b0a97f52fc278560380b205dc058560189ea57fea0488eaabfb046c0fc55fb881613ac3f85515859e54525ccc015173157e642189470dc957de26f95baabeb279c37b55f389b6015427a95f1905e01eaaf7ca03017d4d369a68a06abdb160c0564a2b888628aa0c6c0e7031a0552af5c385066519a633486570e5d57a6a8f8a06abcf031c0ee9352abcb181caf1c4d709ed13be27a84ef09f157860268474abbf1eb4aeec6a314c5576e26c93fb1382537aaecc31707fa22a2aebc24d2bab189c33d55d387b21f3aae8c4d909ed2cce05285a1073e2ccaae0c4e12b814fae35186ab27d5573e4bb87e0ab9b08fc11e82090662) (q (ReplayFast.packedGroup 6 0x5b5e35184df11415b5635184df114954b6482853ca6c74fec9b1969aa827102c3f8537ba6f642da622d55926852386a9a84f08b1f163c4704129928209340948c44a3474fec28d952d11953b2e2a1872e9d93015c26a803d11d623a447687cb11a22614ae384652b76504c03d47dda9de466c36d94ef1d923b2c01e895309aa57c447588f111d223b413d82730f96242446889852b8e1194a8d95bb2c9a18f431b84fd02062504494892f12624e2416489051152255c29e87dd0ee6468c306841d10195b4e491939112815b4630c921aad9f082431956cd8c1e49e2b5dc0572d755b1eb6385fead670284b5956cb885a1f5440556c98d461b0ab63c7d1056a1b92b62c6530e5d5b0e076880ead8324b44af47af81421eba9bdd08b26f6594c7e396c112a613e430c90ecad8323b44c2917321695afe9c48bc2ad7b247c32356bba9b2254ab5cc74126134c244999389123d4dee73b937aad6f1a8c936537ba6f642dab5ac3dd04812cae02584a116555ace2c19540ad63578c278548f86c2523a466c8cd2d5f27cc36356ad87662302b55c6412d395aa60738032ad4f10b430c81c8ad4b0c741908240ad4708ac1c283dd06655a8626c84d525c550762508c2aa6f74dec85e4297852e0a241b5537baca642d426a814511d61f2c9a19099283a422a02fc48509021b84004805f2a821e142f0937aa83b507414d804b00ca128404a870105a20b4c739947aa83b1c0485a84d5028a23ac3e5885900ca594c27693530536012c03284a1012a13b402384650c6a5a84120831d28395a8614d804b00ca128404a84ed06425076a0e8ae120f2523485d5529894254a2b4fc7d11eb553be9a180490c822324a778c42ad3b1a8c621440d881a0b5a71fc493091a38fab4dc03d02460384a01481189d6068c408815aad33186482156979c86123c7bd5683891a3a02b37c9f3276559b692d848f2031593e5d986832c9d228e2c488a2a987488c90f916929864672b34c2d303524c2a570c4eb2cd22b8416982d128f559a614d8065035202e4a30947a914711544515659885a18440e35653a8ca42dab27cbb301724d92b11c3290779585605085832c16578eaa088e8848b0a2c12255bd891a5476249901692871a8c47589432ba25474372553181ce056aa8ec7d12c29530e35193dea8cb123485a541d80ca012c04a829b00ca507416894618d064d92a0ec13928f62ecca3053df814216249ef948ca833146c9e954178b2e055a385c0a10e15478e32086c0a03b012c1564fe791ca24d27dccf4b0b961f045d74f4b8b9e17342958bae9e9346a480c917324b53d0621381c69e5f028c032804b149d3ca697a948d23213c9611c94649e230064a0b4f0d80a650645cc4eeba03a52347f34ee980ca54720d3c06b034d3b7e2c185b09da7068c985802102b53b463b3876b0336180a766c4d12b7a1b6275ec0cd059a066405f4eb989b2135c97f4eb78c0e184c82b4ea58086372ea5984f4947f181c30991e2939b1344a0e49a789be546a42dd66f15851ebe26b870b8b122282383c2912d0511ee26c84d525b10eee2c1857d23150e9e27580650196529a1a1c61506850d1e191831f02b10d0e30786192601051624684f480c7018c1d38043015220e445d814508f63c420a2c04301520c6c418931b107222ec79284d10b4659b41a3870b06861c1c18b83150d7628fc0db8f1107760ed421287af12d2217442d81451d71052e246954c828b052c0a285890311216e0af89a680c73c9403187c309a2058c4e683171e3a3ca475b8eb90b12360a031cf250f86018c2688043015220c498d831b062e0c5478e8ecd1d6e3ae442d814b094a3a9441988eb2a6213cc1ee83cb07ae06f46e54eb7ac8e1444aa78ea5891a3c5a51fcecd147e3c42717c4eb0346030417780c696eb1444a9d49a78b2e269a51fc0432c45018eb3680631d4925be0af818f261e204601080c08b3f0a5c04743458b42167a031c0630c6a0d121d3c6ff1e190d16b29865f1dd5018e78e8a3f1e92018c268831700860d1478880a9107220cc45d88eb08f61b6435786b31e5e0e9cabe8c2709260324717447b862e0c543cd83ba868b3d2403184d1062e0c54021815f0b2e0d140548839117659a45ba43459e92165c031815f147e13440219517106a232431185cb0a22118c2468f5480c73d2451f86ff0086018c7a292452c463b7a031c5a30dfe59b41a3831b0e160d14383831706320c5435d804308aa027423d80631d7a02a441c8831106622ec98d880f11d6593c75b814b076a0eec25284250f5e13d4053896f0926204275ec31b062e010c04e8ebd015220c498d814b094a029c7aa40638dfe11ec18b8315008604f403180a9107222ecb2783b5084a3ba2031d66d068e0d141a18455013a3b4c5038835106e20cca618b7110d223acb288063249511ee7688043015220cc475809d08aa530c7a58f410c3256ac23d95049eb3183caf14f49947e1bfc7a4965900863d64054883911760c5c18a83b5084a3ee251fca3f1e4a13443e181630db213144d34f49acb23d2251fcf2509a21f0c36c8f1d0d5e5a5c7668f2f1d72216c51f8a0709b206eca8f56978f861344b23851116e95a562599693898a1b62431c8eb2bc9018e30c842d09f213dc0e3848d09ae062c0318862ac47593cb1180a8ad234d14586568f89a2) (ReplayFast.packedGroup 6 0x3e34ade8700aa3b0194a8e55bd80ca010c0548839143e547698582b52cce49ba9dbc64124493e362cf8043015220dc434847b1f1a046c0b881c1085a49ba8f1d2f3290a487a7c6c59f1e2e11ec7c692689ff73bec77f8baa9f1b068c0328b2b02e2010c0548831263620e44f991eb22e24edc25591e28d570cbc1b545878d56161c4504f1b8b2e056a78bc47b24d53c362a295429dbb20cc4758f588fbb188c0fb447b88f612343ee923695c31d3c3374abf865e0e4a3eec59f08f6122c24687dd2a3a5bdc0648135012e09b409a80c900ca010c55f80a9107220cc4f98a1f11d60b9c15a9353017e134c2768199032a13dc30282a12dd23e44a428ef6957f09b40648065242e3e2c7c69351051e0a8415a95ee94231364b3047dd8fba56f423d47dd88f612348d387dd0b3e010c054883311d611ec2468f5924bd1f762cf804315c202a441988eb107227cc23d848d0fba1904ada84f7234e11ec2468abe8fbb167c02180a9106623ac41b88691072287c23d848d09161f74508919b24325b44ae84a1188f612348d3859f08f6122c2468043015220e450f883710d21f7450884d924c528460328b2b0236167c23d848b091a2b8402180a91072287c41b88690fba175441988eb2c16010c054883516e220e44f98831091a027422a92631e2e3c6c35186c32a82520439d878108c218dc07b858f81c603842c747dda3d213ac0328b2b02365bf45088edd1db61f72508c42d2d4e28441744ae188f6123493047dd80ca4c8c5708b2a88f7167c3ee847b12aa48da764c4d91d4911ee23d90130fbb167c0218ec912a202a4aa788330a2223acabe954d09ea13e455386050f3616ac78692190fba02acb8092148fbb11ec2cf8f0d1d92010c054883311d613e4aa689511ff65b443ee4f0d8b3e3b2402180a9106623ac27c954f09ea2a9c2d5879b0c0a5534abe8835130a20e450f8511102a18d423d96991e1a02acb8092d89e1b135c3cd860501565c0481d92d503364b6c40182e905d60ad4136930b002a008c0298f0d048201e41e883dd2bf95c060b185ccad33167c764847b01b6010c054883311d613e4aa784f5154e16acaa68835130a20e450f8511102a18d42698ffb094a5a6405556a18c324b82b4cc79b0c0a5bfc2e696a102c209b4b4c805315395bfe8e4861925b55a863cd86050b9a0584b4c801500465ad4786569981824d4c0b882b505d2200c05691869ff75a647fd4ec98b3e3b24b508ea4adf323aca0ec04328013b2623d86db1d92407a9d2c38306d53e4eb748bab2cfe188c38987210eca14c42ba4f8f90364d0a23dc47b01924ef4156941c88f7167c23d92371b0713543d9c09d014d11ee2cf80432df2254405488152a9e20cc31e86370a2223acabe954d09ea13e42528aa7015618143cd85ab07565bfc8e78f8f1f2611ec30c85cd02c2461428b8d830f661e0c9d256ff89ae5bfcb68919aadff1284032932316565bfc30c8edd23963b6c57056ffa5c25bf60328b2b09424c8c7ca8f9715c15be6b7c9260adf7186427c56f9ab56167a991c04b26455bde02589aaadeb1a8c385c4e30e155bce30f96f18b22253ab77c19b1f3a3e6c50156ed89d6066c06356eb93be07e22cfc59f216d24469fd89110b065b8e28d85ae9d93498401e95f112a609dc76456e18ed61d9c2fe56058f5a1b1a9bdc79b0a22173249cc4a11355167e9bd845f0b3e124c24690e92c0a135c49c4e9b975604b404b49398926123474d845f2c0a122c22a936921d6019409a89ab0d462cac00c90a10c82521449c893521ca1c2c4e0907e9d37117c24593691d063a0406481351d3558169b4942d21cd55a60af92dd12dd3a6eb02942a8b3f167c8574e998c2613e22cfc59f1d32135474d88eb09f2439430990ec9d3713543e593fb21c93a662cf84f511d61f2c9fd90b89b0f015c6c3459f8b3e4dec3118e9900d601b4ab484d909aa135c05590e721d63a0c7408163033616444a7836b025e3a6aab4c05309ea23b44c29569023623ac3e595c70a2223a44688623216a5b4ea8d93eb8a66367a6c3c03d1b0d3a6674c84d909aa43ac26b84d509a6188c873819b142e164454a80c70a8a253c16880ab1d0204bc1b581631d3711040fc4e998c4642d427a88eb0f96571c28888ed130a23a4468951b2c9a14cc6fbc11b1b3f15c434c85729b0f57c4a8d84852c9a040cb694c858d524faa4e0c18f2a55167e4e08fc68267012c099859e938332149bd942d1d365b844e08d9f1b0d27067358e9513823a326cfc45f0e261c7c3908e911cde14c4337851b0c8212846fb4d87a6f604d406484a1012e0a84b7149c193824d0a6a4c407089132169bd81351d36032431196e11d320acc2508d87012e3674642837305420a3c34d86950aee36846cf876b0e6a1dcc32089611cd62aac501878f1a913a66b70937b0c4604d474d80c902c607dc0ff8441032a066409a80c9285a117c2508097051e3a64b74871b0e5639ac750866f0c8218346fd56e9851e12845d5967f2dcf1d942bb4e999d323a545014e9ba6f63a6ca1696e5a20243ec869c60709ae238274dd6e126f6032409a8e9b056642a486983291b0f128404b8d8705420cca74dc623026a3a6c74e80c902c607fc22096e3a8561c02b70d37b277b0324032813527795b7e20382d6adbb1a8c53456db884a476ab6cc79b0b99))))) (q (q (q (ReplayFast.packedGroup 6 0x66c31096892d56005403696e1059a0bb4b5295b2a4f31bf493c56c38c46110c52e8a2b026e56fab55c0cd2982066c31084eb2d120054011806d2dc20b3411d831d2bbb04bc9f394d3888a534a466d6ab0f4e2334aee56b78dfa49b2aeed6ab2bba010c37e96b6ad571bf4b55804312a25ade91195a324315aae24c804308aa1a8cb5b969d0c825aacb5796bda43a3bec77f8623254233b48b456b7a066126406680432982066c310968900da5b84166969d0c820be40fe812f1df638b44aa8ef6abbb1e9c02195dc94bb110c52e56af89ae3a92b55cec9243d5a9e30684f0ad235a4441b569989ca2282256c4e3095959b63d396c8acc3110c0b183e8abff40cc80b55fd8d464914ada904cabef5abc41c4a698cde1a7a4b2c0230036024224cc96514d240cc24c9018abc74d142d94a6995222592256c7a70d46027422a86090afa29a4256893508c24f8aa8cd03320055096288879b1f5d4f8e35186bea2671ea43634fdfabc655f24b2cfdf12ca44cca0e88eb12a644aa7efd133225925968998965019e3f7a899d3a912ca033c17090190dfa2544021926d1e3a3c84a8c4fab80863eaa7d7c6232e013eaea128b389df312ac2d649659f5644cc170804323c61bf44b290331df13eae14a820d22660b8402186fd23c640cc7d595f72bfa110c1528311056a010c8f193e30d4657fc02a8faf18521fdcafc55ffa80e4112afbd0330086478c37e86232bee4914515811b2a3a4062afec04323c649143d48faf208a577c82555f78f52010c8f18faf203157be35195b4919b19044669342a2671bf4896903322663f7caded5ff2af956d63d48a62a2c73c5c8b14ef9a0125aac825496580862ad44a88ef91dfa2594911551d956a2b64a1e4faf956a20e44f996b70d853eae8268fab1f5e4beca8cc96515694fc631a942892cb139c02a8831106a4c744c280b12672259403c53e3a80e4bb21a2c34502b54edea8c84f4a753010c8f1c4db1b953fee2d488a092cb040420082c112c93fb62e4887d8a5621f242bc7a710ad3e9e3af87610dc13e4e2cb81610b9d3d2626c95589e2f13646e54ced8e164fc254ec6710d3d25be30593e292cf0ad49a8413380ca0324099942a88f7128499141c988f6072491c48a3a4d21c2c8b8482782be505a2cfc4df0d462394b6b857b0b3e411c534870b208a3fb4311818f12de057c0ab84af0b9e07ec20283c51239167e275819b0c425b1cb4441c988f6496c78b859f1146123c40a86370c7a010c0548835130a2fac139954f2752072422a8827015220d44c280571062234441c89f3013a1a8cb6b86c32bee13fc3c087611f1a237618c8966904f11ec936420584a208120e4cf17039211ec451925b275247aa1c9c779072508d63d38a628393072423d82352032209c23d88dd00da014c01180150b3e010c0548835130a11ec40a954f153a501c03c86350a2209b47a4811b1732090415783dd07a207e43119266846b167c02180a9106a26140e4847b046a09b480c925b17d7123c5dd423588f6228c46e8ced0b3e553c40a86350086228c413847b08aa501c92d8511015220d44c2883111a2027402b80791f1a046c100823524ce188c5f5823d1f2602acb694f9382c65bacb804beb855e058cb8083d903f108d616881710336063c05c8f491f26188c5f582352da62fd40b180aa97d708f45f58163055d3e4e8c4930725d13d2611f82411e920abc18e86231f4d33b6451946109da4d4c41380c703aa076c0c781712dda4fb4af3859f2a9e144440a8635008602a441a8985106211ec04e8455280e3e4c02b8bbb00f23e34079820119da3fec11a8f489ff7330c1718cc899db335c1718cec9e9308fc1208f49055e0c747d3c32f1f32280a7c9d17f260e4b327c6d6c300f13d2611f8241055e0f7cb8048a388f6072480c4827904e11ec0e4966c904f167c23d81c9008602a441a89851e91161602b8043013a11540708815015213ec3a0883111a2203cafb82510c52209cb5e41c9839204d4064942d00ca11ec2cf809d08be3c5c25093231356025c00c826d051e0a847c988c50b0a06640ca818f2dde3e347fd8fa711463b0a2c2d42d0086027422a8ad1276e1a8c0548839106227cc450948523c615f42c289c124394ede02192230c8202a441c883510ee2324111846726c21444976862306524b740b192449f27032409a84a1012e117c276950715a2065478f8f8d85420a3c25081351f25161691196f522d107260e4847b235107262cf804308f602a441c81c90b0a1c02394c42d0395082622e82090065161650f951c83933e342cf847b0b0a010c054883710d205c408d926f0c2210b40e4458582e23e342cf80431e2e02a441b8869106220e448489f300ca11ec04e8b2b0e521614a40965925f516162ea88c502e21154320863d0c6e488c9098ef91dfa5b5c2c38585059248944ac8611085a1f5440681c91f5b0e043b947299f1a167c78b847b008602a441a88c900ca2cac9db846702e2175441b886910624c6c22f96591e5206840cf92251e461ca47d68baa8e53067c0328b2b02e2128404a8097003602e44e487290ef23eb45d947298a2202a441b88691062234441c887713e615e42ba86050a66151c0e187190e5203cc33782210d3e003496986712b6a12229dbc171008602a441b88692cb24eda7c6c59f08f6) (ReplayFast.packedGroup 6 0x6843f881c5091a547c1a184ac838b46a43e689b7038910ae30b92e8838b046c0e2842b10f620043fb8e110d22159470684611c0d21ee6bb8dc71c26376c12594ff10f60a0a1e6c3ab079a228ca1485cb0a2255742b28043015220d44648bf317f23024233891d842a265a451c04308aa02a48d485c710624c6c45191e11e510f360d081590fe20f347c99429123912b68e691d12396473c25691c8923b010c05491a9106e4d143e6891d136f185c30892e8923b343c69987f71a691f3697a941925dd1c7630286250abe1c740b085c68e3b17441e681590b8f010c22a80a91062547c98d91a911464634a4692f0817b1bfc24580cb00ca0a7c0498019012e40cc9958a33027204c495289b705960b3417c80bd0182134c25784bb0b8e056c0b286b91a162b3235cc71d26e5171e18f83a30e3a51ea199c91d0f9a362a05ec9b71466032c2459033053e025c166932b0dfe0be49528139066604c40328093003202f466282b10146171c0d1816517e9171e02180a90562007400c88c5035e165c6ae814d0b8e043492291152a3d171e2e3878d09961f1c38b86b89abb2474667911524893316819848b265628cc30e88c5035e165c30282b1008602a4a8f9245123a17040a6810c923b33140ac8cc9123a0ecc66949b78196122c14f80970dfe4cac03289b7017d2b3625d84af25ba2b342e74d0b808602a441c89f3091618142af85d10f362074685951f248a35748eb842725f135766ae86410d8d4a9637f80cb091640cc995804300ca28cc0b792a526a6134c2758625015220e441b89f3268a50a4a3091d725d650649785461a48a357432086c10d8e1a8c3d692eca853010c054883311d620e44f9848d2852466e8cd91cca853582cb7f8c04a3371234a148641233550a624691cd2902473a952c48b206605bc99580cb053e025c09c833302621bfc16582cd05620be43e78cc51992334c1d9924b248a2b2424687a7254926de4db82b106214a7e02a943a8773109c1dc5231a9520562148c291050e0daa0c8c191073a209a8dfc3252c49468626a950484cb542c132836a80e7086c005807301e93b3637f8ecc8a271d042898c849d9b0f2493593a91d99092610882488f931d1c3e44eb79d6e413c3069052a22b492c30c860d237d444e3d58b0ca07718348af4249849218a4a674feb8f5616d27c7c7c309a21b6278bd01b0c264082766c3c9226136463e18ecc9b1b05e4a4e43c99c8e3634ad986fd079236449228043015220e44f9926d0b3e49ba0d2c1a5129d364637e804323c6364402180a9106623ac7f54da3abbe4bba6c8c49900863c5c8f191149b1b010c7c78e47079236448898a331b19364681d8e47222628cc021895101523c5c41988eb2df648c26c6c043015220e44f98d5da44649142cf92248793391c1e495b3008650a43208d8d1aba391c14f83c900ca032c51984990086115477d8eff280e487405488351192118c28884a1012e024c09c813100324a7c1d384d3095e12eca61816102b20f34b234d8d8c82126472383c91aba0a7c03280cb1466115477d8eff280e48742508097199604e40988161253e0e9c26994c29abb357472383c91466010c0548f17106623acb7d95a325cd357672383c92b66391c1e48a330932010c4a891a11e2e46721e4d113054a391c149820d075601c402182e10152205441a863516e22e6411e832509422cac6ae8ccb02360f4c1f083c901ea36446d18d8d01c20ddc3c183f328c20a12889c95123d6010c054883311d6254488996fb23e5444e24c804312a2444c8f1919cab671284995555b89d6068c060551da80e4872a69c83311d6556aa30d63d10f14e9618e93a4a7e302a441988eb10624c7426d951d260a06ecab85041854a0584788930e9c8f410480c8e4720824fc2451d26d0d46228a9f8d4bb24b5391e7239041a082027480b84d5014d458e0369460a08341044aa92652c5e5bea820c49912aa469a81dc9510932465a7f5c4f90c32458a723c499235136de02e901698b71f4443387fb0ffa316a466d021092649ba24cd033093107d60ae81f489331264810926f12aa49922cfc7a92d91126624c96b7093223348198493091a1bf48204499919a40cc24c80cd00861154351859f052a36dc7f584ad2076123c8228e431c8e5b0cafe503b99da40ea7f5c8cd1b6e12647f5903324f3411c24792cc8e0f0a943834db7891a124caff459f8d4623348198499019a010c04e84551b6e3fac93484ad2d7a190436089350e1640ec247859ea0773dfc7bd917f2d564b2a7f5d0332d2e38fe0669689059a18840cd96e1298201b427595dc9b6f1a8c8198499091a124c6db84ad1c7e24d4a408641200d38fe249848d08aa1c2c71f903b1c7a5aac7f54db7892612343519033008636dc11a903a9b6f124c24690330932188c81e8493091a40cc06694c109d65a240d3806d1c7e38f4166836b025e534a466cdb7119a5abcb5b48cd8932233414a93f11b6e49e29f8c04327e256ca6dbd4070932233414a80432d3a18d4ad9863d0d461b6cadf87d52d8e36dc15295b5248936de14a820d05c22e6475e87f11b4a358c34686991b6e36ec126959786fe565ab63c4e31d495aae31192a0ab7f1264466829500865a7431a95b30d46033476492e91f363e7431195b5248a110c1528a5d0e0e56faad9c0cd2982)) (q (ReplayFast.packedGroup 6 0x15c417811e91df261447696fb21fd047e07780df014e083417086ff023e42523e9c4eb294d047e7308e65007a1234abe95f111d623c447488ed0f96242446889852b8e1194b2489a72c9a147c28b86370cea049c08f827d10f2220c84b936f1296258c29e879d0fa61dcc306880690f716740d194b6814f029c077418b81d25122077c87b01de037c26f80bd03163f3402786650dfe3f5c4b7848b08e611d426685111fa63f6c30a87a70b6a4d14477960a92df02f47e686ff12de3f5a72fd3d510c125be332804f093613c423a8fd30a223f6c30a94df0f4e52e20c5c18b10f703bc84546a9975e5372077c0df01de3ca426f80bd140e20cc47589b7206e13c482985a98c2a5742077c95501dd13c633295c281bf02f406f84f10b5246748048e6f214516a626f80bd091a029c7e2908900ae50ec4c288ed136e42b2278c0df08be39dc2d484f101be1bfc24680bd189a3f5c02b848d09be50ec4c288ed136e44222d4d08b09e3037c053c09d09be029a26ec48d2975071626881c481df02f47fb40df81be03bc8f5441f8c6a56e2077c0bd01de137c7fa8fc5007e02a441988eb136e4042077c49100ae03bc417908881df1244a5d919681bf397c7c980df031612440778e671cc6116426f80a309361bfc84a90970442424426685292b8611c431a86610ca20064a4089f311e213c4275944929061e343974221a9be2e1cb3640ef892200ec077418b8922015c41740ef89be372a06fd1a9216e397c7c986ff044200ec054883516e2115c04e80571062048c4c280772102037c07180e1002209e41389651106e4d144348839128e137c05785a91f464bac97c86170386072c20f886f10c2062c26e896f27a6161c35487a301de3ba22d4c09d09be115cb6b86a314c625747d3873b0f02085431c894b01fa23d42d48520844321ec92286ff024614a404e803b00ae115c0548839106220d443b898516e250ec03b848b210255b406e801101c218d411080ef0a5255b431a84cd0cc219448008fa11f4a46345d781612c8e05644f18ccca0031a8c4ae487b8a52015c55a883516e220e443b803b02460ca4a31887b09160044a44956c9f27397c70386ff1f253ff600c944891f323e42904f93817a3e4c7e380bd222a0104351919b1ffa08d4800519b89be424e8498a06a22b02f480f5093906623ac4db960b20a53e4e05e8f931f8d3ffea41944906213e4e26f80bd1f263ffc503883311d626dc82d4f93808202a441c89f31e93520431a95c29623133c24d8b109cbf069c72f80571cee12447a4908d024601e44c288ed2df643827a4d1a51e531244a5d482fa87620bcabe4f078b3a068c0aa4e77a49e381c73b91a89dd320e44188877101e086c07180df26f139de85b8e6f891e52ea1dcc7a90771397e05e90149c1b1e9c9f14e07817a40626e3c37f04f928ce3a9833a874f508c7c740cb809a4ffa05ec0cb00ca4cdc1d380bd1e290e9e0658065266e0e9c05e8a3324ad0e9e05e806501460e9c7898d5d88b201345274d0b831e030425d815a97f3010467649b78c3213da451cab1042a2b1243dc04501eb0ca407a43a7a0660e9c05e80cb00ca4cdc85943a78196019499b83a7017a493a1d3c06501960a7c250809702720e9c26c80bd266e4694503883311d613dc7ac8619258917861948220834f00fc022909e833f2e1ca4040bdab6628cc4db81a7033e02f485541a789164cac05e88a2833f40cc4db80bd033e56cc851419f97f2067c0658065053e4df20cfc9b7017a032c00d804b211239bc735819f056a0b342f090a709d6069c1d3896d10f517863518ac311e2251c8d790ac833f02f47358e6f21121364351845500ca032c9a980bf09d6428485393df158641dc47888e90342067c4a388d112da128404b947b04d619c43708485090217840049540998b13ac0d349b7a0660a7c4db4c4d9e924d0a4dbc9b7017a032c62684eb034e3ba416582cd0942025c09c8a68989b02f485b80bd17f24d0c46488ed21162b0c85d4bf9817a2da637f90bc959b397c72e836a94d339dc739836a936f02f4b2948a3a1461234850487b8272526a3e6c4d909ae440a278c4f10f9a2b0c30c91048f9b425cb5390928e3b581c04b41f5831e07d22e3c103148d12b60b38bf4811f158c04743cdadf253e205ec4a101790f160ad815502ba0e8a0e2c7c31f2502f6065829f265602f41e4845f078a0b2c16686ff012e0714a3d831d0e361cac783866f189a308410a8c3c878b1bfc05e83c90086032c032935309a6372c93543118f76584205ec6ff0196122c14f80972656117c05e82cb059a0714a3d8f19091a3c7a0e2c7650ed21c4c38f8a68817b032c245829f012e04c405e80650126006408d9033146601c41709353017e134c25784bb09d605c4188843b035e0f341e283db029a07121e2c43b0fe210640ac83c1078a173c2e3848d095a0d0c5b445c7a352010c0548cd5199e334c41b87f5268a1f321e6c6250abe0584b2383c502b10c4624580cb017a01949a984eb097612bc26980bf053e025c049801920664cac0218a3300e20b84188871d079a0f8c1e580a9107220cc4f988eb038a059c2e485110b8e1234a8f887b1eb25a8243dc48d2335171e02180a9106a2324418931b08aa46a479485c72b3a5284a6141c5808602a441b934510d205c41d5813d02c2) (q (ReplayFast.packedGroup 6 0x35460a782e1181e13740e48fc32a9a3d7a6a3c14f05c2303c26e81c918273c4c37dc0a31ced13761ad8359069e0d74534962f0df63a8c755895309ba389a37dc4db1d9e281c418931d0df6017478c4b3591d623a4419931d1669303e609883311d6303c7678d471f2613da6a3c4d909aa3e42607cf35068e281c41988eb106e21a441c8a1f181e3b3c0a782e10c3210b427c84f705d6071c0e5848b09b609b40b8811b00ea2b7406b80971c4d306e042807f00652b762768add2615304e503834695bb2b740624c0f86b6053c17083590df20b5a5a5c2a70cbe2d2a525d31d11d2051237dc31f0646512c0588eb10df5262626a95368e371244b5d46fb816205cc75d44a99c7a09dc77b42cf895616ca0a7cf0f059e3b3c0a784a889bb1354aa6960b0df63aba254cea7068e12a450384dd09b605cc418931d0162014ca4e835906ba04f40d58989009a262438d80830602304238dc72b0e362624025866f063a351c6098c1b1496303a6a3c72b0e362624025866f063a0c1c6a88d471a8a292e10a8ef69313292c183898b1312293a525ca4d1496293a26ec4a902e60d1c418931d293a58dc71e44a9868e3c6402e84dd0952399601b849127e112a62548e2889bb3c6402e834709b6281c418931d01620d1c78c8ebf00ba13742548a0710661dd44758e649d7f12347664e6589b63992254c4db140e20c4419931d11d612a40584eb38922534c55a44a9a89605c4759960b09513ace18f83231e3526be4d780a89d6305c40ad859d1e553996b058ec68bc301142f043cda63a23a4b05414f9d9e0b3c1ad8359069e0d740a78a69079a3a9a37dc48d0eea3aa21e6c173140e20c498e8edc829f3c3c76782cf1da6053c37d8eb102ce3b1c73293fd1d7e0f347604eb1940e20cc4758171063e0c8c0ad859d1d663abcaf28eb09d67136c0bc95151f651bee0b8831f0646396472e817902b6167474a414f829e0d1e1ac834f06ba0d6c534414f829e3aec1ac835d063e0c8c0a994a9068d053e503883311d60c7c1918167029e056c2ce86fb1d66136c1a184f6829f0294503883311d620c498e835906ba06cc0a78f370d5e13a4a0d8a07106623ac7d18eaf1d5253e47554fa3940e20c498e84db293a54547c14f379d663b76a4e8f189d673acc26c8f369da73c3c1678ecf063e0c8c75d80a50b2e056c0b886fb1da63c4c76e8e591d66281c26c883311d63cde4db8eb49dbb0d641ad834f06ba29a426d8a072c6e20c498e80b100a635747184ed39e32123476e848d293a20fc98e88331da53b767668e589da723a450395710c323a82732c35d069e034c09d943f1c513956a56883089bb0c7c191817102e605e475f8e651ed512a618f83231d8e39947d9432186420c7425442cf9d9e3c3c76e84dd08b2028c72a8f3709223a047c484eb059e3e0c26685912b8614a4a4184cb0c6a19743cd86a1140e3e8c7c542cf9d0200dc30a8ab5106a20dc5b88869268a3f3c7c58e071f220b3c76988571f293b4e18f857b0b063b4c7604fcf863e0c8c588851102464ca407b85af02e203842bd815b1d813e8e1a486c49cab39547fa8e81140e048ca31883700a621a47e78f91059e4c2c0b88fa303853f3e70386ff1f15395605e8e211c7a135477486191ca9137678780bd1f863f3c26e8ff5ad763cda26ec4dd1d013f3e7e18e371cfa52ec7af4fc3970638dc2488f5e9707124c5c144dd9e6e137478c4fa38c323e527c9c6191e693b767878f3706b60d641a7835d14d23b7455a4f37817a38c2774c03f137520462ce88109cef01946ae4e6782e239962ce815a9cc71be43f64e618b2e0d1a723c34929010026004800f2a81388e31285788793124c1e44e1f8a2211d2703ce1f1c0e017c85a8e2309b21a8c5039515107220cc4f988eb09ea26dc24592db083f1334294841f2905388e26c8a07106623ac4db8f5925c1107e20f956c9c3f017c05e903900be438c703805f140e20e44f980390d46387c965823525a5387eae186350d81383697a860b25dd381e703805f1c1a136405e8fcf140e20cc47589b72085383670384d900be383486a8a07106623ac4db92b29c1b02f42498e472169381e02f925a9b475acc47449ef970e167a4e6cfd512df556c7e0482f891a0f223e9c6a31e6d1c1e25d85d08c6f313485e44bd817a406a1dbc5231399029e4c294d680bf017c05390b6823f17fc2a48602823b068c06340ef89162efa053c05f014e381a06fc4bd0c3a150c4f740a7814e017c73791a8814f017c70380df00be03bc053811d0cca493a08ec48b249e013c2668472814f029c09180ef00be037c5038839106a27cc5b8811d023e0edc31a8665256a383495e43b7891600dc9278295009e11d428880fd064a08f415292452bde368a08fc05f24d5047624580df00be290c92740efa976029e8d4805f814e03bc24680df09be02f408f8fc3105e1bfc7eb86a3008e02f47118e1f052a123426f84572afa23ac47888e911e6249c45b87cb128e2424435846308ca147c28b86350c6e017c33886751fb6186408e82a50b3e3f2a08ec0bd1c46387c5cc823d25520c943838fcb084e1ea40e381cb076e202c201811d024a1e1c5db4707817a3884712870712de3f049ef8fd509d61f4ca37958492df1c1c5d9904080bf234435184df08ae017a417c0bd2c963f4a08fc0ef091a) (ReplayFast.packedGroup 6 0x302c60285ab18010e4603680be84bb333c66985ab1999096612e825886cb0e44ad3808706c94d5e09a9356a84f04d4a4d541f8de60b5a9ffc6b709954fc65d58e5e838721ac0e153e38f4e2c329efc09f263a2284058857b2a794c7e98f944aa7ab1a442bc53cf891e54d48d053a3807a509c55a452f8a5e2ad212cc259006541ae3c987ea9e1b190440d429d8c1254ea146c13527460a741468f0d033a065cb3f96e712d93c369d18135019e5b840fe906b087e0244786896c8447006401084051756025210ec03b00ed001e1118007043918c6318820a9bab37541d68deca7531c54391866ea73f042c2f681aea6cf06046c2519788b25294a2e4845a93a21148d046af8d5e13a4a0d40e585b6039243ad41f10ea55ba0cfc19f2ba1397602b919696b72d6c72e533381c2011c9b395c4a397040c99947dd826a1f7275dc52b2905397e04b809300d251ea6d6c4592946519a6d5c4b523950b4e169930a9b53085475d4d55870a59026a9c107030a397c3b844398812077c0d9443587fa4e0a19ec439067a10d26a7cd531b76179c6d54d4d9a9a36a46a785e71b6535366d68d4d0bb635526d6c5dd0bbe36b29cecac3108a512a99dd44b108a3d62954c03b04ee4cea7d1c7fb1f450a1e14392a8a2c70a2c8b14a3f8c2a28fa4edc4e713b50c86027832081cb0ffc072538d833a5bca102c62d04093b462758ed09dc3053c7704fa188da3e82059c4e101652f763ae958c808b01145ee5081808a42029bac4e926e9097e134825ea6fb5a94ae65379803251ca9b9c7930995146628c9308843f09dc01b94e5043e20d40069436a69310fc0fe5337809a199414d8475047a12fc53e43cd89aa0f344ff532b8cca274a5f1c52917c54ca60219446a48f17749235319896617ea983c0c32a0e4f9a952c4572dad4a26a9d8839106614444f988eb2a7d28ee032942b019228ea8f0c11b165547462509662a39f00ec13b807aa39b09dcaa551cb8d6e519a8e4c8eb0b4e57428d7c03727e1466e4f99632a32f135424894cca30f10b492551378d4608d288ac4e7292d425e8c3930725c11ae635c87eea12b15f4848c51b2a7542269a48a06a0a745d49448181226d410eb5a823ea06f1bcc20a87eca0131d3c9ce866e9feb006401080929f9f008c00d80929f67281c3d3969085eb0bd45b64fa38fe61fe46f64f9385e60e2c6a44f91a1aa0174833481b8086206c2334f8da95e4ce27c5c40506113e260c0952310ea52727b7d3d3290e245400093ce9e874e7c5034f3780723e32796c1c901a93cae72e86a1083d3bde066805e9ddb05bca864ee780ca556a76ed55b03462044036840d01893b6e0c9952a9da7068c2ff4857940e20e441b89f3268a4eb4255885686930d245034ecf80ca5a12763c17329393b060808ebfabb2568275dc8012d593ac619694d505013a9e3b0862727193a8e62d8c5e9cc31ac43194e5d88b21334a734e4da682211427c4e49a6a6104c0604e3d8096515404a466b8cd6013c11f4e2b809608fc1c282971eba5aa2713c6170e5135460a78f629a8f5384b244bff88162fb6202879897af053c23684991e262dd60278295064111b623684a989523c4a5afc4931c411cb62ce831f06461cb2254c4a9068e2e0c02195a31e3124e613b9350895324e400a8035009612a41a38ad19d4e2dd48f144fb82be3982254c14f019212a4568813509425a0c735814f063a30f45f6832901e639e427d816317fd2b460a780c909522b445af8ec095a302a441988eb029e50b46a3848d15a2134c7c48bd71f292b46a168ad102e24c1c7c44d47829e50b46a38ad102e24c1c7954d4789a6372a5afc48d2b4524e60a78b5f12723a9a685c3732c5113ee22a84fb1cd63a3472e80490b0654843098ea09827118407d4c0f826a12842b84b5f96be2dd62468f1896bf0d6c1ac834f06ba4ea4534499d817a07224b3c49b148511b62368f2d099e19749f0446d88da3a9c1a38f2d009e013401a8e3100aa3bb437f8f0f04ee26742488f188e5b064c0ad4073801a01ca236c46d009a38c2395c31f0646063c0ae815289bb09dc4b3446d9e5a11b41a344a9863e0c8c685446d89ba2d7c588849b08da0d3c026835b009e0a8c01a80a9106623ac00a814f0e561cb437c84a88e5b053c31096ed033617f437989532afa3e42395c72b06b61cb41ae85470a9a5bb434f86ef0d092d7e26e8491009e00540a78f431dee09dc32e8b112b8614447c184ef1f1227ee4b396ec89bb00540a780cd298213742488f890cba2c44ae185111f0613be303958e89bb053c00a80cd29824c6401a84a9917a372a0a7cc0f095213740a782e103923dbc37d8e4d1dce0d1c7948f8a8953053c1708c0f09ba072460983472c5e053c1708347181e13740e484a909f2553427a84ef0c0a135c6a88edb1c7a3e244fd8ad51f061e6c2c88b5e8953122c0a782e101b612a41a384dd063e35446a38edb1dee3d647c48811177e19947608f830c0218542c18b749a8f12a426a895309ee38b47158615177e3922254c34709ba028ca728839106627cc4758d471aa2389c24584a909aa254c27b8e2b0c2a3d647248e4b0b22107c2758e778d42540a254c14f1a8e08341a394e51072287c76d84a905d610b47ca4e27829e0b846a380db069e08341ad82a3068e539441988eb181e553425482ad183d)))) (q (q (ReplayFast.packedGroup 6 0x17341c385630aca148c294854f2876557402883d1077e0c742e784af096e12c425a85f90f32186c0ac8157005a3c4420481b32c7638acad3811103923db47b28f611db2183c62c461b809602341e880eb0c361b5ea1f937c8c3712c425b807f809601fca17450997322264063939680a302341e883d307aa5a540288d9109a2157c2e740518c36288c18e8387011a0f541df83d307a20144a1d86d70a125a54b408157081259fc2fc81b3144f02f42274a23811a0f4c1e88bf5011a0f541e880512876186c18e83872d025a541e986d70a12288c1878977080e113a511c4092cfe17e40d7497781ae01f4063461b811a0f541e8831d07a60144a1d86d70a12186a4b9c899067123de14d889997324c8a284c1f103da075c21e812d0a12132236bc051287602341ea83d107a6528c0f881ed03ae10f428493a509931d943b58c171f7a1324604461bad2a5a0430d84090d01186e1c386ff0c351a0647b862480a31bfc1c3835f00a207b422744c9980a1ffc60543b78962130c36c4051811a0f441af84c900a2522437c808d07a60f44aae8d91070e113c0eb83d50c360ce438c87150e9a1fb42848547076d19ae03680c08a135a0460c96930bfd0ede2fe8c0b1802525c6024051870e0d7c04683d507a2113c0eb86f907a6186c26483672d020efc08d8325063a006400a8017006a006c00e815301820144198866b00960b6413586710d1a1a0436b854f076e144429887250a121fb42fd8c17113225cc48d90da92e7246c7ea90f121ce441430993ce9237281c42580fc9133464c87c92bf270e4cca36bcd9104ba301c81a92ab1a8e4ad2028c38706be113caae813500a11326264808504625574028cb1100a11326264828b2ab91326147869d011a0f4426483d31b2211d413686d724a11f7e2498ea48daf42e4021926724ba57c480d461b83e2113a264c08d06be186c0f684c88c370c2c1c3844e89930f541e981f128510e8e25b84b104b10e6e26484c304b10a463b7891b0c350236148808d070e4d6a014ca35005200ca176ca23144a00ca0bec4b92c1102364ef808c81d3019405f408d811a517478d840928760e8c25f838717e252641cd94c301d233fc6538d391a4234dc69685df297225ca074d4c307360234a2e8f1b081250ec1d184bf02fa03a46838977295e0bb469840e9897e0234a2e94c301d205f639a87411a4503a6148844d097e0e8ca1d8f1b07e21024046945d17e20e6ca56838729321b5ca61817d03da2fec0748c0912e630320becd1f1a6233f46998d350e821dbc4ab88990fbe1b7c697868f194a34c465d817d1a6925de6a18c571a6625cc69f47e1944e28ba36bccdb193633646748ce719c2337c3a085df0fea1f844b9897719ca240436b855919b90e6e1488c1c82fb1e0c18b875d04960dfc17f895705b622649c587e102fa0e6a4b9c7f912e52fc6046945d05222fc2a61c3870e9a2d925f8cbf117e952ee6698ccd19aa331c6688cb10e7a1fcc072895705fd52e639b873d1a7d4f1e9e394b786fe092c14054978b56525ca57c7ff0fea3502a4bc0e92601354e922903109224a7262bcd33195a177c6a14c03a7ca0a02046cf1b08120a441d1808d098a300a046cf1b08120a441d1808d0966300e601815698ab0a6c788408d85220234601c1e3089902361488c1d1e361024a1d8291011a03a45f8c1ed089903a66028bf10bbe3032046c08d07463c6c204815702a60e1c5b287570e9a12fc07485a106c60c74b038d8f13be5434148844d03da301c6048c0518161ffc96249738ede25ccb18408d9e360e1c5b287570e9a1cc4b0389df027a50ec1488557011a1b64115844d08120fc40db81f103da32bc6048c0518062fc46058bf30ffe0dfc6a9408d87463c6c204855702ae0e1c5b2874d0b2e277ca1d8291097e023462a813a811b0e1c5b28757011a0abca4b4c55881207c40f68c01180a302c1578c54983b07c42264707895e1c1a043c0870d3d306625784b30bfd305e60c8c57183a176c60b4c578bba177c62b4f1b870e3c6aa56c387080e3c6e78d93a4a9531c5c10554a783ae10240d754a3870e04eaa1bc7a919a531562fe8caf19a216aca1b4bf78ff2350a389cd311a660bb63f98d3485232fdc17084bf070e0c74b038b65041a1c4c398874d18aa04ec21f81ed025e0a4412382ed19a2565c658549b8ffe492a62ac4a118a92fde5fb945d83c605925fbcc55070e526ca2e42ed841a0b841768bf6a9370e1c5b287570e26581c1d1831d087e075c0f18291060a525e0a98f112c0d5226103823ea90f12c426085caa8e707b4044813aa8c30e1ca2ec4a1027531561c38c5516c9371e125959697ef2fcc6008bf71812092c6e3837f0e6e5652a2ac765287f1da434f4c558e260c1418783a3070e0c74b038c5517e9317e2f395ac98ab078c09d82930096397c7fa84091c2d306662f8c550bce3062960c37f020e179c523494da582253492452c18f561ea49605387a70e413aa1dc76708164e9270cc7f90ffe3862a1bc7ff260148c6203876904ce4e92695cd2b03553c6e3898b649c2f05bc78d81649c2b1fcc6bc4d0799fa340c3fc8d069c17385c70a87f51c1534ae91881529a4f1eb46694caf995e34ac69385e71a6934ae2ef85dd1a5532be6528ca30bb632ba165c06d059602fa1d1c387080a2d9438a83a2a853) (q (ReplayFast.packedGroup 6 0xdc53186350f4e570c78040ff8f0a11b407f94e5107227cca4086350cd608a439383590fda570c189c46d29ca20cc47595d1107227cc02086a314c6053c1ad8359069e0d741898fbb0f52200c3fa8ac90886564c624431388da59b479a40ff8fc21e1423683131c42396470e8e810fa600ecab289531a8e027c22b95f1092218fc31c88eb049a09e410894eb29da249cb6a8013058603fcb6487810a0a2eda44fc5a72549221673e8bd71de51f860a790330cd51e161148f308bd3182c2f4476f9c32382a1fcc03707f202a238cc54f08e11c5e1268eb085ff1ccca5b87f31106258c17f45e5857e139c7c643f995b22faa05ac6d30fe62d72004c4d90d4624d44728fa7127e041498e82bf13b64d0405a82e92c260fe400485e52c5a1e14ae7470d8c4e24a4485864a8e0f109417446d780ba138415f8f8c8cd708a438086bb0ccf11b478f461b884a10b476a450b939612a63fd89c28877267437d8f62845308a478f835b06b20d3c1ae8a691c622ad441988eb12a63c62114c22905360c842548f1e84531be437e82291e3e0d1c156814f0876028c03280c9132a293a21dca07106623ac21d8eb51d5613546c184f71d52184c3ba8eae8877136c27b8f191b063c4c79a86130eea3c9a11cc839103627cc28896d90d8d08a60268035068e3c7c78981c915a103962fa8417022a1fbc3928546811b1004080938a8103199c8cb407f8c26185c8e1407da9221dca028c135011a0f441e98bf5070e023430d807f00a208e411480e50eae0f441e983d500fa020404281b114163c920d8c45b08b212c42e7853081030efc3ab83d3063a142c075866b06c61024a0b81570a62168432c407f870e023430d80e5010201441e983d500fe10e4044856f0cd6102421d86d70b9a1f840d892768daf01f406b89771d9e12e42a3850d1e4919ae187844e8c3701441c3937084671e6458e40e580a208cc07245638cbe1c02284c7f319d11326a5c87331a49131e65f87f3198104ee4ab825881cb020404683d107a60efc1ea83ab070e2fd418781f11962331c6698cd1089e102c66a87f301ca04ea21cc40705ee113a17ec40705f2113a12cc37f0ee504ee4ab82fc81031a44028c0510aca0144aae808d07a20e1c0408443087604ec08882930ac650fc9d24081811a0f441e9808117e904460258110810302341e881ed00a2569caae838702760204a44855f0a9e144408d862f064a0e6ca1d85fd07a632bc85d4231a1f6436432090a480a3014403fc08d07a60f445fa4051870e07b409d805100fe02341e883d307aa10e42b582310ab2113c204840b0bfa353412c4439870e07b4ad3808d061e0f441e983bf07aa0eac9ca94ba8747036c4ce80d6873700fc48d43918812101c074429192b21dca144c95f12b2246444f864b0e1a1482118c74d0eca02341e88387063a10ec4b693a5074608c212cc25d199e334c66a87f5260108c61c388f7067101462b680510942023422194a280a30e1ca3985570ad201fc04683d307aa50a4028943b28c2075c21e85fd182e3ed49d24051870e0d7c227808d07aa0f4c1e8807f0ad2155c0eb813500a250a412c828904620e441688700851313a43804259870e02341e983d100fe15a42ab83d528520d7c0eb8135036e0d9c33582310baa17f42fd87950b321fb418e825906625b1212cc3390e6230dc61a8c310ffe0a42118c35f09160e1c08d8231182e1fbc442871506720a2c34186f317324d92118d04f21f24ba48ad803729d9021626384c1006501fe1cd85970b22529c260808d07aa0f4c03f855f051208c4383856b099215a4042869f2462096412fc065018d09661c3808d07a201fc0f885690ad60f541e9855f04620a241cd84c10992021438385970b22529c34f92310a120ce43988595265a1554abb807104be020412c824706be113c170871684b31da41e8825884bf0e1c04683d100fe07c42b4856b07aa0f4c2af823105120e6c26084c9010a165c2c894a70d3e1da42ca932d0aaa097c12cd3a50876186a042c387010a0a6c12c8c1b29520ce21cdc23100fe07c404683d3077e0e1c1cd81570c3a10e21cdc07f0c3a02341ea807f0abe0f4c2e883d1046255dc03894a70ad215ac2aa86d705c210ec14f869f061e1da4a7b839b274a1cc41238717986e30d461c87f30e2e369c6d08d4f1b6a118496247178ede4f244ab8d451abe358c6b0936f18bd1b5e03f94a7046202341ea83d303e2157c38383870dae113c0328407018d1b5e03f81f1011a0f4411880d7294e12c41ea83d30abe0a241c385690ad6155447b844f06720d7c20587190e2e03ac1058c1b0c37035c61a8c11185e30e460f92c1185910e62048a27087113262cb859301d50e8e040948906710e6e1c3856912e50a2625b84c70ba108c603f81f12945089e34f867f0e0101fe028808d07a60efc1ea8387063a1734aae807f0276148c2b285630a9e07b40eb843d104e03ac144822704624c54264836707360e8c3198f4a851310f41e983d505121326a1d93a50bfa1322144c3d11732110c103828924621a7a144c9c90e0101fe04683d307aa1734aae83d1009601fc088c289291101fe04683d307aa0c74a1d807f03da075c21e812d2dc2132203fc08d07a60f542e6955d00960f4429185650ac6044426384c10b2e1654075807f0dad044604683d307aa) (ReplayFast.packedGroup 6 0xf641eb83c1075633a463c86990d361a446758cb719f231f43a1873f1bb931f61b9824d00ea3ac410a8cfe98f31a2c6804c71912e0f04187840b14de0f5c6384771861e102c537889707ae0f046748771206e1fb43768c710eba0e046758d01193e348c66c4b2984aa0232537c1ed26691dc644b83c1061e102c674877106ea0e0464447718e46225c1eb83c107560c3c2058ce90ee207cc2278353071635146758c711a02327c65b824d0e720c543ae8773132e255c10a808d19fe336436889178de61c023b8c89707ae0f04187840b122e113c1c58a6f18e2327c0dd8770922f225c1e083d707b20c3c20c8b2919fa09b43ca81570ef60eac6828c710ffe48fc48b82eb0b4e22344198859140e4d648434b29836e1dc644b83d907ae0f041d5830f081633a464f8a6f19d634146388cb70e721ffc080923f0ee223044b08277274129be44b83d7078233f244bc30f081633a4abd84491342225c40f81f303da076c1a9836d14be347c3c58d2514de340c64f8cfd0ec233ac6828c71196e0c5439c87ff049a1dc44ab808d283e3362537cd251a3e1e2c3c987950e2a1c94187840b19d2225c40f8a6f2af607b40ed844906da0d540f989a1165231e4a0986f11a0e353a63cc7e50ec21c0435d86d1197a32ac69b8cf518fa093410a86270e86357c492864696533494187840b112e33a4537844906a6347c3ca87930f161c5440f957b03da076c1b6835503e6268420c8d5d282634c452f8b2909d61c0416e86d1194a31a463c8c7f18de08541d88996994b0c5c3b08ca5195a0ff40808cb32716255c3b995010e6a33c2659c24d04aa32ca6afc1012bb132963b08cdf194a33bc12a808d12ae5402594c761099606c44e78b29049a2822594cb290202576426495a09abb1e2c3c987950e2a1c943788d070fca353e26585471a7706c42b94d25861e102c67489a1103e55ec0f9844914be0d4c68f87231a8a34043c58cf31a7634949258d2f0ffe34f26a2c6ed0d0934e62658d318daa1c02692c3b11a79348e12a8d22951b2a343b94d23862a54044ab808d19b12f0e0468bc29a4301249db4d1f8816398c18782ae9a0f1b541574cad995a551ca4d4ce987060f442244ce1899e11c266dc3f504960ddca2944118f4e184c2084cd58af215c43bb8eca999f185c7f54cc78216529a326c4232c35192632487030c99303615f9256980f30346034cc18d3615e2653c76b2dcd317e309919b27650e9e15383a6954f136cb454411954e5a2a1d4c411075131662948fae98af1904a5094250d8d3126a8f94e49887135c306968a832b0654a714c2f9e963ee42918310983f4704ae14c1b8c1a45f2608ce111c2620046f749d78756275c6c54c0d981a36643f98d96981b1fec3fb8db8980f36f46cd88011b751abea5286ae980b0e0c1c582408f7f15ac04a47b98f721efc58e4c018afa1e9ca1c410584ee00ec0824bfb89aa1244a5e4bf984aa1b7c4994bf19152258ca8048b387fa0e640c288651165083e12582e304f906e63ae820f2716255c0dc420f84e6083c21b48cb819a27040c78021017d16b646588c9268a23b49af85ac97af15f45114bcf8c0e15f4a5f4bb78b3a0552146c49d0c420a32597c6070afa2cba5cac511179d2dd6a408935127e4c7457e9341000202a25afc6072bd12ba6248940a95b3136c249955895a30e2c566c25b05452b2605c93cc94d3199424d860094bb2e5427b48e589b257a22c2c48f0b0920f627282bf0faa1b9a082c0552a9220f49a04009857e24d449f89f30012239408288f113b60ba43fe95d0945f127c5df4887abe653ac27a94ed04e209e4474931d016210040808886944f54bc0604a23813e5a6248bc3810e66245a505c40b126d25de4bb80da93df1cdc27e82c892e71cfc1d9832c92db0e243a6967128b125ae2cd85f892370f849cd48f78b7e1892442c103025521261e9967c86cb0d9410688c0874307a40b7422d8e9a527a112c14d074104260f083652b4e08941168108822f1d341c483388227045c08947e1879e2122096c4d92cad0246048806900ce3a6a048c09101260a3c096466b8cd6199a3c2c48f2b7519ae78f8f0f029e126473943238a22274a18fce73017a40cc18f8323029e3b84756803f015220c498e866b1f363deca23949d1cce3b0a335d31d13ee512c7618053014a3572282c31f06461674ad242298526033c9ab41df83be030207fc66b01fe1bfc7d04221806e298a07fc66b01fe088478f80bd1e32124471842218cd603fc3c283590e4e08a43f685051e3e3c6479a845704423c9c26c814f0d4602f41ad8359069e0d7427d861f0fc256f474a8acd0b12183405096b08fc338847168e4b17f238a230fc4eb0c3e066c57445058cd61e1407f80bd16ea14143f0888509323a023f0c66b16ea1e1407f8505052a1f8435180bd063a137c44284991d0a38847e1803d188618d411e8ea105e22974b448e951cf227bcb5348859ec63f0c73e95bd1c6d1f8606685059c0e3b82189c96b156903fe78f866b0fc203fc23687850a0a0c4ca40893f13e62bf447894e52afa2d7c73e431381fe1e1423686a3029e19ac114872706b20c7c18e87ed0a0a190473e8f730082298c189879b0f5259847a7450588da053c1ad8359069e0d74442849914d103fe3f0878508da1a8c33580ff16ea3c2c7168e6b296a))) (q (ReplayFast.packedGroup 6 0x2e82177c38b06164e52112c3d507060be46a441b9880e0bdc0f68b1883572be44008af4829b16742758ed282571cdc3b940d19b4a034418296191a39042620382f3089d034662981e71a39026e7018de906f604246e9809b12be4f940688da5029a0eac0958e05075e34746ec83372d46581c38a8d73041a083ca3b8dc2829b369470181091ba637a46ff880524960f7468e412ba9e23472068cda5035605346b98dff1bd2324c0df8e030212374c04d896311862584555895f27ca20141bd82ef083604ac0808d59037237641d78e050da603420dcc2251a3904ae1bd812b1e6606e2177c437247e0fd46e182ef18a503461d5837b05c2106c4278dc318a626046ec83171a3a0acc10680d1037204aa068c34b02020a046ac80710172073c06841ab9bfe37a464981bf1c0604246e9809b12c6230c402837b08660fcc6ec8da5078e492a0a6c1091ba605341158da4829b04246e983851bfe37a464981bf1c06026c4b188c312c22aac402837b029a0eac19a87590af10536219833d06820fd4170812b1b8601c4566409b9bd237fc402809a8213380c6ff8de9100a554c6f48dff1a3a258c4618e03074a324c084880506f606ac3b8930d067a10c44908dc31ab206dc1f88dd9021605320d5ce0306f61ce40848959271e0cb4106896311860e946498325100a0b840d581b718a60d946b983031c023694228c6d1055906aea7a84331ab20fc41fa83f3039a042c6e18dd9029b05340d580b918a50e96084880506f6554c0df8963118653d42198d5907e634746ec82251b490426402837b17022dfc1d583b3075a369468e8e051bb226043c883a51b863564aa9896311864c3417082e318a635cc3698109192603cc6fc85c508a1103e0a6840f0fc108961e58224909f0dfc17082e31b4a314c6f483d107065264700873519d211341f88405081206dc0f68dd91ab2324c18b810117ba2a323b8c3f508610c0e6e98e03109e0c0c3b8484f87561dc6701891d1ba50c0e6d48e05042a0dfc1d68d1d1bb236944c08dc3041e220c4b18303100a37fc378c5c115ed17ce1bb8627049a08543a1832d112a226c9c4891927ca250433d8647041e1a8c26f8f5b1fce1b0a2f7c5290b99128e24e8a7c85bf5584503425783ce076c657418983e655ea078c5f300e2102c2b887950fda1bb481b8a0b0baa17bc2f881f3036e128c3b88317061e29bc44b83d907ae0eac67486f105be335c66f8c6d1936339c5098a0f19c633741b9810107fa1e0c459878f027e03c4427885d26de4e2c0c4854104a2095cb2f932485bf102c2b887950fda1bb42f881f309461dc41878a6f112e0f641eb83ab19d222ac6548cf31a7a34bc63d83730f060b7c63348ab8ee20fec44b83d70ae2282c2f7840b0f2a1fb437686f10be207cc0db84a3062e0c3c53783d9075633a412a88ab13d631fc63a810718d221b4456843498d30c3c2058a6f112e0f5c6748c6f0ae2282c2f785f103e60dc464e8c6893d727ac6778c8906fa32d464ec69d11f932265948c67909e1e3a4f5c10106e63222455cca318ce32740818d0a8be7225c2f884410ae21e5425190370be60c3c06a46f18ec21d8c69446d58ec60d3448285408ae315c49e58bf08ae30c3c44b85f1094611042b880d50be7102c3b380ff18f21bc4afd45718be2102c44b830f19d20f5c1ec8771094622ac0f98a6f08160f642208c9f0ece03fc7ae83d7165615c436a82ac8ae32cac2e785710be61be415645f388161fb4380872527fa14c22b8c4a1081615e42b8869b173a27aca7994130f2617cc2654c9f8ece03fc38a87ef0fda1bc437c901d113a31f2644cb29109e04aa63ecbab0942551263cd45f018d31c603a88c08e2f085403a871685bf0fec16f4bf1861e102c674889707ae0f643b884a30be222ac81b879318f122ae0f9830f081629bc45587ed0e2a06c4599c9cf143229d60798a2891571b6c37686f31156273c4f0c0f3143122ae5028a39139e286450a8a290ec209541b981b11abe1d544988933146917de5048a19042a28d22f8c40b061e113c1a984a301b6035c2f8941305ae3b3a2f8c6f315b9128e18781db01ae17dc37681db08160c3c22788ab071e0e2c1b683550ee229bc44b83d7078233a43b380b709461fbc2f885f50e0a29d44f086f30dda0c5c4f58a39145a273c50a8cb31432040c1fd8bf094eb102c1878ce9112e0f041eb8a6f03b6113c1aa838b0bee02dc25187ef0be222ac1c78a75147a27aa53ac0b708160c3c0ed844f0ece278636a80db203a0e2c1a980ff2a5123063a182151d61128e37886e90f2a1f9425181ae8bef076c205830f089e0e3c537889707b20f5ca0987ed2ad617dc2f885f50e2a34ea3b8cc710ee2076c205830f089e22ac1c5835514de225c1ec83d707820eac67488c10f2a1e4c4f081b3035e02dc05d84a382b22ccc00c802d0daa036c15684a3012927863b8889707ae0f043f28a1d0bed23063f787ed0be217b42fa88c1191227844f586d514ea265a460c8c119d525fe4ac950091831bb42ea8d051a0233f465b8cfb0ffe25fc460847d042a33e43498cfe98e3102c187877103b6113c1c7889707ae0f0468145f78f261e540ed840b061e113c45594130bee34e23b8c89707ae0f043b88c711a0531e618786f328261c0436a946b05b12ca63b08b2898e331c4187840b112e) (q (ReplayFast.packedGroup 6 0x2e92555c28b04da1f2416a86ff141611644cf842523ea0ca458b88050ff62c3c58f86210df2256a16aca0b0dfe1d9422c82d5063a1ee463a924085ab1d1c3b2828b04da1bfc35d8a0b08b21f2416a8567094232cc3dc8b1d15061e2c2128acd065247d216ac28b04da1f2450586ff0eca327422c801d004a0b542b5809515562a0c3dc8ac79e7638dc13b8ef2955711642129285204647d4248832916052a0e940903104ee47fa3e4c031003a197c12042d58e8e1d94145826d0dfe1aec5058459003a009465987b9163a1f243c58acd15062cb416a83ad012a4a0409a8aaa95071ff466c42d588b22dac59683ad1aa50a2e505828b15060b545638cef0aba1a6c6758a9699df33c46778cf38d362a3a678c765063a1ee4a2c865f0d361b4c4b64cef8d3633ba64ec4591ebe1ee464e4cef94fe33ac54b856b01e62752675c7fd29f62aa2563ca83051653ec56382d515060a2c35d8a0b08ba1be43698e0915960dec3fd8bd517be1cd431395830c892b1e3678a8285ab2a0c14582d514162a1c34d94fb16b21aec5b087f90d9e1a743478b4d16a22d045aa87350c4e191448f890b271225645634ca3870259da563c7350ee60cfc1c095d513ca11f42aa8b4895070a2c16a86bb14162a0c563869b0df21a5434e868f17fe319c6518b59016a2d445ae85e52c721cec31387ff14b617543228b4d123e17ac9b78b4908fa041c2a04ca394162a0c34d8ac7194632dc671cbe50fee2f82651c6ff05162a0c37c8ca2993b1164941842525392a0e14582d50d76282c22e8a87154a31b464e88030dea2a5c54f86f90d321a44ab5963915162a6c52485d50bd61cec3138a930c8a11f4083891f26de1502145c2d50dfe282c22c802509720a2c5438a7b15062a9464e8803152e1be4ab58cde95070a2c5414cdf818e30323e4c765098612c422e802b09721e4455c87c8816b2d6405a8b60996f20043fd86d317d12ca69b795ac85170b54505828b16522b7c65b869b035532de5058cb715f61d9c07f87b8996f1fec34d8af496530a2c16a8a0b08b232dc6718cdf0eca2ca2671c4590ece2ca266fc45919ba2d8407f86f90d1e1ee45aa86df1ee1337666c87fb0da62b2a66cc6d315a5335e20b932e996f0b5437f8a0b08b2009425c86f90d36303406385e5196a2f8440287fb178255ac5f44cb5941632b440087f72ad62f922f2ca0b16ba2d643f987ff16c255ac5a6428b85aa1bfc505828b0bc930368948c0d2469179622c82a90d362b1c55b8acb1aaa1fec5698a5f15662174920428b85aa1bfc505828b0bc931d6212923495a3267c9408aab885a46ea4cfc425084e46ca145c29905160a6c07f86d3133e03544ca499f88b2009425c80c726a6036c78a8a028bcb0a64145829b08b2009425c80ff0d3a1a6c5ff8d5306ca4d4c06d80250972031c22c93ed140628842128f3e86cb035463a434b938e20044e142d58dfe282c22c834b07160d9456382d508923524226840b080a32a434e869b18de0aa414d822b01aa354c4e3899f0762266a16ac6ff08b248d4555802f06960d9456383c109820f5c0ac82a707161bfc22c8f1322de32d421e85e504b60b54568942b16d9179622c924d195244a402e86f90bca495a65ac38b08b2009425c91a5089e04242048a05018e05cc8944ac78d2a0eda1b2c34b07161bfc1b2844908b22aac59443658dfe009425c84070816102406384590df21b4c3478ac715a62ab436f8364996711b47b14b299e261ee21a5c34b15071b4c53b434b8dfe282c22e8aa50df20d2c55087f30ffe2aa454b840b0fda55ac3cb8a4915060c5c659835306da0e341c1868513aa29fc54f950112ae2ca416b8a7a99674e540f58a0886971bfc37c84c3096211643458691071e2a7c36c8cb3089235244d0834b14f62aa436f928a99670f5c5044caf83d2270a656c80110062ef2655c9f9100227924bfc90b12fd32a601284b926a6076c0634ca595f22bec3f98af4994710545b6434b953e116401284b9080e102c2048a7b155205f406386df0695327e1a9935a993b2a943fb8aa899371d9c3c58b1c92e70dbc4b94c89898612e4177838b05fa1bda63dc1e707d931d64e389c31002268a637cb7716f61fcc5c041ab83562b7a636cc691549319e6338bda98d32a1c4008aa098cf2f644008b5497ff2d045bb880116f52f7601b8491156a20cc059407f80fe4ad430c91c49743130c260838f17fe112a56cc45915b240d25bfc9c703d22f0256cc459256a12449554acd961e1ff458f4aab88b23c52509c07513f9283e22c91a494174994860845924b2360c93749eb803a0094a2b441b8982106a4c0d3e90cf1248651c847d1459230e3a982409167009425c82f1060e4d4a455c7590675225ea3a8b4490bb2adc1d68ab090ab130c25c876906c60d9c3b38a78909f00f4af9827304f600f456c846308ca017426d8953102e351ca7588e911da1d844a082bb263a23444c28d8712624dac9824771811a21e413e421b8022086a357c4e10f650e4e0978392886f13ac051859b27fd0206267808088670d5442a443182e2253a20dc02f02aa0f2c0ad43f589ae5a9a1f8d5890b650e9643e944886cb4a2c1a5cc0d228d0d063b2856e867b1abc2678472866b179415f8001269d0c0e98f8a0684a7249c48786130f4e3be49d6424f84a6093c40942f38f16) (ReplayFast.packedGroup 6 0x941c782fd09724d4c34d868b0d2202d422c8031003a11349ca817d181a4dfc55642ff83be0e3c17e868b016a0c3c9ca817d0e01077e17f80b503be0c1415780310d22007434d937e85ff26540f38a0c83bf282c1e181df05fe28320efc3c314160ff465481df080e2b2c56087f90cb61bcc56943fd87860ff43bbc30f1329196e3fc87ff15a64cbc56743fd878606dc05a8a0b159626540ed81ed03e6035452689d9158201c41c081010ff21ffc5468ad3159e1cc49e043c387860c1405a82ae8787282c1eb82d507ae0f641b2ca41147a1ffc51842ff87ae0f6c0f58acb159e0b763ff8ac0851717b44f340b58dfe1be416e82d905ba283c3bb83650df202d414586ff141611646068ad715f22bd418a83710e721fcc3ff8afb15d6102c3f694130bd655ac3cb8ae714a22b6c08383fd05fe25b422742ff8eba11741a9868515e609349e142dd85ba1ddc1b280b5051609b437f8a0b08ba007422d802505fe0f0420283c3076e1a4c32d8a8917da077c227838d012a036c5fa42ff941e0b743bb83650df202d437f8ac905fe101c41d82fc85ff0b7405a8777098612c437f80ff0df20d945078ac914160a2c5f889a10db20f5c13680250972031c9a9956b01b601c42fb8a41147a285417f8a449343130c260845b004a12e44d0844f06ae0d4c32782d70f3255ac0634bf18df209b400e802509722fb4205939506a60e3416b93530be20edc349809501b52b265058ac903be2fb65f68bf1178a1fcc5e04bf18ff21ffc5f44bed97c22f943fa8bbc83bf009425c81f303bd2b2665484c100560094a0994c117e231ea507c2dd0eee02d4145826d07a20e0c3249371076d25b622c82d9181a2be457a89990ffe07cc57542dd8eee0d9437c80b50dfe282c22c844d05ba0e0c2248d49081632a46068ca485bb02d43bb80ff12da0b744d0c4c30982116c1b1840b080a1e6432742dd934225b436886ff016a327c37c845905ba303455649a18dfe02d464f844d0df226824b6c28b04da1f2437c845d0dfe02d464f8685089a1ddc1b28a0f14161a7c245896d13435b7c654496d88b20b646068aef15ae2be457a82150ffe4814903920f223601747264777816a0a2c13686d30d9e1924b2188a3155d0d9607f828b04da11643b2869106ca1b4c3dc864912da191645191e686cb1d9407f83650eee2c721b2c0b50d22130c25886d9071e1be437f84c108b200941b283c10f3203c49ca941329820b64606899886cb0e3c26184c113422fb422442d583e6261a142c7510a6102d614582d5050a2d641bf875d14162b2405a86ff0d761b4c36886f916ba2d442f287ff0e66296c5a68c75067e40dcb1c8b550f2e17ac126862716462d24322831706c931d622c80250972337c56f4285850a2b2415383ab05aa0a2c36986d10d321a2c5ae8b5116822d541268c7516020f745104c9d94b603945a44c7588b20dc439f8215240a481c2488eb095930b5455b4aaf88b2479a142c2d5050a2ada324c031003a4f12142c6ff050a0aa21b2c3fd1232041c438428585aa1b4c5ae828505161bfc35d8a0b004a12e4106823716a21924492888315922b7c4d18aaf16b21ffca5b8b4d00e2036caf38364955f1a2c5574ac9867e2abe16a8285046e2d44145820d0d76192448f938916aa575c4858959124a220c3698b5d0e762abc5648ba584b22d62564c6991682124423e951316920df4b0e4aaf88b2493a19fc45d0dde3822142c28b04da1f2437f82a884ff0a1419f827e942711f42a98b48941f116437f923490db1a4c3488bfe85ab116437f82d5246914de5098b7a85ab282c16a842d141d0b5614582d50d76282c29b8c9d19c61a64345869110da2a0e5418be90ffa2f02541c8030fee2f12436ca8303ba21b2541c9c70fee272a436c41d085a0ddc1368459003a009443689c717d22dec5ed8a7103de1d7c12689fd012a01d40808e352c5121b620e837704da116400e80250fee272c5c08bdf17aa29cc0f78761049a1cec3138a01012a191403a8101121638d443645378fa20a2c505842505c60b54136845918ea1a643458691076e14dc4018af916f62f6c5e890370be61c5458d8389174a354c15383388a6f0b5414586f905c614dc57c8bc10c4258e229bc28b05aa31d4348868b1416107417183770dfe1aec018801d004a00bc5418aeb13662ee45da90370ec2093439d86270ef61e5c3228b2d123e0c5c9c4938b1296575c29b8b9f15921564533810113e12a0e16a828b0df231d4348868b0d3203fc3b38a0b083a1094171837708321bfc22e845b2ad62a0c3a6856b163a2a242a986210aba1decb1c8adb13ba2b945798aef15ce0c5c081873d09fa1d84ac54a8384da009425c87c91506030416c8998950709b42608459003a009401781e903de055404a8a83155e0fa263aca0b158e31d46568801138607a451e4c75938e2f040f48a40958f200c4028be0955732b45f0880517810b5614586ff1416116416a8aab063a1d4c5638c75163a1e2c66e4c9d8ff632dc5694c759e7e10947a94ac7863a1064136845907be1ee41b183671e7e1be416b889095570a2c13686ff141611643e48aab158e31d464e87b91e7610b476b4c9d9e7e10b476c4c7584da2e92563c459158e1ee479f8e3904ee3bd2555c28b04da1f2437f8a0b08b22aac5419281085a46ec5d2c01d004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f45a8820f16ba116407f8143027e07bc22e845b05120f8c109831111463bd2144c14302fa083c5ae81ef027e17045a6822f16020854557422f82fa02d4505875328b21f1c5ac878b0ff22d82107c0b508b249540a1813f03de05f4505873b0f521e7455b822f16b21d743f987ff16c22d342df8b4505122a1c48b837f15be092c10791ff1e9a18e410a8b012c0e27943b9895712b202344f78c9c841f11641074289828602d411dc301055908be0be80b508b2495450587a9028604fc0f7822f0d362a1a117c459045e083e4bf820f240908be22c91ff28b20854580420f88b22adc0b1816112fe46640d39167213e511c88d88b30559050e0f78143041e0eac0be8b5104262c043a1822f039a2d62109c3dd156d083e0be814316a2083409f85a303de02d45058459041e2d7439d92550f522adc1098b590ffe2d342df8b45045e08ac543828904b108be5a8820d0062007458082412c8a1a3c44d8b5512320866313864a8427083c0a1813f098212c4018801d042617243a5949f12d9084e22c8a0b02fa083c5ae80b524aa1ea494e868b0d322d545098b40841f050c09f85a303de05f42e085c5169a2d140be8b510e82083405a8a0b041e2d643fc8b6105121e2ca8087c70ea62c02107c031003a1a6c0dac22d0481050e09f81ef02fa02d45058143036a17043a787c7169a1e2c5b087f90d222d620dac17d16ba02d4505845d08b2116c92a87a90f424a747a8866310da1a543488687150e2d645aa87f30ffe0dfc126847d16c22d345a48a8901ca155444a8b22828708340f7817d0756050c1f183dd045e2d745808a870e7e0dc4196938f12b207345d2414382fa2ada09fc1ef036a05f409f8b5d016a1f3c1f18ab6827f116450580b505b608ec4a6817d027e230c5a8869b12fe2a1a09fc459141602d416d823b041e25340be897d08a62d643f9925516c21e9c4cf868f0d3a1a545aa8b4116a211f423c847f0d7a2d2455b80e507ba0f2c20d8a5b16022c8c8bd8219042604fc0a193aa933f05f45058b590ffe2d343f98b610f3631a44bf8b5110da1a1c3e28b5492ff085455b83dd16011f16245817d016a116422d867108fa1a7c5a493a913890b6e50580b5041e11644a6879b02fa1174018801d08b60b6c5ac875d0fe61ccc3ff925516c22d343d387c5208631a443686630d0e0dfc5448b551646093423e8b4901ca155444aca5b1d8227923e2c69d05362b645a042db941602d422c894d039b00c400e86910d36410a0dac1cd036908ee90687a72411083e22c92af0f4e4aaa0e6c459141602d492a87a724a106d60f781cd05b6083c05a87cf07c60f84505802509722b2c55888050ff62b0456993210f8a53ec0638751157a03cc4ec81e5036a2652107c2db03de02d43e783e300620f841d581cd1416116400e823b20122b2c5588a7706f61fec39c88a315a60cb4a7d889b155a4f9410742db839a07bc0be80b5141611645638be124aa2874567897f13420ff41068459006200744cf8ad107ba0f2c8218b1b167618d4b2283f30d8e225449d893f05b64d1457e8a2d250e16c476f947c945b10b4503908c92ff08345f0822b045e1a3c58d8bd118ce1ce4313897f0c9528764f08ace922f0bc448b4a0f804a12e406093530de655aa4f0c0b5131e271a4d0cac716fd19165638bc107ba268432281e9138d2686216842707fa48ca322c4592376267c1fec307138d07360f783fd0c8a26840e683dd28b107364d0869b163602d44618bd108b22a9410a920913c2282c2608459097215ac5e085590c12185c9059199039a17ea4f0c45908b62784502c74b0a6127864fe80f3172d230e22e8459118526863488031003a24844b6c69b048124861ee822c91871d243374645959e0ff60f780b50f9e0f841f18031003a1d1c1e1824308b21a6c3228a768787117422c866f0d2e5a1a0f7c17d016a282c51083c303de28f41fe88030ffa290452287470f890ff60f78a3d078602d450584591462159c2a98a2507fa290492a868b0f4e248495543fd87fa28640f78a3d045a0f7c5064777852a54421feca3103de28f41e1845908b60ff44e7877714821d1c2988a748eef0c940f78a3d078605f451080b51416117422c845b0f361fdc4a68a4507d22a243a58a7487fb07bc2b58a3c83df0f0c0be8a21016a282c1bd8801100a1fec5208a31148a1f1499087510ea628145148a1901e6273c0f786250baa17ac29d8a2c83df28c40f78986878705f45108a0b0982117422c845b004a12e401783c307fa28f440287fb146229142de876729f64c843c580ff1452031c0aa8a0506222c744a28753143a28641d69177227e03cc0b989cf130e07bc8dd43fd82fa28841e180b51416117422d876507fa28c43fe8a450cb703fc18882f287fb05f451083c30eca117422c845b0b7a15ac51489cf0c463544188822d13c10f0e50584c10962173c52085d11002157451e41b189821d2c0d841df806200743a788c282fb05f40ef8a0b05fe11341e1961907b2290451e87f3148a03c44c343c383be0f0c05a817d05fe11345058acb0cb62b3c3f9891715a50f0e0ef82ff004a12e41e19353018e1024227835706a60e2c1fe465b87b628321fec0ff003a0094a9480da8787077c17f83c32c32035c4c343c381ae265217fc3050eed05f617f817d060a26520bec1df05fe) (ReplayFast.packedGroup 6 0x27c44988883117d074e0448a0b1006074c5758a670d362a5c1718a0b1506117422d868b0d322ee45b58761046e15943a589f11512040403a8b2d03df0c5c66d41d3811202d4018801d004a00bc2b381d3144a1a4401484610aba28a20e9c0890ace009425c80c703de074c34d82c683a72aec0e989a8858f157405a82c7135a118434889b8858f159c05a82c7060e0b6e348855d158a118455e42c7803a00943df80d8848729ac2308a6083df07a44cc81e9131602242b381e503d206dc4d4898302021a6c0f7899083672dcc3478a8a8113282c4008025097228f4555817d0366022459b8797206e031c5658caf1386074e18380d6811306cc50584191002074c6558a0b058e2aac0be845d04861bd420a8acb05e2079405a802509720b645b680c10392036c36880890d3d090e55581e50972090a163caab03ca05f425c86f30487270c565830712ed074e18b841914162004555817d048606cc53683f706f204040e9886f058e1bb43798c6704aa06aa163c247141611743428c6704aa09340d58c6d082a0bd2121ca0b08ba1d843b18c6717521bb434285eb06be1fc20e9ca0b100206cc53683af07ee22bc9c141b3941605f455584191002105c0e98cb5051617b407294f70db61bcc59b8ba918ce1c140d58dc1062e1e0c1d78255036627e41bc8103069a22a4482824311ee2e4a121c1031002106439e84fd0e2214fc313847d10da2f320d9ca0b08322aac0be85ed082e53dc633825503b2042c09e81b3073202bc50788b12b4e222463682e3058d076620b81d9273d08ee20b9316846f02d45c48691045f11845da422b8eb214c210cca8316c22d743fa8b4c841f0c4411641ef84960b8c42941df883624f20dac38506710556260802f02b20a2c0aa417d99c620043fd8be882871d9c3c580ff163904feb1089e6816b05f405a8a0b08ba00c400e845b03de04fc0a1820f036a08ac10c85c108361d9c3c580ff06222c7440e81df04860a541574219841a1164018801d155649542df821918da0904b43837710da1a1c633824d045e20045cb8b1b0e6e565c2128996845f2c5c5c98be10e7a1ea4758807100ea32ac4e181e5060e036a10cc6950d1e319c10c8925121620844ac822f162e25cc5f0422f9002540458d4219843220045cb8bd10c4e1cdc3254219979a2f8439d8218845708bc05a8a0b036a07bc09f81430476083c11582da845f02d450581b503de04fc0a1823b041e08bc11b82db959e2004565422f80620074821823f155611643118ad1060e0d2a0dac20f00620074117869b0d2206d2117c1ef039a083e1078117041e050c09f81ef016a282c117880104761914567423b941617041f082da845f083c0a1813f03de02d4505823b045e170416dc7532782106a11dc3dd159508be50580b508b249545f087a92481083e0a1813f03de05f405a8a0b08b2083c11782db155649541798be1162e338c3d48acb131e283c11d91ff042a0c04636423b88b2058c0b081a7047631a410a92052332459c84f944722350bce117820f0c6a0b6c0f7813f1416050c55585bf0eb605f405a845d08b620043fd8b1b17d22a2459d83ad05e627841f342f388b247fc10a8aa506022b3a16dca0b028608bc0f7813f0b82106c3b385c5041e02d422e845b01fe0c4416d8805162e0dbc10a82f315960c0618082b286df106c258845923fe109c1d69199166e53444a242db81fe282c20d87670f162c7439894fb161e2ef457582db152e08541718dc685b753ec57580ff0ece1e2c58e8731016a1a3c5dc82550d1e2ee41b7877312ae4e2449986db05b62b0220dc41b178a1fec5de441b900a1ff45f242f3952e2014550422f828604fc0f780b5141608bc2e0841b08a60bcc34d8a970ffa2aa2229c765027e07bc22e845908b6058c6a88310883708bc3a381ef027e17041078635028602d4505845908361c9c77987c707c6228a20dc7470eca117422c845b06222c741798791159a08548ff83ad165a1ff459e422f841e050c505822f16360dbc3a1869b154a08543458bdb049a189c32589251042220c196842504f908be1178a0b016a116492a87a9041e050c09f81ef08362ac44c7899a88371cec22c8453042a48148ff897302c6058444d919922ce069c84f891927ca10b405080e10152192c13f88310c5255ca117c20f0e76050c5058803027e168c0f780b508b249543ce869b14fe2a5c18a85bf0aa62a3c549876309fa148447a88fb1296208431c8972841f050c09f81ef02fa02d4505822f041e106c4618bd11626200c5da85bf0ad611e65c680f313e9106e636869517a220045e6422f88ba11642e0822f15c20a265da8805179908be22e845b0eca230c5da87fd0cb62f52107c143027e168c0f780b51416083c5e88b131002200c39f8bcd176a16fc2a98b8d174613f44dc8521131e23ec451882112e5083e05a88c3041e2b2c4c789c2841f282c0a188011439050e09f817d016a282c26084b108ba11640a1820f0c6a19bc461874f0eae1d544368b5916ba2c042e487f30ffe495434a86872a022d845438b5512ae257c12687c52712236c33e819f0929083e0a1813f03de05f405a8a0b08ba116c5a880ff041e2d742e08b4d05122a1c347869b16aa2d643fc8b610ece53ec1888adf045e0954580950112ae4e244998ab70db60b6e18087008513)) (q (ReplayFast.packedGroup 6 0xc400e8025143200a4514846105da15b407989ce8673130425881630b9d04fe0f7813f03c60f4c55889d9043203cc55e421988b2116c502413f83ca07bc348813f071e00c400e83ed0e9a1a6c11f8338827f00bc569813f0431065e0cb889c86f302d4170866b088610fc0f7838f0eca079426084b100620094017830505f20c2c1bc8a0d03a22b4c3458a5f04d6056c1b581190a9a17240b64379860a078c50641ef81120de450581ef0ffe2d341c483bf83d2268a1c4c08914410de650581ef0ffe0de416ac1eb05a90de6018801d004a00bc51881e7136507be04481ef16b1086620593d083df270c0f38a3c83cb022450587d103de2fb40f287f316b2086450587f306ee11341bc83d714790de650587f315950dde18789c286df0e0c20283bf089508660f58a3c83cb282c0f787d117da02245ae8219141607bc3e88bed01122d740f2836f07a60ddc411436f8712282c0f787d101122d740f2838305fa2fb41bc836f098212c401284b9005e174431285510c061024b15844f077e0c3c9a98d2a871302245ae837708650de61b78b9701122d740f28a0b03de1f4407f8bed016a31bc2308bd10eae0d2ca7e8a4086df02245ae836f06ef0c3c4e3436f8fa2282c0f780ff01122d740f2875906962fb41c18219089d0d2e26184c106c6101411941e583de2f840448b5d14161f445f68b1b06ea07941c5868f17b61a545e8967712ae4e245fc8af9021208660f58a4083cb2a940f78b1b01122d7450587d103ca2a945e8821517c21ce41ba8bed2cee25649c7832d159e271c1d5818883cb07945cb81ef17c22c6c39c8375062a282c3e88bed0d0e1a4c5ed8c6f049a1d7c2af85490ee627f45d68957020611f49c4938b0fae19f20f2c1ef17c22c6c39c837501122d7450587d117da02d410c8bdb0ee6255c9c4834b154a09341b7869318de07942478537138e19f41c681f108721b7c57c436f8d3e15a407989fc8697282c0f787d1016a1a5434e8bd108c231ba10cc0b50d0e0862180c35f06a60c3c163c1f3089d08665e884610d1a2dea0f2c1ef17c21ce41268a0b0fa22fb49e482e1159e02245ae80f3148227f40f2961883df1a6434881ef17a21f4405a84c1003a009425c8b7b08c22e5c180868b0d3615942a68bc117b62a9404a8537175a17e42ed847d207907be34880ff03de1f4450587f504322ed4163856b0d222c4c2ae847884331a6450587f50fa21d7c260801d004a12e410c827d06022e242b2854d13e21a6c5cf85f90d162a5c04a8103177201d41be847d049a575c71d903d12621f64454430181fe07bc3e882c70ad615745838301042a33ca180c55d0aa62e143488cf313da00c400e802504da01d41208095200e11f43458b9084fb2dac2ae8b628433282c3fa80ff03de0e3c3e880b508c22dac345869b16e62a2c1638b030432154c5b34219842a0dc41268a0b0fea02d42308b6b0e761df427e82191042220c079832d04fa27a41d582e118390b1e3b284c309821d3458e8799077e08b210cc6270ebe24c43888bf9062a0c5c5718b03164a0be41df8d4883df1f4404480b5141608642ae8b45037f1a442b38b5102fb11845a04089816a282c20c80890fa21fdc10c817d0ace15743488b7b172e11845e8408981122fa450581bf08322f841bd81ef17a21cd416396bf05050b1e0448be9141606fc555841917c20dec0f78bd1058e2ffc2a88bad0e6a1d74ab5948b14e22cec1fb8317020e4f0c50581d30d3a31b2163cbe1016a282c2308b972cee255c4b1938926de0a0cab58a7129162cec163854917590b1e3ae81072bb20a2e505845d048e1a14633825508fa06ac2a085d52c710a0e36d86f30dda06ac633823784aa24ca0f7c1ef141610640df808917d21a1c6338aab17c20dec349869518da074c5ff84150de640dc3f8956b0f2e17542f58a7116762eb41fb831708fa041c36a41ef941610640df80890d0e319c5f0837b0d261a5463681d317fe02d40d582e3159e08dc141828b0db607ba145c88312c621e49c486790e061dca11bc493091e271c183928c83df1b441fe870083a709341258c67067e06aa0dfc69101122f4405a81bf1782159c5bd84610aba2e5a0dfc08917d21a2c5ed8bd1016a117422d869b0d322a945bd8461172e15943a589fd151206fc59d824d0ec20fcc18b856513fa0de403a854d175a040c9c08884839b1d2c0e6408994161174401808903a607bc5188a830dea40dc3488bb90e2a1e5c5da869b165a2a5c1d78377049a1a645b582370aca27c403a88c1161e07361c48b65039a0ce20f7c1d3011202d42ae86910ace0cfc1798553082a1bcc81b956b0fe21dec3cb85d50ad61a6c0f7824307ee0b1c5478b9113da2e141458b26858f118454d8bc913ea2e8c598828b86ee0934081847d062e1b520f7ca8b16c62dbc4f48b67164a2dcc1bb824d0e7a040c3b184fd062e0fcc68841d3811202d40e982c70aba1a6c0f785670d220bca0f7c0b50aa60a2cab5823b0ef615ac2b386910db607bc5458b6316de2d9c59286ed0e7a13f418b82f59d4e2dca0f7c6ed05ea11845778a9b179227d45d181ef16610bd65728a8f172227b45c28b2703df0b8c3b08075020607ba179cb8117aa11845cd42c79416200c5418aeb01ca2e7c34d8a9706ee092c171868b0d221a645dc8bb516d608dc23e85652baa) (q (ReplayFast.packedGroup 6 0x42622b96d481a313ec950407d938e00a60148a0b01a2042416e8aca805301f450580d1021200a4182961906c90426084856903ca00a403e813b021208542268a4507a62c7c500855b03a504ee03e802905fe04ecb0c85f1130d04ee0688acb00fa00a417f81ef272a0e0c177836d0e6601f4014844d0756042434686930ee60edc562895712b21c049c4938f0db604ec54f823714f504ee4518941065a2c52085c1c901b10426068807d0052079405a80ff02160e2c18582ef0d1e04242278be517be2bec204840506961d74399825514e62cf434a82f30eb22c7c1ba8ec10425042e068807d005206c40ec868702162a8454f81ab0e661d74205845908b64e54219844d03de0db41c6838314f6275453f8255062a1dcc4ab808d149203cc2f6823b151e06bc38a8a0902c214c2085c10b135203c455d410b8d0e102c3b380ff016a00c40128219071a155417e939504d60b84187836b0216270c399855f027e08ac9b7813a84574f2424789b1131625244d642198d0e08644fc837d00ea0ddc3438bd9049a4e54226838307562c5c39f8eb1159608342284219803a009404a87330432092c115844d01b626541eb898684570b84187950f13050866399821905c20be44ee8af3049a543a10cc44d03de2ab41eb8a1483df4e541a9840b283d076603e802903ca076457d82f9089a2b4c1eb8a4483b3079450580d118de2aa45f2873300fa00a412581d9071a07bc2278215860a2b4a0f7c37f0eba10242028a73167a15545d88259020e57644b141d99552092c00e802514020254a8782e101b6272a0d8c0ff01a201f401481e5016a282c0d88be505e62f546378aa90e66076417e8afb049607bc58f87590abe0d2c500844f05c2543a0f7c21503de084e2af8a0083df328c03a93c683b32f545f28aa9071a0e0c5008b1f194601d410a895f0d3e4f9419f94b715f506c60ec801d004a01f401480d103620e3404a80db089a0eac0d88383138626444dc891d1335076617f807c81a301f401481e5016a0e3c068855d0d22159c1799395061e06fa0e6c8a314ed06fe4dc89a908c226b20bec22f1711034603e802903ca05f40df81cd01a215b42b08a0103a703cc5cd41cd871e4e541878699135106fe03e838f037e1a640e6417d80fa0e3c245817d037e073634880ff0eca01f401481e5016a130c26082f3163e1d2c1b78232837f01f401481b185fe4e520bec48b00fa0e3c014869103ca02d40be851108c206fc179417d891601f41c780290d22079405a817d0aca0bcc9ca8305157905f603e838f005207940d8817d14024e5418289d88363122c34880ff0eca02d422e87150e960bcc66a932c82fb01f41c7802905fa1a4407f876503ca1a6c58e868b17420eac0d8817d17aa06fe9ca8305158906c6554939503570c3c4c8417d86e601d4460813f84960934579407d83ca022405a845d08b62d8409f8b0100fa1a4434582d516a22d544f2837302fa11845a2874b15121a6c5918a8707620934638417d811201f40be84c109622d042b085c9043105f603e80890aba2d140df80b480fb022409f8b0114162d643ff8b4d00fa2d242aa8549036101f6505808903ca2d8409f8b010e7e2d641ba87ff169a05f44f38b2307621e0c0e981cd0bca0764379813d03560fec03e8398839b074c0448b59141604fc580873f06ea1ffc5a681cd17fe02d452d855f168a11845a8868718ce11f44a48a1b0ee5074e5058089005204fc5808b590ffe2d340be81cd286a2d140e98624830306048b241d38b7e28820e6c5690ab606c64f280f3168905f60448a0b16b21ffc5a6813f16021cfc0f28b610baa17ac2f68b4914b605f44f281b117fe0224079855b168906c60448b59062a0dd40d88b23039a24144b09500839b02245ac81070eba07945b0854108fa2d5476086ed051506c6083808916b21d7450581e516c2117422d87971512522c81b86db0dda06ac633840104aa21c41a6892d120a24cc4918b510eaa2d120bec08903ca2d845058b590ffe2d342f58b490bda296c08385d5027e2c041ba855f148e2d1209fc089141604fc5ac87330ffe2d34510808916b2282c0f28b6103622d140be8bff0aa22d240e687150eae08ec5a88a5b020e15a44f283810256291c4ab85d527120a0c3f541cd96b22ffc2a88b490eba0c743b3845d08b62c74544877b16460c5c436869d0d1a2d446368c670c4e0dfc4f7829082fb02240d8817d168906c622c845b0b7e08aa0bec08916b2282c18e81e516c21d9c05a845d08b611845a887570d2a2c745448c6d164609644af93e502fa2794109833682fb282c34a8c6d03a602245ac837f0eba116403a8ec10502296c10685e50df24ea209fc089071202d43488699039a05f45a84029811200a45108089005207bc3488b51016a04fc0e681b082fb05f45a2413f811207bc0148b01027e086216ac69116a202d42b28b4508c215b45a042198d222d4405a821903632d142308699168104fe044802903de04fc3488b510e7607945b0868b16aa130425885c902c6057c2b28561128a279434d8b4116460dcc54383b10e2d04fe0448029077e0e24014c2d503de0794260845b097200a41b0835908161024202834b087a2f1459e8a730bfe1d342a38b1f17620ec4923402986f207bc1c78449067204fc67483d703de06c40178691016a) (ReplayFast.packedGroup 6 0x1d3c50586cf06f21a540ac87cf061a0dec1c2c3c307c25a1a0acc1590c4604ac07881e50d9e0e141c4c3a300f90e1607881e502b21704505807d061e0dee5228a3d0ff628820acc12b01e207943a786cf06f203fc505807d03be0c3c2b181c910aa0562186c7cf2ba60f54b434285857e09f6021943082b303c450581df03ca01f422e845b04fa0c4422681ed0aed04ae078812b050a0bf2095c159061a056403e812b03da0dd603e830f01b504ae095837b0ea2116422d8531194e15dc1bd80f104fb01f4260845d08b612e407f830f062211340ed85ff0a8e0d541b0844882b304ac1bd81590ea2116422d827d010e01f20acc0f1050a056417ec1df14150566142837b02561d4422e845b01fe1cbc3c880f100fa130425c802f06ea153c19c81ed071a17e40ac8cc7061e0bf44bb4375850a04ac1bd875108ba116c07f80f100fa130422c801d004a12e404a85310aee0c441848361081217fc2a3428582560a141bd40878ed2021c653437186e22302148c375178a0a44539437586ea299c2ed8a6486eb177c2f38b9e86032f545d185e714d504ae07881e50256282a163c461170904ae1ba80ff01e20bcc095818900fa11743fd87f9112e05f41878301061a07cc3808685089a1a7c15087b906c60b1a1bdc0f103c90dd60c480f105e604ac03e8375112e0c3c50587f902fa07cc37c83a286eb1fec505436597065a5a17fc2ff091e123482442ffa07e124c96742f588ba116c1e9427d8b7a14c2078c27d05ea03fc176807d01e200a456742f584fa00a403e80f1159e01f413e830f081629bc07880ff0312326c1408abd08c20fec07983f684fb03fc13e808905020bb40c482ff08c20bd455e42ff958a0bd611d82899452118451a427d81fe09f4176808884fb0a240c480ff16a2118413e8b44851303fc0c48a0b1556326c140874f051211845c4880517250bb63a78c9a84fb0a0404441bf81fe0bd20c4c0ff037e062413e82ed05eb0d9404442ed831206fc5a08b6b076e2dda13ecb4116d62e043fe8a0a837f0bfc0df827d07b22aea13ec07d00620074012802f103e0bb20dfc02916f506ce33582e1089d06260d9827d16ee01f4505802916f606fc17a8abb0da61c0434f86ed17021fec5a083d903110bd61ba807c84fb2a2c03e86050d22154c13e8b6f16ce1d0427e82f506eb0c1c55d42f580522dec17a86d315750bd60148b7b0eca03fc22e845b0e8e1cbc3c88b25062e1dec3488b6f0e021b6c34582f4861b01f418781f301b506ce0d9869b16ed06ce347807d061a03fc0148b7b037e2dbc0d98b4103e60e2c2268c89089e1c041b187b883671cd40148b7b141609b40d9807d061a0dec3fd87731702255ca7d938915c6095449986db15761b4c38041bf80fa03fc3a786cf1416326c5c087fb16820c3c0f983a282570e145c9407d82560dd40df89ad01fe01f43a88c9b077e142c50543758aba0dd21c2cb7708c22f320dfc511016a0e1409583fd0ad60e240df43fd870a04ac1fe8553080a0e2428883bf016a282c4dc82f308c21fec5bb4405825601f422d878b13890e261df8a0b095201f43a7838887fb0e14288812b06ea15d21fdc9e908c227d21c2c12b0ace15a403e838507f61d3c4dc43fb877e282c1fd87fb0d262f321fdc0ff00fa326c3498bd487ef1d3c3a98b12870b04ac03e838501e6273c11d89d8870b18d4095807d006200741fb8b170ea628f411d83e12d1a0cec1c2823e87ef282c1df87fb025601f44e5898713361e2c2e0891a87e711f481c43d3863a1d4c39743b7900a282a095c12b14150de622e84590d9e19ba095c12b076e268c1bc89b4876f01f43a383b687870f8c57b43b7876e26d21dfc12b13450ede09589a300fa1ff41c4c14313950de640289c286ef2d242ed8b6086970d2c554436f88b2116c298412b8256261a1b2c74719350a1622c845b0b7a0a12095c07d067204ac4d643398ea208d2140c751193508d622c845b0b8a14c2115d36f124507c652a853b161504ae1b2807d025608ac36d807d0f161d9c22e845b01fe1bb439789bd0e9e1d1c3a989b91386266c4a096c12a0104ae4e5851106de26d405a836500fa117422c837513860dfc095874f0d9e19bc3498687041a26a44de8235049a255c4af938927ca0a0424780750cfa260c36f838d03e20bf44cc412b8a220dbc4da80b5137206fc19c899902562fe434689bc825714441ba89c300fa4e244ab812b132a260c18283d918390ce603e82f9080e089419c899b01e6260a1bac0b50d22159c0df436f816a282c3fc89c30d221a640df43658a22264434a80b50d3a06fa1a5c34b0bbe29221a5c5d50bb60c2c549433f8b4e2292199c48f06650ce60f89334866f07248614333891a409a16ec3f326ee0b72196d239057e44b2185c45b022a151a177ca2726a50b763c183f3075e0e5a16ad5810c8d0226044802916b9079601481e517d10a462ee8bb081bf164c06f428b8e920f0a143c03d2b350a0e3b684c884b300fcaf7423b87c61bc2095c381025508de0e88848846b1cdc12c423380da0a1a117c2d122c508ae205932e80531e6c01440b3806e02ca10cc3ab066502de05b964e80e70a84b744001800201ca10ac03f19d9084e18d858e81bf1c9406f41ef807e56d20ecc03f0469074e24f9336836313644db41ab836e381a09dc4e30b0d)))) (q (q (ReplayFast.packedGroup 6 0x2d61d9812a811302f4941407d8d460024360403189224da2017c4d52b82558a015c76b0681007600e80b4804b017499d401d803a0094044402989aa468446a8484804b009403e84c10ae200a400e8ace804b079400ec0f1004a00bc00e810b1415007600e807d07b607c200ec02b01e2007401780251416077c250837480571a64078401d822e00bca43817d005e0094078807d09861304258845d0062007401584b90ac2152c2fc812103b6277c14880ff0d3a1a4c18782411e5a1b4c55c81cd1e090486017802505f9045e017802501e201f4505811703da15b40ef411781e205f40178025022e07e4505848b0f3601f4018801d0d3a1a4c1878f2d01aa1b4c654823f044a07340c48142822f282c03e81db02171a640ef40d98afa4bc2017c10b005e0f7cb4680f1005e009403e84c309720d4c1a883070da61a340e48a790e0100be0788025021600bc4ef856706f6282a017c025141603c42e0807d03d2159c0858753046a130425c85510c4a180c11b802f0baa0f843e785690c0a128434e868d0dfe192406c964101720db44489233022e04fc0aa842716b227945a48737279204845234155a36e3fe48dc93cf2369045e5548aa10ff62a1a085c0f10c0a0094245879b00fa130425c811703d217040be85670ab615440d98a0b0c4a180c207816907560f6c01780ff0d3a1a343498385039a05543dc810b05f606fc58b8b3717ca2bd45508bcd17522f6418a87450f0e1b7c27e8ea6837f265c58087fb163d05a603e81690f9e068c37f80d8836717041f183a082ab468c781411781e215a42ad8b32805f2e6c5c987fb168900960d981170ece1e2c17a80f100fa130425880ff0d3a1a4c1409687039a00bc01287cf14be172c0f881bf02a907c6187881e837f21745594155a40249146c1909c804b00bc0d994fb0ece1e2c17a80f10d3a1a4c0e68a0b2d0e03fc245845d08b60c4456091eb0982009425c86190c2618349139215233e5bb40a59617224100be0d987670f160bd4078869d0d260734505968701fe1a643e8848b0f3601f4260845d08b600bc30293210aa206fc1d5831102aa0f6c1e781e902b618942b485d5041e07c46458d6516b1083e90e891122d107c627c88eb11e21f2c48488072aae265c0f841558c0a282c3e88155028613e44788909101610641d483e4837f12e4a7d80252642031c0d987670f160bd4078869d0d260734b43868d022e122c03e87cf14be17040df830f1d9a362c84e41bf80fa3cb41d18a7715622b14559807103e604fc42e83708367045c3b3878b05ea03c403e8031003a1a743468693060e0904155807d060e06cc260857107561e2c3b382f50fa21e6c51c8a19146a28842f98a0883670f8c1574159808e11949fd8230822f1bfc078869d01e2056425086bb050211b47bd87670f160bd43e481170cd6390ca068e8482b31aec0ac866705d905660ac87670f160bd436981cc82b31d9c3c582f50f921aec3e880f109161e6c03e84c30962117401584b9022e1ee455c8a0b02fa056490e91f7248a146c2128a29103e2d120acc04702b2480c90a900b23f2109426a805709ea4edcaf888f111d223b413d890911a22614404880b2a3601e430685c68313056490a95ab214905f625080f082b3146c9fd86130b59050ea8e90a2822f11b477d40f1828603c408b818900fa05640be86210aba07742a9828b0d22090c17983010bce0b1a0bec0f10e8e1d9407f8b1d0f2206240ac88cd022e06fc0c4828b119a06cc08b80f100fa1a6c348868b041e076c148854d04860bcc2ef817c841f083c0fc85590521083e0db807d03aa0c2c10789f1173e2cb45dc8a97178a01d41be87630206221418b83ff049a4e02107c60d06960ddc3fe8a0117622f7c03a83f2837f03c40c4807d098212e44b585ff0a9a076c34881be82b303c400e802502b21a6c04a4159826a045a0a1c0f102b21d1c0a141b381e21a44505811700fa07a40e781e103ce03c40ac87470312130400e8025097206cc04a8365193617fc14582910a9a06fe0be830d112d06ce34d80f082b3022408b807d03ce06ca08bc0f100fa056408b807d041e03c40df831d022e08ec0c480f106720b6c14443398672045a18ec69101e108ee078831d0d2208ea18ec3e30b8a2bda11dc07d07c655ec07887471416062444b831d193608ec144431d8c3619aa145d279091a124c81e428983ca282c0c4807d05e605f43fe8897041f0f6cac8412b8e7e25cc4b887b0822f03fc09580f1041e1d1c08b876508ba116c397831d0f760a24461828b054a0e22144c0f10e8e06241b78288863b01f4ac8820f025603c43a38117031201f4018801d0d361a44120831d13ae0c1c155431d806200741209245091a17dc900412b81e2083c3a381170eca062422e8031003a116c095872f0f720c743c8869b0d9e1b4c1208d8b039a491424692008257282c335812b1dc210b4510431d8eca1ee437f844c841f03c40ac807c822f03c403e811702b30794044830f118d045e0788159063a1d9403e845d08b60d64085820f0f9e0f7c00e80310eee045a1acc07d0dfe036a186c7fd05e50566078818902b226744f585650d220a220d9c029148105660788159045a03c43b2831d098612c43dc86910db105660788765063a08b43dc83d1011104ae1a78359036503c609580f103ca) (q (ReplayFast.packedGroup 6 0x19443308baf0b921e6c35f89f311e2254c7ed419fab8618d40cf431789d60c5a1e9d0df0eea1c6c7ec43a9891a0ea4626909887530bcc8554387a17a085c23f8387042e08dc02e848d273a0f4c883910107520b6c30e8fd72196128488484798c32312c1838d9c87a70174246939d21760f4c23c82db075212340578fc70dfe035c30e84a1247e1864625447982ee186488543d3a1560b6c37f909a870f0e1c11b821707a64264240910720e24374880805f0eea183c8658fd7092211e2240c21708ff2d3c859447980ae10121ffcb4f21bd0e1e831845b046e085c84c83d3070e0ffc11b847900be42ba1c3c237042e0f4c84c82ed0c76123426a8d210e820514479886b11e2287c47588b710b20e1c11b447d8c32183c88243878a2213447388e752176183ca46851720f20e1cb3290b088f33f64881860f08350f4e1e99098884f4ff486f43d387a6109c22ed071169e419a213c14f014613ac213877508b24372213c61d0b2213ac54080a3029e11648838fd721ba017c2488057099a14a424d95c3219611c4328842700323ffc92443d3891a053c30e83d308ba41c425090750c32516c625445d814613ac22c899c87a7053c1e980a309d6116422dc44b220d116630e859108a72a04268845287a741cc7df83d3036241d2229c35301bf134420780de845700f411595f084bf0b6c35184d5091a55f447889471f4e313401e881704bd11462268c4082ef123402e939d009221148d0802902ee23ac47487cb263a23442318465264a55d431d825512464e4433c444b80be0722213d1cf105a109a176c4d5091a0bb2213c2772b950f0e1e1923f084e48ca21bc59109d60d4a20dc03b076d103e3de8eba81bf037ca1144098c324962202d587239d0ea61e98952864700f41db4217846e42e41d4861509aa13dc475890f124e43043d3866d275901f631a8322801342943518e8b1d1e017404f845726820afc004807d0dae5b2441f95f90c7218fc10b82110efa0424109801287ff02f485740e789da019405e814f0b3a068c56e8a9501cd0ff6a3695e087f708dc85c83d91f8d0c6e032831a87530ea485e40e785a60b44a94947b17561514073811887ef01941774011802217821b8c37101f50fce3b0876309010f867f1805f20b104a62468057007a3974b24807b0252119212fc05d2afa23a4a75931d04be52721edc01929550ea637f83a887b3124402b94d917f50f5601e823e87a7015c24694d8879f0ca407c43c38846461a1d4c6f907510efe30a842d2c1623c44798a1f10d6071c0b88add056a599a1dbc1231cb90ea61c483a927fa42ca1dac3290f560ef21d4c38909aa08dc1d4960b01b60ea44768985076a3f242489172876b23ac4878615076a122c2488fcd1fb2133c32e8b11079a11cc2888fbf002a531c9e989cc876b23b44c288eb121e18541da812b1f9a3f6424d84cf0cba2c441e68c4b08e614447df8625002a531c4b743b5a2e63f121d4cfd3214a432424888ef02550e8630c923e871b18649154389846e262485c438788460ca4ae5881916ae0ed40e583bd04ea092c200878329290e1605094b086172e640e94237846e469a0b4c4eb00ca053c13682a1051e0b9ca3782b502d2030211bd08b046e0c2c26a8775235658348d842fd8c265a2a121c6a300ba027c26a84572afa0bf4a758bcf11d623a41618109263a23442bf949d0486120a1bdc171056a4dd21bcd6550b91007600e843684cb00741324113803a044a1bbc01d1e5d0dd600e8a4e86df00743c64365803a539a1acc01d267d0d4e00e84ca80670074019434b8d46027402094e514c620c441991c925490d06351809d09aa5a2c0548a63113e20c2078c49f0cca194c14d831d2cc62d1caf088992afe12cc25a84bf01e20e1c1ef8f5d06734f643f387988667159434f431d893e4c8a18dc26d051e0a841738bb326d90c66b368b8702590c5e4a182b51d9d0c5624e8a42861f28fc8ef430dabd61c72185c4d521161ecc8d2430190fe501217ecda32af90b6e26d82da85f70afca7542f586765164b03852b0af10bce24684d518890bb6024967285b7292c4ff4237846e3fda163c51b1a410aae25586e48523126c7cf428b8f52587c4a942698076015c22b88e9039a23a413488d10ec25922144c8d1130a0a06a8d807909362f8a135c03b11d623a447687cb130a1194231807b04223cda134c09f0076015c26a849108ae23ac47488ed263a23444c29325293a5924a8d807b04aa1004083827910de22a443089310cf218ac45295330b060612131c6071dd1097e6a38255092257c4a76837d0ee1090e083818510c2240429e423f89aa1244b3993b70296351caf886270e8223b41268985299e0df4143423bace65ae49db4237a34e254c4758833156a422a11ac613247d08c601e84d50922146c9db422b89aa12440a59673276e351c47488ed0e82189c12688d1130a191c98489a7050e247c081822a844b1e9c3098ad509ed083e02a84db0076221a0f2c0d317e9077e06480e8839b0c6418d880e836b1d640da41bfabd21294a9d41b38a22578207ec333251a124c81240f981fa001407c41898eea479a0bed4b3036105a606b825f01b5055634586f6828700741318269006504fe00e893726e61fba095c491255104869fc8ec6822f01a4135410b81c24202078c3c7097d) (ReplayFast.packedGroup 6 0x27c36d84830a6a1a943538679125224c41938e9f026a042a193c2c911520c9c31f8275000d042e3d385331802179c28888070eda15d2009c10b2036004c08583a90a7613542a4c4f70c261be482d453b91d620cca7290028753042c00983a88217255408543878922568a085c01302161be487d42698922017404f84d508ae473401d827704d220ac4148d8528224c7446884cb267256eca8d817b070a0adc31581490cf21c24a96892e821700740db809f0db6254c13483868027042c009853b09aa281c41988eb1e2e13da2a0d3d919a914ee05780d5003a3f4c29d815d1f823e247ea86211fb61e9c3098c5d07c630c229dcfd30d760acc7e587ad1609042e35d80af0026042c15681e48a6f18d4b37410b89aa3f1c0859029200a13e602083c185fa48fa085c0af01aa017404f84d508ae0f34a728041107220c441a968b143e4c745b88605293a05c40fd81f70832046c17583c109f2042c7f744f9a9ca20e450f841905d620d45b888310082104484080e11fe50f0626a80af01aa0f34a7280412d161814418931d293a05c40fd81f70236017404f8457078112e6468805d08ae17642ee8183144612e424443c1a9ca20e450f841905d620d45b888310d762fd484082b3078203740a943cda01600fc17e90108027124400981b7235e0092009c49109aa004cb008491013e1b6c1e684f921350f36248805d0db6135422b895317a653ac6a388eb11e223a483b90a51cda39a415d82b7070a242498e86a50d4e55bca4e867902f624c449688a912f20f348564013827a124426a80391b96124404f86db00262f4c27cc4f92191004e01c8491213642944a9801329da23a40768b2f099502c63ba92528027135402e84f511d24c7405888d12aea041c2e988ed130a23aca7582b70576115c5e98761013e00e4a1e81cd0026049c3168b208a4315f43038b8b2bc9142e32e902c89f740cc80a44f984d23a6491f44cba63a234412a44c98cfe1ad43194211802608443e944c384d655f21fdc3c3089a35aa081cbd30205081613b9366820700e402b80e10142135422b895311d623a44768d47002623444c2951b00f2040c102425187f64512102c62d04a2028422b8205104a240c49886790d460424385858b0a79130644488de897f185411b44b98d4a2602200cf890b06017417d84d508ae10020a4d31d11a24c942e982b70c5619e40a486ac880313d4a7588eb11d20adc15d890f10b20e14468952326ba1a9c35285d32aea19e4494892f115a24141cb95ad2a490f3621487e307990956a4e93250ba655d42008255020e0614a6d88608963183493b44a9a066406a180c05d06010d963508364892b44f47f1812b22450f3630983cc890b48d40e49126890759e4a0844818f5a3be4495438989d20e2222cc59b06a50feea1692be833f00f46a395f104ee067a18ec23b220e437486582db20e1074e22683c3188104761ff96cd064502d6275811c810f13ac22c4025803a08dc05a90b907f6009437e814f0536199424f945501e2035c26a808683874ff415781d2810f019418e822f0cca127caf0829b009618540a784a3023615942af80872a52582c16988f302e2070a22dc48d2165109e0e490b287fb128472f43898b361adc1a940b5803a08dc05a83892172185485f95d111d6243c1ec804f0cca127c23a8511292643021ecc71b1f8d0f363d3880a816b007420d90bd016a08dc1ec83fd217e1bfc1e690ae87fb262483343d9a1fa41b486c82db0dfe43220bbc12d247d02d600e84d5046e02d485c8615084e05dc1ec845b2ba223ac48790bb0cca3f1c24f83fc88b718548818fd90cca15f424f95e10a222972213c01d004a106e4b390bc874b441c2138fd8871342e44c490b28477116c86e4217883607220cfc03d09221354af8824d047502d611b90b90c2a02d400e84d508ae05dc85f96152ba223c44a3871b046e06ac332804f09d6067c24f8b4700ca0a6caf080950966153c83c81a31d9e180c15a969e833f13ac06d819e82ef1aec0bb844b216505de30a820d21be53e40e4899d11d623a447682e11fb21f2c4688985025102d600e90b9004a05dc02782370c2a08343328217220e3f5c02f849f00ca0a6c86595e1012a5744288811b11d623cc487884710d6389c0e585af0b6a03e42c080b4842f185427584d527fa290c5768fd90916144402f94bd01b623ac48794c7033f3b747e04177846e0f6485c4025871242ca00ec237042e067c0bb801d046e085c0cf81770902120c26685290eea126c2388035074a3f540128fbe8907436c7c8933b20cd120611b8217033e05dc0a7859109d2187454090b3099a14a424d95c308e2198400c8017076f51245ad401d846e0074859877509363f1c266852908e200d41d2c47d076d0076276814f0b22187454090b3099a14a424d95c3003a11c43288c1f00320e921e9c42d2cce0ad45a18ece82ef05dc1e986bb091a1b6c8d088eb11d21f2c46894790902418402e939d108a55d485381710a661644274861d0bf512068d088ed130a23a446888eb0f9626740e48fc508370b84094417782ee0f4e30c90c082ef0e1c36d817708360ea41e986f920e1114606b845087a71be44ce43a98df23f5a1c3c6f92151067e10b8237070e0ea41e9814f2166067c302861908ff133435185290eea126cae1802b0c6a))) (q (ReplayFast.packedGroup 6 0x3d9c0c64301a28a446ca72883311d6595c8a44235a46a082e8f380e795d24052042c0b10026039c04242059e1e126c266852908e200d4ae186510cc218d4311802b175e17243cd8169abee02a2073c49b099a14a423880352b86194433086350eea2d3c18080e701b60ab46158491203d039e236849b099a14a42388035002e570c32886610eea2d3c311802b175e2bc42e48163015220d44c2849509da0dbc3e340858162004c04280e7040a13f40b442058df24a5a0b4c6f902d2010426a902d092208d44dd41698df247ea073c0130162021424d84d5040a4ff4026836729ca20e441b8833143e21a4475837b046e082c8ae8fb71eb24bf4073816702d1082e26a808506ce539441988eb04160dee9fe80cb22ba595c8b04367a7fa48a489180cb0417545411b4205802602c404284d5040a082c57494e5106623ac2a4420b8802184c37c922e840b081457486f920a1081637c9228810b13540428205041608dc1b391f900820e84b45436789aa08141058237044b1854200420b819644ec27c9118840b135410291f9205201042488dca840b03aca72883311d6404c112923e81d7135480280370781021635d849b09aa0814026837b00825394b458839106e181450f8869084208dca8a861922be13b4032834301ce059c0b4836906ce1c7c3908a8101d6082c042416980ca053c0b48095023604e4098947115ba05c40e082ad19620b8c6614421819644bc1c6c49b019613540d9913486f713541bd82372a2a00fc1c6968a86f7126c26a80cb224206cc8924205840a2554020901b082240821b6c5d9114108164aa90028163007400980b120ce427c73e90c31cfe08140c6c0c928560a84a1340b1816242ba085d3fd019641c2058c01d21322f4c7e380cb20c5004e085801301620632101d33b046d06363ba86f924a902c608580130eea48d41bd801302161dd426a80b1046e0634100c04108125a2a0c6d2110c32062601f8aa682f7186490840b186f613540c6801302161dd4250805d013e1b6c22b81350c46329c0c494e5008220c498e88d1039a4ce4a4e82b5056e0aec0b880b10b2213a49c68d7b113a14cc24486710ec203fc5d583db1db645bc0bd80e1101e080410181170cf20dac498836d1151088e43e8cd4831b0dec009810b0eea128405785d508423c3c79f91f529ca20c498e949d1b1a05c482982370b2e057ca958827031a04d43118223132510863ba805d013e1b6c26a8457267608dc311818929ca010441c88312d16287c98e88d1039a4ce4a4e9405056e0aec0b885dd09121d8425c827505d61064210899302be058c8bb437b8026042c3ba90b28217004c085837b09e6408c24891f51e7a3ce436d820e89e7570c24d86350cc2194427989550a1513ce266852908e200d400c8f0f09e6539441c883113e64c7446885030ac208dca238e651c663fa4815944906b1158629484cd0c4600ac1bccbaf06f1140ea4e805d09aa3634a02823717963fa4248951b0bba26ea279d0051de23bbc5ee437b86f6255480a437b899a14a45a795c3093618d4330865108e2006400b8035060211b41bd84f315d2415472783b689e714a478483b724590dee02e837b15d250cc1818ff1179608da1bdc05d201a1244a318875046e2f2c8b6430189aa5a2c05489550c0a20e401589f30d8e1e6c71895b68217004c00e90af0216427c102cbd31f99042e31184cd0a522d3cae1849b179611c401586610032005c01a8205021651247398b5a82173f540859100840b2f2c26a83010922042c85482052109042e5e9810a86032f2c7e080e10601042e7e290770922040a009c4f30216004c1bd925089631864553437ba3da5394418931d09aa017499c82b51e4e52740b88041093e0134b458605096213a4b708dab0a060dec098813512ee1fa49f84503a63a52740b896e109d201346d5837b0ac21fa43f2852504aa4f648e0889d0a0512c625892708ac3127c2b044b1a3da01042588aa68ac34f54af0455989aa14eeb06923e89fb4ff491e44f38026042c27984fd23ce155492c44fd89fa4ff426a853b24fa155602085518c262a9a29dd3fd2c1a48ba27ec49f09aa545411b8135036613f43028ca7009a47cca728831263a52740b8927b1e6a13a46d5837b0fd21f9412a8541113a1944281c67f0c662eac01184a289fb5a2c02091f289e7042c303840189aa57a2085d0af021642e21d4ca9d09110e1621296228217004c0858384872f2eac1ed4385a1660c9e9fe90bc8293181c2be809f09aa13cc24188eb11d2243c0a4877f0b61042e009832702150dee02e931d11a24ce41bd949c864f122c26a90c1216606ce30984f711d6317c129863503650956259859923822d1a085c4d509ea23a498e949d11a255d408385d30ec223c450f88eb10b20174a7582bb056e00740db80130db6115c84c810b0c0e09541c286a50d4e19e4494892f126222b4482853d0e1e140c454827505d610841cb93d68217007426a84f511d6243c478890911d24c74a4e88d12aea426408385d30ec221cc493805d29d60aec15b83a91cf604d425090e104a6317c9d6810b2b5a13f431c86a711fe0c9c48343a989aa13d4474931d11a200740db86db0752100412a43a9893e135427a88e9263a52744689575020e174c3b088f1121223ac439890f00ba53ac15d82b7003a) (q (ReplayFast.packedGroup 6 0x18140158baf0b921e6c1358213076e3f8482a84ed1cee1b12135c835130a20c44688057050108d6248823484a326dc82b4235808202a43ba883311d608dc26a89b72041084e02080a9106623ac41c89f3046e13541f089b7290241720efc145046e00240ef86fd008202a4418931d013a115c02e81cd1b1a20d45b8883913e612c42d192c725923dd40734205936e4b120efc041028a08dc00484d503be10244dd41df808202a441988eb09aa12444db9015017a45220a2c14502b31bfc004414580120514245849102b2133407f80410c46570c29486610ca200ac5d785c9015220e44f9879b0c6a40cc363901e82b3124427d41458082568a009c0570c46135455a8831051220d2004c009028a004c00e909b02b2077c832909b00ba027c24684d508ae052c69088e90a222344aba8533040209ac7e442018c46303a0acc009028a004c84d801d02b2077e86484d5091a0b1a0acd09b091a13540a58d2111d223b428888d1130a077c7e4951b2c9a14cc08d86231b3d05160a280132131051600981590012051424694ef033e3f1a0acc009029623a4468931d11e2287c246804905da18ec0a2801308ae084c0ac82010012004c00e814b11e2287c26a848d00924edc83180c9046a08120acc2010012052c47587cb091a004c22f8158840300240a588e911a24c744788a1f091a0124176863b028a004c22b82010427027c02e9325293a174caba81cd056e0aec3b08679020e24c4454827505d610a4860420180120514009801d091a135402493b70a22077c24694ef02561be4839414580262f4c7e3800900261234a7782db0256007410084d5028a23c450f848d00924edc16d82050426032411ac4a1284e30ac136869b0da60bac627880118a1084eaed906c840b146c87f42018012004c00e84d5091a01249db851103be0b6c83141df8192188c09a84a11982509a095c1c920e1004e6c180098012004c85740ebaa66218a009c009002603ac09591fd2532010426a83c08257002400980eb02561dd4817849100ae2d3c94d9463040a08da075c00903be080410980eb23f1084e00481df0402010410980a902ef20cc475817684270e1c81442018012479409581df00124ff491e834b2475077e0ef812b0012080411b95c3169e18d48008f29205908060958009040a2d3c91e41df8eea04ae004923481cf5504a4096c90f0218e431f82cf04260112004c0e7001204aca72883311d608d4ae884d50082372c2458831263a27fc100801304a20b7423681df24aa44a4051808724a5077e236860529ca20cc4758f59046e04d465381df22510b76009828f8d761c020efc0c9284e09b4150828f26a2280c0ef4251a9ca20cc47595d109aa20c498e89ff04a208dca8a925084a30b74096c251025a4b14a16914885bb181c30692c283bf0ad40ef40e7801204ac10080e6859f13fc47c42358402004c92b4201801204ac0098201046a1dd411a94e5107227cc5748f49169e407a11ac23504d34ff43804235846a1354a728831263a27fc5748269212608da134d01b0082372c24594e5106623acae8812d29ca06dc2368837268a20c498d8839143e3adc82d8fe51cae133c32e8b11014613ac9ed84730a22506c00a857b0b3a5bb42d98ff3056a4d741749613075e0b7211acae90696406a100c0090256004ca72883913e62ba402082010eea08d45a79058846b394c72884cd09aa5a2c30285292b8618d4330865106f1080693a84d529ca20cc475965724fd04ae8f38009002647c409582010eea2d3c4aa900c8403135410082371e5208d49fe9515245108d601f89af2015080610084d5019625541e6420192aa08049fe9123245227fc98e88e9025a48ba100c1091fb904ae095818dab8618d4800417b8eea3f72095c95509aa115c095817b046e545424d900b031a489c032804d2a2a027401f8a0720025a2c41c8831106a20cc31a8a1f2a822dc4af08a370af6144418b944d034645aa0c6c60f2bd105ee09580cb12aa402c01f8340825704248908319224904269fc89fe820b1eb41678a5880130024859407f8d4613548338f9113fe0afc421931d2bf2287c47482e909ee1ff487040098012426400e801300fd02c62c985c880ff02c43ba81090256124402b840500fe0414299845d142e2d3c880860d221104ae5a78fd682131dd45e984cd1c42389429495c30c4618d4330865129022ebc49d8af10b922bfc0b1879b08fe0e147e540b197a61dd47ec4009a166002484c8bd3003a02160658fc6801342640098009010a43f487d906d13fe4ff44208fd3130a04aa042d099003a06dc0098327010a2f4c7df408580ba02144ff82fb263a1244474812d1fb5021613483a48013021487e906d0d4627fc15f809f00ba002441f931d2bf2042447485d72ba1021683184d508ae027c02e90bf0d464d0441f931d124e23a4361833f2ba101fe26a812b277e546a009c0850162004c03f817b0df212120bdc4d52252063411b820102f5082e41988eb034f102427b417b834e05ecb45418d8c46082c2508135194e3c4c0c6407f810a48d400980b1010a08d426a830106ce0dec11b83a124124afca728839106e287c43492c300fe0f4a1d0c37b046e18540d3968a86f750b47b58f6d03190d9e92884d506ce08dc1df925886cf12844d58035015220cc47595e51ed2) (ReplayFast.packedGroup 6 0x24278862320663f1c080825f2165040646884d52a3614cc075c21120cd034600484f121ba0b84106903307aa3f5a018c23701ce08fc07f8003217a08dc81980eb00620344080906d04be4362080d57d11d61f2c12193fb20cd03ae11b903300120a5412880090cca013c24d8473095e29a4351823709aa115cabe88eb11d2216446880d100ae351ca8d86710a661a7c2ae80eb020205049ef952702e241b4a91905e820341bc12190f881d7069c83140d19fa6090c7df4003800603ac11a84d50d4602f4018957d11e2251c7d388ed130a23a446888eb0f96000c22b86231c7e04046a3951b0ce60344050870b1fbe436c74985010b1a00f4ae3964d2ce61d048e540d1817a00c4abe862311da261447587cb124e3bdc06895c72c9a144408d9569145641ec2cf908681a339fc068907c820302f47128fd501a20402075c003001202f4170820d1fae08d41ea90dc800742f426a8009052a098c1198ef7017a0b8410684571c7e3f1c6a38675217642e435180eb000626944c690b32ce61a6431e9597137d098e05e825189223f1a119c6a31dee55f447580090cca013c05e829508ae126c5348e3f08e62694a2a84af04a2351c33882330d3e15743bc856527ce280c9a442519fa654cc7ea423f81ce1c02100d5550a22080211ac4f1001108ae0ae839f02ad089624f96f68283126c310931908e5039e85f80e702821bfc22d906300ba0bec857414192ce0022073c0e70dfe050411290cd0d76067c1ff42258282039c248957d001213c424884d511d623a447687cb11a22614a8d8533216608dc3118211ab8e59342888df682b30064abc4141a17e039c0ac8140841f1acc22c41858d625b3a0a0c0090d760834115814082b3039c35d8141007a1244004820d09aa254c1188d47047e57c49db967311e223a47458e8f0ce619d413d8741128e2344323951b123e14e429a894b271632143ed82bd0dc9050600489672165039e073823682031c2c7e040e79f8e4ef400440a7899e2d1a03dcfd9017a41ca00ed0c90eea430a009c41705a50026004801321310026004801301ce007437f807b05e60a2a03dc4910c6d007603d8185003901ee00e814101ce027c2ea803b00ae124426a8457014e01e403d827904e2254c6a388eb11d21d8498e88d1039a4c94a4e951b05861b7408088a50a02513a00ec1410012004c00e815901fe38fc144415982820024009801d02b21bfc07f8e3f044a41c20acc14101ce1244009801d001203fc71f845d20ce1a8cabe849b11d6249c20f4141828205640c2c0e700120b8404f803b00ae124422b8d4712a61d8447481cd041d050600486ff02b2027c073803b00ae1244009801d036e135422b823522023a4c74b8fdf2afa53acaf988eb11d20b0c1608279263a2344a4e951b020e0d3443281850282084211ac15901ce069e04f849109aa115c6a3895311d24c744689325293a546c36e85dd0bc652fa0acc0e70922004c00481a702b2094413190d30469094637f8491189a5b920acc1a700120a0437f80090026056413180e70922094430691a111d61f2c9a1828b8dfa441a0acc15901ce12446268013003a002402b84571d3a188c06890850142130a140c1a701ce0024009828105131bf483942818922313437f9070834f002437f81a6846b1bf487e41a7802642f40048013034e08d437e90fd2206442c3d38520846b069c073803b0012004c11a801c84c71bf488142518dfa442a11ac49109aa1bf44a9910b21be440c474860d11a23974a8d811b0c4614a49f541a781ce004c00e8009034e124426a957d11d22344a8d88eb124e0894066823521f259b488242358d4655f447484570f5e23ac49382352cda4364841849b031e269460a85e31fbd08d687090ff093626942414225a0ea0c6483641a78012004c00e80e700ae00ec248957d11da261403c811b09aa23a4468951b0a66069c066805700761244abe88ed130a01e408d84d511d22344a8d85330d46188c1488a2b21c20a2c86741a7a0ce188c148418d81fe38fa073c009002600748198fc68027360c0098f2901ce004c8f3818d044a47b20c6c7752005004e0738013001208dca8c84d500120b842488a07006e017404e8457106220cc46881cd2b761d840594013834e002407f823701ce004c88b8e3f23dd004e11b80132a32124426a826323d905ee0b18c2e802706340bd82350922004a11acb4f201906360bd8235031a004e01b8012846b12440c6c6fd031a403a0bdc071017a05ea0d3c0e723cd05162888ce081cf08d475981a7001208d40a284d504a2545407393fd2035039e37e8041015220c498e8d8d00ba135422b9275008202a441a8b71013a20c40e68839128e27cc93986a31f4e039a128c235001205141288009046e40cc0208551204109462548236834f08d4759800909aa539441988eb09f6069c11b423592aa051411a800904a2010426a80bd04d70bf48104251897a002211ac145225e010426a82fd2269084e07983bc83bf0174181414582b20104054883311d620c498e8145029e08dc00484d503be13343ba95c30a52126c32884710032084c7598d8d293a05c412885910c3a520ca2496e115e2307c18887911c2d084e24d84cd0a5211c400b80192b86194433086350eea0104054883311d620e44f9814f046e135411a89bb1586))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c79e8f3f007e02a4a218839106220d4419817113e64c74475932501a24a1c03c813507b654ac8ba905301c2203c12780df251655042c5858d29025b24314873b11b9037e311865312ea1f94111407980f208da068c559000501fe01780250916000c35780090536012c26a8109140e20c4419931d11d6527427b807f01a2037c92b40eb82c610f40fc40df8916002432984d50006281c41988eb09ee1814418931d293a05c4357829b026a0f6ca9580df24a627dc60d40df994e4c74a4e817112ea1f9407f822281a318140b880af046e053c06b860f136e495c7bb82052de2397a03fc02f000600fc01480030d5e4964208925080f720cc4758079936e48fa017c025091a122c004802f09aa000c012848d046e01a61058a0680cf19941854051a06608da014c00300520144033800900d228bc26a9033046e00fca8a817d2605019e03c8051001228bc033407980f201440148003252e05dc50340798052000c08484d50012000c034805124e644c4a8a8225046d01a60288067803a4952028c6ff27fa0144001801d007e02a44188833263a23ac0339235001200a44ff957d091600ba033c003007e00a411b817d247e000c014803f046e05f4054883311d620c498e801d0db611b44ff8f592292028c04392c480a31bfc00483150052000c0288237003a00fc0548831106623ac928931d246a00a44ff95e5025901460018a07106623ac0a592510006281c41988eb0b5100a6014877500a10186332829b16a6070a028c0030052014426a9273140e20cc475965724f9014618a800880730a6c02584a1026a2cacaa2806908820cbc1c94029803a495400e8028805f5bdc89440298df2495a012d5ab000500766c1800380120094278800307b200e403c8071003a002414984a108b60b84001802900ba4cec04f802f004a168c004820d09aa115cabe8fdf29d623a498e88d11d8e580caba85d30a021b7c29e890311fe4f94453827f0f1235cca458d68803b00a401c8079001201c405780250b460a6c2508051091a01fc00e4051800606dc01480af01ae017403c933b0012083426a957d05f6308447490c304fe4c74468955510f25274594957480732da401480af005e009400181b7029e002406b831d00f6128416c844d0786074c61d848d181900a60148235004900a68318051005242cc35d802f000606dc004820d091a112c0e491030072183c0338ac2805342cc0178003036e08ec02880250052017c08e8038805300bc00181b7047611f41918fc7000606dc0a780250012197c246802f041a012c14d84a100ca025403d83c3089a0fec6f1856b0abe1a7c6f28de10ce20dfc39b87730052257c0308c0280f7128432f829b28aa13443e182a7169601ec08896951e220cc435986b1074e21f4342850f0b92154c34f408589a25992028c051004a1874042906701a21234001871b1f7e128423c907481a300bc147408580a242cc35d8003036e112c03cc02f217d01460178025000606dc0a7800900a241d472d907120ce186432f80df091a0c8c03d86ff1f7e0f0c250845080a318742c880a3047613ac229402f804a08d422d802f00a2000c02e939d2175014602890b280cf23ac47488ed0f9623444c2821680a3000c017847d00a20b8426a84f511d22344476898511d61f2c37c86db0006002410681291f8e26748314051805e1be403c90b30df2000c0db81c90746000c8379075085a000c00480470e36216c7df84a108f6474431a829b1882019c028957e805f116c274802f0dfa1be42139062805f00942c8861d005d01f6334807b854e3e3a012c003036e009201cc05f00f5000e01c86fd000500e685780030db600e403e8085091a213a042c237010a00e403e814b11d2123446895750a6613541008fc680fb0344859403981a2040435d803900f30cdc832403980fa124426a895311d22344a8d853311da261447587cb01a2021411b862301d6021411b862302021aec0e4800309da01f44a988ed130a23c450f80570922034404282370072040c03c907d0236063c4e0815f03f2008420c8b792829040600180d10df20402068c235010b42e404280d102150216042810b0012013c4b38665093629a42398511215e42e425984af0006124436d813312a623ac474890f0206430460084ca8267000c36d823702924404310802e8257223c175410ba17204ac22d810a825742e4095849b09aa3f1c0d990c08257106c004410b89aa13d447587cb27f642ca042d063010a1aec0e490b3010a01f424880030012194c36d823709aa013c332849b14d211cc259810b1d223a2c74690c927b2254c01c81030ef6039c47888e91a8e57c484190f912122344338826d031e546c34f853521fe1db42ae860d1bf6355c75385e70f42201a085c95311d60024534851104a64302042c07d0006002436d808520ca41c44b3819f20cd021603e8491000608dc004808501a242e2080c12b21b9034611890b2810b11b4329804f12ce199424d8a6908e63a7487d851127b212cc0738b2f220101f68318003001208dc06886bb010a01f2073c6210fca4f72068c003046e002406886f900f903464b3810b1fad01f60e48e7d1cfe04cc7e6403180fa5812001d0bf01ce08dc004823f01fe000c01880d1091612445df903326d10346068957d11da261447488eb0f96) (ReplayFast.packedGroup 6 0x4c7441c88bb0df2010c03883350a3610bc078833f25a24d04aa8800b00b60dc219fc6f9050a49b2176d26724de49ac02187a70152298c41b84ab268a0bb219bc6f925f10cd6909911f050a488a198d245064f1094183d3f705d1003615f84db00060c1c86890d521420124383888d1116287c4238873263a23c49a084f5001a002c1948c130bc10c1e15f84db00062cd427b803f015220e44188a1f128e4c7417496132682109420e87fd00b601647aa8f57060d0c8e15f92628643000c874914f242e155496b41898006431494791390c26062218cc04d000643947408e8306320c8451d90ea8643000c0d984db20d10c7617d8a070a2220e429b95e0861f20e425589f3061e422217dc7a7140e076441b84ab2bc507de31081350326057c17d81f680e704d40399426862f15f414e431181f60ec418842d99f0a0b62188c58301c2548c9ae85b301ee03ec21a8373115e21443c7430f8a2216ac74389d28617110421e836a85b30b6496c43078dce1b94438862b125a19ea182ce55140d0c060019236847308e4a8b42fd800641a217dc1350c46057ca95882713263e2c1ed406f86ba0d6c037837485e7000c92e41138af215dc283811285df135c5af42ed885e146c9d742dfa4de000c93042dd8c0e4972100c3e50401087e091821e85b700b410542d98d460afc2738b75066a4d044ed89ff222a584c371824d2bae016420193e8859f14445344169808605a2164d21906524a9a163d6e3109a5a6a161c23723a90b06021817c857b10e4203883a854b41ac3f5879506a50a86998853e8527000c85a428b8006497a0cac0c90c46509c09a82a1032a0a2c0fe42918006405a147c00324990666001928281d303243f89639033203a2145c391089109bea72934b0e0d060e15f84e30faa018ca72955104fa20e4418827504de287c4a3931d05d220f43729115083a1d84315867b03064fa2144c6f90503000c931427fa9ca4d1c8894279ad1a08f2138c00324c909ae0ae8156805f00bc91b426384c64992132d2450006490a131c00324dd097e0f081e90ae5095e2a1822484ab079c129c1f3033d094627693068487166c12a422589d60892105c0190415039e2cd80e682031354080423f89a2103a0c2c657030908ee3b58c7c846b134455c423383e6095a118c6050edd08a6309860d25a908960cd938481af012c44c8b99171e035a111c237238d086e6d98d950fee36c2105c50d02250826873860d21c5044e08985468287050c104820b0856475210bc8b90fea1ffc6be4143828638348ed421190ce316c751880518c9082e308860923a5082630c8a3f0c1a4772102c607220908066c5924483a730dc61283b1184d071e68b8d150fe6344a0e1cbfd05c62fca0decdb11b5e20046ca41a7917238546ba419f8e260676a578bf71a7d06060d082d282ef30447d18e0f0fee37aa0a5cdd11ace0b8c6df4149829237546ed414982920ecc1d88dd6829337341d78dce82870d0c187414187da0fac1c19370826706743f485fc823b04746b6412d984a309c1d68c28825332fc4018cba823b35dc3fb8d78814f122c9fa96ec81030204053410b8c320092084c6190c1e4b82081c7ab1a6503be19480ee8203135c26d914c81e310941da40ef843603ea06fc791068903463088f4080ff134419d87590f7a174203dc179030101e60ce894e80d3145c28f82c880cf019414d804b045e54a2017c003247100a6a98839702b5009621682e928d2071a00ec7250e2a14c2004d24507865b6c8db40038006255401780090052007401280ef203500be014800309aa00fc135401d805e0074014901480a3099463c402f92aa000a014c00900f20a4c00184d500d200bc0148a2f00ce08a40b78237140e20c498e949d007e0c1c182968b037a2ff2017c00900f2000c0178229046e58bc0048079005e28bc05e800309aa26dca8a915e805301e4014805080d301e4028800900f20a9414980030052127c33295e1173256642888a7d064a046c1cd402980f2000c014882f09aa01a203cc4d500f2127c00486652bc20a6c03f805d000600fc054883111a2040441988eb288605c403d966b01bd01fe03c8009145e01fc00184d500f6089429d913a80f708dc03f84d5000601ec503407f80f2002400184d505be281c245883110664c7446888eb09ee181403f805d021252740b8829b0cca2d1caf09455095e12cc08085fb01a2037e14d8135165615dc71e8b99124208b41e8899281a30a6c1908a2f015e08dc06b8615267603c497f4031940e20dc9a2883913e600c4082407f8006281c41a8b7109aa0b7c2458079001228bc14d86652bc2144403f803f026a034408180df1655040e26a800305be281c418883311d600241128665168e12bc24595e1053628bc27b860511a204d4595805301a20404a93903b22b50406299854d075103461c6802880ff135400182df091601e400486652bc2144414d8a2f140e20cc47584f7106a2dc441c8a1f046e18544db803f00fe034406fc0652afe46fc88840d18cca57842888a2f009628dca26919480ff08dc30a8665168e12dc257829b2bc20c84517915f05365154025806505de2cac51b8131027215949bc807f0d3e02de10481430d0901fea3880b715b901e601480090006027410684d508ae0a6c01780af00ba1abc012848b00fe)) (q (ReplayFast.packedGroup 6 0xbcc85f80ff0072136426686a30c4614a4ae1849b0c6a1944330802b175e17243cd86bf126a234485a84912a3614cc348856e820b016c08282f30226000c5a792608227000c14992630d46126c20f893f15fa2ad2082c05b05e6041400181132256000c096811525bd04b602a820300062f2c08a887523090456ae1863501e1044e00182f302262d3c8a74113820a0bcc02a828b02260c0c11b41139796000c5a788752305041617982fd00aa000c87590e7267608dc5e5907f2ade4c7447495d1041243b2078ce4715690366096869103c615e206bc04f1b1e19642a5847280c3126c8e0846e80b70c04030805a819718540918f428157110c066818f03ea0b2c0978ebd004258fa030c29300062394309926480b71bf41404039800643a2018d48b02b500a60068775003f02ac0188061285a007c06b805a803f018400693fd003e00a4380829b0cca03fc24f94550486188403c803881230b648a540298052000c00693fd00c250b4048925d093e000ca168183063a454a014d25b001a4ff4030942d093e00a4030805d09c2281c418931d11a227fc992949d056a05c493680ff001a127c09a8621194e090c9fe804d09d201e46d593750bf622743f2854304762eac2a091c10ef2089a018c00d093e4ff40184061801a127c9fe801f01fe04d4030829b165619940ba9455173255fc5a3803907be0f1c25984b50e02194c19c4061801a4ff406580ab00c2040411495e90006184c30392e0815742dc02dc00d27fa127c9359267063a49ba014d15722aa0c748ac401f803e032c006401f803e09a4006401f801a1dd400f86f9247e0624919805b001a4a4494990c703de281c18782fa803f007c00693fd0eea1274018802880c31274018c00321da0c648744029801a1dd49fe87cf093a491487790f321ee1eb42128061248a0acc8518ba706520c346c4401f801a4ff4380801f000600349fe80ab0eea127401492a3249606cc9244029801a4ff4030800d0eea4ff43e7801f000602ac1598091006208a496d8029286d024619092e4803f00349fe8061001a4ff4380800d27fa0acc92287750f9e007c0148cd3020a4bac3d492ee8053013407f849d026a1884653824300f20244274877502da073c2ff8a5f0051007e006877527fa00fc0548837268a20d45b8883910ee27cc922849d026a01340789357003e2594136869b0d2a044c4e986050a220364077921c81b3120406c85ae81e300343ba9267001a1dd49fe803f015220dc9a28839143e1f3c1599245093a04d402680ff020a07a40f38ca701e236ac136868f0d2a57ac1739355021a0ad425795f4820b349c66987ab066d03c600681350946008c5ce93fd093a0134089869113a61444082926a81d70664942405b8f521eac94b400d801a0c0402d40e98b0654e4a8b40d7800644e494784db0a75016e91c800d801a0a3c927800d801a0a4c85b800d80b60194064847b0019016e074806900b603a4006829b0006012c191804323c602a42458831263a559c0298b8e80b7016c03480e880b703a4006805b01ae000c0218aa70c0a03fc09a80f1022a4e34075819102e2425a06bc6f900860abc8f18aa70916181414d813501ae18d43488a57103503a689680e924da0a1492d40e98df2003402d829b24de03a408ac1630ca60a6c02580ff026a188c250816b01e22cac653835f271a03ac0118c2f0cee105c08984af096a0552078c1350c461284653803881d3010c93580a9107222ec1579245084a1ea40b48635047a0c941de400d801a01ce147924e801b003414990b7001b016c00680c900e603fc074400d80b600340788003022a59ec8f4810100063124932860d24bd0456380805b001a03c400191e900b60034078804300061be40548835119220e44f9926118ae016a078c16323d6045437c967b24da49bc078912c822b49ac3208623047100360ca8115001a1c0208ac043015220e44f980030df247a49219261022a49920cad245032a49b419a832d04de49ba0cac6f924de010c054883913e649ac8f581158c8244ca074c1350c4606542508ca6801b000c021800d223a486c9009219057e0c9a006c003015220cc475883516e220e445d805b09a21284006915322a24504ae88425065218341de914d0f3607dca4196272219003602d84d1154e03a4006827081d302a441a8b71107222ec00192a725ce0b24212860d077a4b7c3cd81f72906589c8c240738c4604d407f81630fba07fc21e9427094201cc08a88fc80d3000c895405b80b601a40748003255503a603482ed285a016c859800305de4ab2034c2ed03921be4a16805b040a019406480e91d72115409a8b2b284e128434d8695045243947478e8b21f243f487f90a5091a1f541fa8b7d1c02380c64988eb11d2190c31d83810f9604ec3b9955700d22562114c00325b648541148c48840b0bb40e4805b066250b437c82050f9a5194470433180b60bb40e486f9285a22f4001851b2bd213bc30992e085b302a4418931d1072251c50f8f8105b24b5a176c05b00060bb492e42058c260812176c2ed0526016a176c05b000644ac0c1c4db2bd2184c138405ba49e49bc02d90b7285a49a493386092129016e85b82ed24de016c32f829b0df2128406b926d054e0cb4198405ba4ce44b4937805b05d903c60c1926880b7545c41a8b711062) (q (ReplayFast.packedGroup 6 0xb0600192bc8567000c8e1429380063d92148c00325750a3e00192f28517000c825428980064bb2140c00325f509c600191b684df000c8ed42698006474a121c0031e4508ee00191788473000c8b842378006443a114c0032319089e001918e8413000c8b442058006462a101c003231107fe001919083ef000c8bf41f5800640620f7c0031e39078e00192668387000c92d41bf800649a20d9c003235106c6001912c8333000c936419580063c820c8c00325a1062600192cc8307000c81c417d8006484a0b5c00321c505a600192ca82c7000c946415580063dfa0a7c00325a504d60019044825b000c82641158006409a085c0031c890426001921e820b000c912410180064672078c00323d5035e001921c819f000c85140998006488a044c0031df501a60018efe80cf000c86b403980063a2200fc003216d003666b85f88007007c37c82810526000c00680f10525000e00680030582499200fc00324c2007c01c899d013201a200fc0990526022406780d7020200e41708029003e000c7b08065029e281c41988eb1eb24ab407892b12cd2019a078c0f1140d040606b801f052602240018099019e00e4032920529ca20e441b8833143e21a44758f59255a13ac08592b281e320cc4758003003e06c495940d78072007c08280898132000c00f80390112450a04cc29301e2026402180d700720b84080410585c200a48d240f186020a4c04c8499046e010c06bc00309b6499430c968a819f007c894400d801a08da065c6bf26f6119a04cc01f051d003601c801f001a033c01c801f0132003200fc01f0df2000c930829301e2035c06582f2814f306405340f1807203c4080c029046d03c637e801e81af1dd401c401f80721dd417980d7046e00e4819801e81af0a0426c86152bd20a4a065ca07106623ac30a84f7094a129c01c804d2512281a01cc0390521029e2ff85fd0b32166c06b409194d2194c9ec4039800642d400180370152045441c883313e623ac0658039020213dc30280f10936029c26695c30a5218d4328866100561b1c3cd812d0b92053c5d74039814e00dc054883913e604540848039099a570c29486352caa520a01cc1050072032c0538037015220c498e80030d76024420892e72726454a084c0a7006e02a441c89f3022a126c08484cd0a5256bc795410985e6029c01b800308224992065c037022a032c24d80a7015220cc475883913e6000c07895c30c6a194433086c70d821e6c25384f7025a0424111412d899a14a4311802b0b923c645d740f1815220cc475800301e2029c2088c4325a903c600192db2bca4b82065c1050072029c01b80a91072251c4f9811500060b8424d80cb041a013c3328601177e11cc259812d02aa036c31093dd0fa2058c35194812d9203c426c86e10e760ae409a4163822a032c24d8bbf025a029c01b800302c64b620aac511020a00e401b80a91072287c0aa96890336188411282b50a9e4fcc174415589d6041401c80a7006e02a441988eb106a2dc4001822302aa574407884bf056a031409181a3289a46020aac00325b218540df412d822a032c027849b0cca11cc25986010a5a14945df8037020a00e400182e1014e194c09680db1da2039c0c1872e825b032c3298115009e126c3328473096a12cc5df8601020a00e40538037015220e450f8003030604b42088f8727b2039c11181552ccd04b60538003006e060c2758f9725b604b49ec4155998a08bc27582e1056a2b749a9955f034606a4a37802302ce091460281c2819704540828039014e00dc0548839143e000c0aa81690446032c90c960f085a4b9a065c10500720b84053811502aa05a400182230936028c01b80a91072287c4f98f2b02d60ad456e817101964b6c90a842d2c1d05a624d80a3156a20e44f981691e56039c0cd86212dc200dc001816b056a5bb400a806d0306519c0be84b300f204ba0c1cf8308223e520bec023002a126c6d585410ca23f420b5c037000624e490a8411243505a624d8003243224e415a96ed002a05a496c84cd288105a601b800302c710449734155814e041401c86bb05c21b6c38040f1927203c455a883913e65b2439d8947143e000c50882e704e604d638695d4814f000c0539016825b1f940738237019605c408f40a7800649840538b4f0229029e08a89670df2029c4628003216a47a40018c4905ba497a053c289020a00e405382bf000604b449c91e8825b4e4c98e88e909b2000c872965721d9029e001912b020a00e400190b5006e045432e84d9099e0b84275849b08e60054053823701b626bc9a984dd2429029e267800323d2136449c82b5014e580208ac105051d044eb4a85c8820b000c80b8105022a0a4a082c10502260b840e480688227000c80b8003022642d208ac4db0fbd044e00186f924c6124c764410586021bfc08240878146021a082c00300720414930407b80f646b2082c003079242d201cc039060103660b1965a807300e4148405b8a521334a338ffd183d00e637e828f00b603fc08282f3007203645a78037046e000cae1863502264b8c973861912ba129cb454113835605f497240d9969e0a0427880cd179614a431184cd2b86126c31a86510cc211c40158baf002a4c442e48ebd02c60bd43f080f105620364924403985e62d3c01c8237000643a40d590ea8073) (ReplayFast.packedGroup 6 0x7640f1409f813e01cc05980af021601c40e6812109ce0c8c15f8faa816702bc0858071039a02ca04fc1c30242139c08580af013e210459c8073091e03b6766832c813f115c35d81210216015401f809f130a23240398287091e2facae2812701da04ac4094135891e01ca095c285102a553c3a082488243003c0cc410b83ea03568198028812f539442583a480f30e7c00f4077879620440b3406f89d63b72028c0a300a1005e32f8c54801f1be419b8121012e003c0bc8077002e05b4057806f026a099437c82b10f9e349a037c49b04ca064c31084e90df2013c534866508e612dc2598a8500de065c03c8091048a1f942fc87cf077e153c2a68d1b18fe34cc65f819d00ea04b203bc18b001e05e400f81a5007e0eac04b81930c42005c0578a07107220c441a8a1f26362614085813502fe035402a9523005e05c40788277025601da0bfc01f140e20c498d818b026a597441b9345263a2bf441a803f0db60b842c1809f04c6070c0ca87a708ae1384182932501c216cc12788e702fe147428a82c50d4a1a9c2604135802e078a085c837268a20c498d8afd013e04d41c6810b030604b42c1935d2a46115c27087a711ce16cc0bf86a50d4e147428a88b4834b02bc04b800f02f2064c027862109d2126c534866508e612dc2598a8500de065c03c8091048a1f942fc854f0a9a1a7c341830b157e0daa0c9c029063e0a320c5c1210471005e04b8179003e281c41c89f3099a14a4a41879b0936570c2388635002e0d943624179803e048411c9433037d054626685292906016c0d6838882430484274800f032618842ce85ff0fca549c2a196e102f21cb437e80970df202448e0849b015e00a406a83c5055a00645fa946708ea05740a8852d0b86099419d81d282431be419b8097001e007c5e581e3037e3ecc131400f8366070c0078121003d003e0d986f9066e007c007885704c505e62ce81a4801f007c00780ff02f207940c58135156a20e441888bb263a077c0b8949d02d1077e13286f903be0bf20c5c59d09d2025c266861d0a52520c540818b06b21d3c01f956d0152122c41888352b82261494f818283cb007c04b800f02f2099437c877502d20bf45038305107205c445d81df9dda0bd41ca83b882f3003c04b81e30b3a18740b08af081eb048c216852e801f003c0d9405984ca14a42668bbf08de0404a10863501ea0ca400380751879003e00f800f00b201ec0bc82dd040a00fc02a83ae82f3139450393bb10624c6c7754059801e016405780970df2007c16e812300aa518c24581790df20dd419a4179899a14a45df84710212006407a826502c2591c3e094cb13c6079202cc01f001e05e42728303277636da007c1b304fa007c0df86f9001e077c19c400f83be3dbc305857d02f213941bc8371007e281c181851d0a2a56c4418800f00b21e7c4718bd70bd21a94150427d803e025c3ba82f30606017492e41cd89320bfc76640978df201cc19b8097003e09f424c80b38386123c0e68951061e0c34a0e80b284fb025c00f8201038639bc0e68270840302bc5488ecc839b00f40548835130a20c4468931d00aa027c270827d293a2a6415d82b7020e00f422a81cd11a2123ca0683f92746553c1f98f3704f64ec204bc1f500e6007c10083370dfa00a40d9809702d2215c0a74097940e20c498e86fd293a05c499280ff056a01741818375012e0eb442b83b2812f281c41b934500520e8c04b829b03c6146ca498f0d0209025e274859d152a128404b8ff51f9e04e40988bb702b60f041b5839d02dd0dd6179885705d9080600f86fd005206cc01483a3140e20e44188837143e4c7443483cd02c60dd40aa82010b2218740a784a1085a599c17582b504da025c7e7811b07820704218947a8403058c0c48201029d0f36250805d264a527418182b501fe05c40df84e90b221874b70889d129e2eac1fe80971f9e00544e4947a879300a40d943c381fe21f21e0c683022d08060bc965880f7080403d421da81e08721dfc7a90f5a0bd208ac02902290ef601482dc877702942cb8352876f2dc4a2643b585c22cfa090c12104710ece0ff814f05824ca41a643b19226524a1d7c0ad094a510a1d6c203024205a21d4d493247d08060b9820086270afc189434f86ae0d3a17bc041226d02ae39580aa857b0bdc15e42c78b060b1a105c6112d95009e013820a84af166412b42db804e0b6a1c9c49b0a810d3e1a7839281df00fc07743a792b61fac3ca85c88457168411543a5879e09921d0d41d11a503d6a728839106a21dc5b88011879e2e5400880f4873f0cdc24c807281eb010407a420182f20812006c00d0bf5000e00182008013000c004439780060eea196c00306590e46001843a871b000c720438780064bda1c2c0031d890e0e0018fa48703000c7cc437f800643d21bdc00321e50de60018f7c86eb000c7bd4373800647621b8c0031ef10d9e0018efc86bb000c771435b8006423a1a6c00321ed0d2e0018fb0868b000c7d4434380063e721a0c0031dc90cfe00192208673000c9674337800649aa19ac00325e10cc600191d68647000c94943218006125a18ec00325290c660019290861f000c7a3430d80063d12180c00321dd0bf600192ea85eb000c97742f380064ba2177c00321e10bb600192f485bb000c82342d980064ae2164c003256d)))) (q (q (ReplayFast.packedGroup 6 0x167454a8505106a23249b093fb0c6a122c0e1801f1cde07d40018ee71d9e523c704805d1756105408f405d80061a7c13182bd206e1b2c364855d0c2e086a023c29b06662caa019c01900e61bfc014c1c903560cda00cc01100e6066409286f9133a07240fa9313067205ac98981230a362ad4786842f073620dc0be8635064a4d1414a959927a655fc7178188802301cc0088125003200a428d8019133a1be4019837e805307d49b1805d058d006600c82270df2267406581f4802308e401481f500e61b6c0088511003e00ce02385832a2e02b4a9d883503760eda014c0730386123c9b140258352031a005c00b030d006600582368007000c09280330023049405e80290172007c00180732a2e20dc434883912120064132819903de06cc0ca8011037e098c21186110faa082c06887a50c9a0c1c0e5880d06fa0ae45e140118032049405e80290022059405c801f04ca019405a8263056a0c9a00cc011003e00640b0800300e60394092951710624c6c4ce87c309a208e4a469483037d0066001807303c6049405e801f002200a4032899d0032059c01281b32a2e20dc9a2941901e206fc1538092804b009408d80b9003e539441b886903c603947138262804b02e400f81e3024a02f4014801102ce0394a728837268a21a441c8a1f01fe090c28d94072832122c0df84eb0346167401283cb02b60c6c1ed4025817204940328c871a96098c0dd8024808310b41314019803e18d421781e28023007c09280bd00220994020899d003208341548ccd010a0834584807f14665084b4a40858a36078a00cc0b9002209940208125017a00a44ce81b301e2108c32f84a12b5100460018073024a02f401481b3024a02f404281e301d20194a8b8835106e2dc49a28239280e506424581bf034602d42ce8f0702ae006406e839d00222db4a3f4085824a26740748085047103a602080e901ca545c418931b291a06fa074c041024a267408881e300e203a2088c5912d1d039609280bd079102e609081248127068c05a859d0222103400b815a8083000c03940338df226740394027852e0444355823c80074cac02680270006274c24e847119c212bc25a849d024a18d4019801f00820d240494041808202a441c833713e652040cc4093867e520404c408b80ca02f420980b916da024a019c04d00ca514405c86950125000e01384170ece049c09286fb175604940138767017a00a424e86fb009a11c425783f70172338415684b313a6105c093877500ca128ca3d813926e2000c0d78033011603942b7408b824a02f401486248067049405e82ad082e00a434494e9118e045c1f7802d04ca05bc10c4003882e049405e8029034617b42fa93d102ce15bc4638002804f049402680bd004e12746708700804f274c09280bd0df20ab4032930b05a218c424e812500ca028c026803301161dd423880950966049403284ed01824c2c16980bd00521a44379868114de17fc01381431a9a36cc6d78d950ff60bb2045c12500ca13b4060804d01161a5423a41278eea049405e802900ca274c24e813109461a5c711849d026215142ba4125801606c2024c0430092033a046c09d037e0654131813b085a082cb2c82eb05d2072c3da8275049602344b44121817a00ba002c0a9000a01041048147021103a60708583008e146c50380e907e220c441a883726362dc49a2831126b1044ea4682388203146c16040fb900637fa076c4c50d621acc3648fec81bf3d2c3db86cd046a21f496e40d38c4605ea058c87d016221f4334811281974c4c0fb40af8afa06fa04fc101044609c499e82b28113123c232407b999e098a02ec6171199002e005801e80ab206c55180f8802300fca01400f847e508a005c1210016004403982850385002e00781990016015202cc1c50abe021202ac09f0365002e01786ff002201cc19b812700b2281c41c89f3106a015402e8337290a002c5b8803f015e01ec31e80891d9a058a044c461064203dc07d88d9024a58d203dca07107227cca40833680ab0c0c0df833709ce281c418931d267202bc0768059140e20e44f988351192139c418931d267200fca218171290a1a8c02a8837268a02bc0938265065a07d4078829f04c601ec21781e30c3a0584065407b8c6a1184820949303c5016e3b0876309120de202ac4e700aa08e202cc17f040200440394055807e5112008c05500224ff40fa4055801e027c01f805500b2016c03d81230112026418e82770439022602c817880f7003c1b9827109ce0c4a02dc011013e290c245959f0365016637f8011866e048400886a303b2098a008c33703c6003c3ba95c30c6a0044800828a8023133424d852908e20064ae186610ca218d404f84f1001e00fc02a801101320404044806909ce0c0ca21810902e205cc02d948301be0822008c4cd0a5211c400c809f015e1dd40698ab5107220c441a89f310ee4c745b8801101fe016427386a3260a1b143cd94832c8e01ea02cc00f06e60d149f78fff051d0046266826500b2048c008409f83061bfc04f83368307042c0bfc12102f301540179409268104ae19f8bbf05f9027e090809f024f096413140b38936133431195c30a5218d4328866100561aa4362409f8242027c503883913e6099413180b305ee5b243cd8c5903c502ce0908263013e1a8c24d80f1177e) (q (ReplayFast.packedGroup 6 0x187c0fa80470336188460c801b06024f7426296e101fe13ac05180a71b5a035c00a827713f5006e02380410c424f742cd80ff03365b8412b818d0e02193c60c85fd0a6615ec262814d285a07d427580a30076029c6d68061002a00d400d851127b25bb473082b50ce200f4022816b019e015c26f82770912235c50f82e6808b15ec0548839106e287c9a285b30b5e4d3417482771006041201ec28103220114113403b808e066c02086211832063438086bb0bfa14cc9ee859b0af60534b708257285a07d407f805105020644113837f0522015c01b803b015220c441a88d1130a232401e4051803e50b40fa80370152070c024c83111a250b40fa819b0c4217f42998135134d011e0c6802e808b02641bf803b8076028402b845701525034418883505222dc48e080610a22153407080452a760fc43cd8230807b00f424789a7090e2eec2318465049a1462020c0ff0c42011c3f2819b2dc2014402482570081011e0cd96e100a201249ee859b0b320106023804080a31be45f3804f839201ca025c10d07ce0992024cbe70df20724039819b04ae039c07f86212dc259a4b7682d1025e0124a3390371831012631096e1003647042648392808f01ac00a802103361884b7084eb026e011c07f8050808f18843f481331832155c38c4041804600548e08dab1fa20e4a018c12d000603541374005800a200c3fe8d7e805b199402793e080530a040a7834d0d46115c04e9326804f123ca03402584c6182400c81be80230ef400882dc803313ac092401789d6083a008c0bd024900166b887f51add000e01481f5024a019405e800300220994002801709d6068c2ce80b500320094039899d004e0b5c5b68267005a047c01881c510f64ed42a6854b0d3d00c62ce855b07b600c2016c59d034613ac39285070fda180a013c59d034613ac0329675023d009605e84eb00ca128c08f967516d900662af854f10f5005e00f81f5024a005c4ce801900e5005e00f8005002e00a40fa80030a22004413286bb004a01cc0248063017202a440d954f107220c441b848b143e24244349345037e4f4c0f1816100b207143028027050210b4b2c82eb02e209b41ed930e804f01cc22a80f10c860232012c01f03ea00663ba81e303ea000c2888018800b00140f18025003e07d43ba80732a2e20c498d8113037d009600281e303ea04943ba8073133a134400180a309d618740198591041e1ac454083c2800b007c00b81f5000614440128397000a009c2d74005921a245498d8afd0009009e30581be804b07d40018511004a01cca8b8837268a08e4a63861704c500960fa812509d6005c01480a300061bec292803f015220d441b8b71268a00941c282270412020411482f703fd00960fa80030a22010200bc01f002e07d4092806523c2009200bc1f5024a005c4ce80730eea00a40f180030a22009c1a2838300aa0d2a013c01f005207d40928017133a01cc3ba81e300061274288801104ca00b4ae4866526aa12cc0df804b06ee019405e81a3016a523c16b8b6d004e09848218241078e055a016c1f5024a005c4ce8073093a4e640fa812503420044132839d133a01cc001804b096611ac0ad8157005a0a6c821401783ea0c54039801f0052000c288881b0c6a553c245801104ca0a9c02581250146019400b80b7008d01561d8966c8053007c0fa8003024a1be44ce80730eea144405e802906460c645038837268a0ea2014c1f5024a1be44ce807300061dd4288803f140e20d441b8b71268a00a402a82fd008208a202ac1f5024a1be44ce80730eea078c0fa8003140e20d45b88837268a00a401f851110ae07fc020d44d298e06ecaf64029940e20e450f802903ea049400185110df22674039877500b900a60fa812500ca060437c899d00e60e44276859d034602d454a82b505a251ec251826d00820b92012c03f00061444054883516e2513411c401183ea00a40928003002201ec00f86f9033203c40db80250916290c03980b92a2e20dc434883516e2000c288881b0c6a20c40218063013a115437c84230096049403280bd07560a6c04a819502360154a2680f701f2072c0e09379040e08e4071832b02e24c3c70b8c85081a02d406381bf09a60db2012c003004a000c288954f003d01ee4ce80258a5201ca008c02901e20094025812500ca02f400183ab036e05bc03d8073133a1be40f18011095e0304724935316da023c045407b824a02f41d5831512f5009600f81250006144405e80250632281c41b9345199e48fa012c0030a22009402ec01903c500965038839143e108c1d581b702de00a4078807b0096000c288812500ca02f466493b900ba009411e848b08d2553c039407b824a00a407880030a220eac03f80732a2e20dc0f1934500f501fe05e8315055d00962758065017a017404a81b9004a2c6202ec4eb04da0e2c172805d088d00ce0518436805307d407f812500661dd4039899d000614ac29180290486508a014c003005217141d58125017a1dd4039899d09a2083428882a90db218d440d801e805304941d5802880bb0ad4012403383ea0eac0db816f024a00a605e820d05520eac106800311562c22008c12500e6146c008801f003357240df401180e6004400c803300520294275859d041e0d4c039805d2a2e007a02ec6db034601cc01486b109d6) (ReplayFast.packedGroup 6 0x1be435d8239038616140cc4043805e007c132800d0b2e00c45a7800180e6018c04d86f90086123c000817c8087553c9d18741005e11540008517041202641b38109190a0852006c00d0063042c075400d81fe03942688089006200342948073003e03fc07284d1011200c40068511006b2ad441a88c9006e4e9c0e1400d8136007c37c84d10b920e9c369800d169e367c039811b2a2e20d44c28287031206440a787d51a9a016461c403189a203fc072808909a600bc04d801f0df214cc05e85cb0b920e9c3cd87c30d9e1b4c5a7826500e6010c0548839106222ec468800d006201c40f881e1006a10940a7848f2a3500d664182131b2500c66168c3318721184a8d818903221f540a7400d8f861b4c37c810b000600c40068009010200d41b940bd8136148c2a3836106aa153416d86f90fe203b40858031017a01543e186d32d1a171410c826481db134407f80e5011214a429984d31102070c00f80372a365004469409b81fe134401985910c3a036407240118d3a1a6c04d400f98a61a4c34686990d3a31846318c6518461cd43398fad04ee0b52003c1e700a9000655a883516e2261441c8877065209dc000800701de11848e7400d8df2134400180111dc20d0416180330b2200342a1800e81d7000c0d940e980e2024e001835a80e301c4049406f80e201ba041c08303e9039e24e81f4809b01340fa406780ce07d2032c06503e902c626880b0819b134406640e5896a03b203bc07702dd038e1a8834e808b04ac022400d80320032070c05b04d5037e035811881bb022c37b40118036004206dc05b0455036600c8a8081ab006c02e9164812f022c04b40d180060cc2030d4c92c720182022c0af05b101060578072800b001408e402980520112019c0330249005e02080170249027e014809e819b010406f407780ee0492065c0290c5d032602082a48027004c09240c784a20492004c02900110316020813e818700a464f40c180820cf205fc041046902f60148432817731e409240b98052158a05bc029081902d61178124816751c409240af824a00a40e440adabce0492055c04106dd029e0209502814b541c09240a38082506a050d3ed024902760618124812f01042934095a6a60492049c02901b5023e9858124811b031c092406d80da0492035c06b0249022e2768124811301041a9408780521c02042c02905ad0206014844c80ff00a4227407b80520aba03cc029055100be014802e80df00a4151406580ca0492033c0c902490186062812480bf0304092405d8346049202dc18f0249016605d8124808f011c02c8c991006324202cc7f50ffa323a02bc36906c606ba02ac17700aa1ffc3fc88051be9015602a87fd1006386a02acdf10fea37ca029ccb1199601d46354051855a00a637e802880930e5c1798589040500a601486ff066d00a60148457038500a600f80510932012407f809d0052281c41c883113e6066435182152dba08ec05982028093014401dc01b037d00a6092805100ae049402980510dfa00ec00d88c5017a07d402d803700b2046c02482f524f604142be8097005214440808b1105bd0126092805b00b200ec028826500a603fc0c780cd0596006c02a812f059a03140f180250091016e01d805104ca1bf400d8301069a0dfc17787ab0dfe0dec88986a314a50166131812504ca014437e803b031e033402c81fd0c0a012414482590dfe0bf2024c12500a2006c13280bd03ea1eac057804880b30494028801b0076014c132805501fe063c06682cb088a10fc1b5806b05f202fa02ac381068609fc0344053824a014437f86fd0076006c05e81f500a658e4178805500af090c0554055803e09943e78037015220dc9a28055077e36f40cc82630faa06fa02ac2df05fa444c19a4053824a014437f818f019a0314257802d00f100ee092805102be232c0c780cd05f200ea028c6fd0332049402f81c2809f15f4024c0372b61011e64b8c950fee3232022c06f024901060518124807b027422a813b11a2138c0218057091e546cadd93a71e6e14d4339851f11b900ee31181fa806b1f546cd401b824a007c0208199031a00bc01d8035285a07d455a8041031a00f400d8073008a070c22a8835119220c401b809d09be3fec9d3401b807601cc00d803b006a50b40fa8ab50082063401e804580c6070c2538835119220c4468803700ae0224a0693a700b6144a00dc26300361f4401a803b285a07d404e8ab500e6115441a88c9107224244a38831006e070c26f83f9274e228437282e30b4a202a01ec1c905b20b0414880670f4e1a8c110403b808200d4275801b00761e4c051859b283650b40fa801f006e02a441c89f3066e098cb368198807700d4020801b04ae50b40fa876701fe1fb4b3a80150046014c01d94670966133c11285332382126c23a851127b218cc338803d02d6053c17d8338807b007c55a883111a2122426f828105f60e1a01dc4b528cd00d600d8767008213ac051803503c61644a8187930fda59d400a84cd0b2213ac051950301fe095c2949483001e11dc06c8bc6806b007c01a803b031a0c6201dc03d008250b450b8533031a0c740b180eb01fa00ea01ec0ff1c7e045201ac03503c500ee1d089a6806b0b84027804101fe021a00dc041285a187c0fa801b06020a240b48037006a01240544035a85a))) (q (ReplayFast.packedGroup 6 0x1400580172c72200c6e440178006006c0028011001658e467281e91b89002e0018005002201540f48d4080070004002804500ca024c02580030032008c1348ee1068200c40468a07056a20e441b8947268a002c3fb88030f4e034437c8373002e01ccb7184a50555005e02680e719c2133c2398525002e1952005c001000609a40498a07106e4d1441c894700ca012c00c8023011a0ad40178031083a1094004803f06823b842ea800b0ff62014ad885b5094a12ac28d86e503b201cc1b980d1009a039c060400b800236e469f8d5b02ce0f2c09e8ddf0016217c456839929fe1dec81b8e1a806b0114032804b0032008c04682b501264d34017403180ca024c017804b0032023450382b5112500160088005006a076c01840358022001401a806703aa07740e786990076011c03a81291971011e63f8c73100631da01dcd1b1a12200c68c4035809600440028071004700040b8800304d20354af68092800b001401a800f00461be483587eb28261e5401d8047007900ee00084cf0cba2c444b380a30db2144402b801f00f2057401e8049004a54ea011c00103c6007c01a81bf000200d400289e7005e0044007806700462ad441b9345056a20e450f870704ca105449b80e100920b9c13b80410c124f8ca9d82cf067d008e043803500820014047806d00d6008c00a876501fe1a6437686e90d2218cc23a877927b21f9c35c4005800a00d600d800f836600440388002800b0044002803500e2021c34c803b001e00f402b8b11008d015e2b289d0808f00d400f8027804e15f4304909100e5009e1648027031100ee00081e3037e004401a807103ce00ec304804702060992023c005083206fc30480350d1603fc0438691008e0834008807103ce00ec3bc86bb0eca10f41539681017602141238d351a6634b469787d50f464c22023c02f003e2ad441c8a1f2c1e03c2002c0110df200d403880410eca03fc34c8691000a079c0f6805300a201ec1e880b502ea0564185854d01bd0016348869901fe1be4020808b0eca004403880050aa615742b5877908ea0054aa180b3015900160008699002201c4007802f03f200142b2827702ea035c028825c801f00440f081e9000a003c023404b806a01160388010806b042c01a403b800200440f9862480630e3c065400f80ea00c46f3800f1bd100c60188dfd0ffa3812018c7f701f500a610b81a6802300bc0088031007a00a400d810b003e00dc0548839143e00ec61c80450ff21ff430487f5186a30a4b078109186e197c34d94c4808b00440188029003e00f400d803b18722fd40178c3103d630a421287f704ca42240ae839680771be4a0989e700c21fc44ad83512d02012c05c9370805300c437c8011000200ec01484ac807700043128143186100c600081e3066e00c40d98857003d00c63d3803b0c1215f4844801e802300f4018802f003e0114018801f0022021c07f807b00a22ad441b9345007a015c9f1803b0365015e04e83830662031c220832f0532038a008c011003d011630b80f4802301141538031156a20e450f8011005e1b4c60580f104ee583c5f988010d363022022c03d002209943d586d318150046008803d8002078a008c01f002206fc01e8609008715f4a9d851121222c44039403d80f6007c07f83dd07c60f5c01e8087013a0044018802f156a30fc6238837085a4d14586833506860b0c17d80a501e604bc5f7403d8022010400687a7066a18242be953b0a2200aa01ac001006a000c161809304d2281c2be8837211242449a287a700e616bc068804d01ce051201ac0010216050a019c00102161892015ca6900a10046000801b00ed003600083010f4e0dea000c001001a021a007c7f51bc5003600080af00e6133400680330c3a1a842c880d904c6570c0a8800f0c6a25741a3400d806200340008071015e01cc29484cd0116570c24d86510cc211c400a809500be03fc37580a70776015c5d7400f801a000405780732b8618d424d802f0062168c198837b043e0112006c00d01fe14a4266862301160004ae1849b0ca2198401580d3175e025c0558bc6801b01cc05780018002188c07580010c462d3c039802f0136007c37c800d06ba088ca8b8373058650341fc8831106a09cc4c288c900790036000801f169e01cc302802f0246281c7378837029e21a439440018002003408580030681003600087670eca0d8c1ab800d00fe01c4108834a801b000400691bd0ece1d941ab809b0df20d140aa8343069602e414987d5091e003c01a805500221f0c3698278806b026c1a187670ed608ca007c001013600348de81550526123c37c834506860d2c3ea802f0ece1d943b586bb0422305c00781d703a23202006c001001a042c00f802f02aa01a45a7940d0525003600083410006007c0008341001a39bc0aa400d969e01ca000cb4f00e6000401a81850ce2007c018800d156a20c446880430b2612ec04d86f909a21a3434580c9118a043c3c285b7033e053a01ac001008600342ca84bb01fe039405f80cd016100065a7801f005e00c40068597006a0004132403580861f0c2e685110bde00c40398035003d010e00f8031001a165c2c9859501fe039404d85bb0b722d3c0399517106220d498d898500863ebc03e809f1cde0624a4681f68087007c018800d169e01cc2cb8043041a) (q (ReplayFast.packedGroup 5 0x10c0df4005803e01040178009085a001c001826d0022021c34e868f0d361a540058067002614440028ab5180e20e40288a1f005a12d400640058002006c0024013803e0044001802f001210b434a869d0016019c01b801b010e022c3478041000e09b4300847508de005425a80a91072287c00686f313ce028402883ea801b037415a82e6800b0014024800d05fa0a7419a400d80020bec0f1400b80020104008807104d20cc40418e1f05f50026001826d0022004c004800d01d2002c6f64013800600bc136961b0022003407481e91a290026b0d802e800f0004003800304da00bc132842502da34543d5961b0601001e0008009000e000c1368011005e09943128033084a07a468a87ab00260c02004c01b00ba0022003c01700ba001c004c011001201c401840178096001e001801b000e279c34d8054800f0994003800b0022019c0178425000609b4009c8cf1569002e000801b05de18241804007805e099421280031a1e0524b51822d0379001602d801b02ba036c009400380160044001849b0036001400c80870116001c0f381e103d201542bc85770de614942a3806b0141001e00380110006001400b819f03e6301a00bc01100060064043800b0936001c033802f003600144f386ed0d3e19946688cd300a6050440081ed0769004e4f387eb0fde054c0108012800f006400580030036001424d802901fe021c00e808b002e001c37687e70d3e11ac0624007800600140088007033d005e0088003010e00bc00281e90072005c01182e300561a7c3778ce50a12339a01cc6ed0d3e00ae33280508053002c00c802a803b00042888087003a0e0c1c082fb0071007604880508033000400584cf0022000c033802f0036006400b8277005a2c4406b80cf0212144418b401980061be4005801b000a1fc43f5835f0e461a1424d865d0d3d002e00080110006006c00280410df2002c00b94130fe21fac1b08725003a151c12f8cbd197e200465c401780060044002802903d2131c65e400b8016000c00280110032008c0f380168047000c002801104a6071a00cc001001600643ae80110006019c017827304f6006c02086f9000a522ca0994c90fe21fac1b08725003a151c12f8cf71a1a328414181071d7d006600080110006006c02086f9000a0064a0987f10fd6344c1b08725003a07840f485471b3d006600180050022095400180050022344c00bc1e900a9002e008800300ce00bc13b800508320b8c00587d10fee1fec02a81e91a7d002e20c8011000600bc21282650036010437c8005001620044cb80172c7201540f48d42802f360467383dd0295002e20c80030036) (ReplayFast.packedGroup 3 0x4c6007c00081e3001e006c00880030f36019c0df8609009d000e0038011000a079c0f9800b033e001c0028009087a00440ed801b00060e2c3b39413265a022c39386f30175002e34d80028013001c0088009008200140f381f303b6019c001838b01863e4c184806f0816021c0cf8665011e08b403d950880130044002800703ce07cc00d80030df2504c34d819e800f0014001838b0832032c0228030800b000c13680350012001400880670036007c013803c800b000c34a869b0d3a006c00286f9000e00442678b1112ce11cc06481b5002a01540f480ad07d2096c05b40098036001400f803d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39174 : (runProg 6 (evenMask 217) (s39174,get4 s39174 0) p39174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h14 h21 h22 h38 h52 h56 h70 h74 h85 h99 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,(R Z6792 u128 128),(R u1 Z3 1)⟩,⟨Z830,Z4120,(R Z7513 u99 99),Z830⟩,⟨(R u27 Z1570 27),(R (R Z4759 u8 8) u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z5778,Z2433,Z2433⟩⟩,⟨⟨Z178,Z3514,(R (R Z6924 u70 70) u104 104),Z178⟩,⟨(R Z1013 u52 52),Z4266,Z7633,(R Z1013 u52 52)⟩,⟨Z1786,(R Z4920 u14 14),Z1786,Z1786⟩,⟨(R u116 Z2624 116),(R (R Z6066 u70 70) u99 99),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3719,(R Z7028 u70 70),(R u27 Z518 27)⟩,⟨(R u120 Z1240 120),Z4428,(R Z7836 u128 128),(R u120 Z1240 120)⟩,⟨(R u57 Z2076 57),(R Z5133 u14 14),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z6378,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z739,(R Z3974 u8 8),(R Z7364 u99 99),Z739⟩,⟨(R u27 Z1404 27),Z4588,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),(R Z5429 u22 22),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3111 57),(R Z6577 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3339,(R (R (R Z6817 u21 21) u85 85) u128 128),(R u65 Z25 65)⟩,⟨(R Z908 u22 22),(R Z4148 u14 14),(R Z7543 u104 104),(R Z908 u22 22)⟩,⟨Z1617,(R Z4789 u8 8),Z1617,Z1617⟩,⟨(R u108 Z2468 108),(R Z5954 u70 70),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3574,(R (R Z6950 u70 70) u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1035 116),Z4304,(R Z7696 u128 128),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5062 u14 14),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2700,(R (R Z6098 u70 70) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z570,Z3776,Z7089,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4470,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2138 u44 44),(R Z5159 u14 14),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z764,(R Z4006 u8 8),Z7409,Z764⟩,⟨(R Z1494 u85 85),Z4626,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),(R Z5470 u22 22),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3169,(R Z6618 u104 104),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R Z6854 u99 99),(R u1 Z41 1)⟩,⟨Z933,(R Z4184 u14 14),(R (R Z7578 u21 21) u85 85),Z933⟩,⟨Z1644,(R Z4849 u8 8),Z1644,Z1644⟩,⟨Z2560,(R Z5997 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z348,Z3616,(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),Z348⟩,⟨Z1167,(R Z4344 u22 22),Z7756,Z1167⟩,⟨(R u101 Z1898 101),(R Z5087 u14 14),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6258 u99 99),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z631,Z3818,(R Z7119 u99 99),Z631⟩,⟨(R u27 Z1365 27),Z4516,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2195 u44 44),(R Z5191 u14 14),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2954 57),(R Z6457 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4038 u8 8),(R Z7444 u99 99),(R (R Z798 u8 8) u14 14)⟩,⟨Z1528,Z4668,Z1528,Z1528⟩,⟨Z2371,Z5529,Z2371,Z2371⟩,⟨Z3203,(R Z6715 u70 70),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R Z6887 u70 70),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),Z4220,(R (R (R Z7602 u21 21) u85 85) u99 99),(R u91 Z973 91)⟩,⟨Z1726,(R Z4893 u8 8),Z1726,Z1726⟩,⟨(R u116 Z2581 116),(R Z6041 u70 70),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3663,(R (R Z7000 u70 70) u128 128),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1201,Z4382,(R (R Z7790 u99 99) u128 128),Z1201⟩,⟨(R u37 Z1971 37),(R Z5109 u14 14),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),(R Z6318 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z707,Z3863,(R Z7171 u128 128),Z707⟩,⟨(R u91 Z1388 91),Z4552,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),(R Z5319 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6536 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z814,Z4076,Z7480,Z814⟩,⟨Z1545,Z4724,Z1545,Z1545⟩,⟨Z2394,Z5708,Z2394,Z2394⟩,⟨Z3234,Z6743,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3286 u56 56),(R Z6798 u104 104),(R u1 Z8 1)⟩,⟨(R u65 Z866 65),(R Z4128 u14 14),Z7525,(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R (R Z4765 u8 8) u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z5829,Z2438,Z2438⟩⟩,⟨⟨Z185,Z3540,(R Z6932 u70 70),Z185⟩,⟨Z1018,Z4274,Z7647,Z1018⟩,⟨Z1791,Z4979,Z1791,Z1791⟩,⟨(R u116 Z2675 116),(R (R Z6072 u70 70) u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3735,(R (R Z7035 u70 70) u128 128),(R u91 Z541 91)⟩,⟨Z1244,Z4438,Z1244,Z1244⟩,⟨(R u121 Z2096 121),(R Z5138 u14 14),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),Z6392,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z749,(R Z3982 u8 8),(R Z7371 u104 104),Z749⟩,⟨(R u91 Z1424 91),Z4596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R Z5441 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3124 57),(R Z6582 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z6823,(R u65 Z29 65)⟩,⟨Z918,(R Z4156 u14 14),Z7554,Z918⟩,⟨Z1624,(R (R Z4802 u8 8) u22 22),Z1624,Z1624⟩,⟨(R u57 Z2497 57),Z5966,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3579,(R Z6956 u70 70),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4312,(R (R Z7704 u99 99) u128 128),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1881 37),(R Z5068 u14 14),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2712 37),Z6130,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z582,Z3786,(R (R Z7097 u21 21) u85 85),Z582⟩,⟨(R u10 Z1324 10),Z4482,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2154 108),(R Z5167 u14 14),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),(R (R Z6429 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z770,(R Z4012 u8 8),(R (R (R Z7415 u21 21) u85 85) u104 104),Z770⟩,⟨(R Z1499 u85 85),Z4640,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2335,(R Z5481 u22 22),Z2335,Z2335⟩,⟨Z3173,(R Z6624 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3415,(R Z6860 u104 104),(R u1 Z45 1)⟩,⟨(R u27 Z938 27),Z4192,(R (R Z7585 u21 21) u85 85),(R u27 Z938 27)⟩,⟨(R Z1654 u128 128),(R Z4858 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2564 u52 52),Z6006,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z384,Z3635,(R Z6976 u70 70),Z384⟩,⟨(R Z1174 u21 21),(R Z4358 u22 22),(R Z7768 u128 128),(R Z1174 u21 21)⟩,⟨(R u101 Z1903 101),(R (R Z5091 u14 14) u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2781 120),Z6293,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z642 u14 14),Z3830,(R Z7136 u128 128),(R Z642 u14 14)⟩,⟨(R u27 Z1372 27),Z4524,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2250 108),(R Z5212 u22 22),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z6469,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4046 u8 8),(R Z7455 u99 99),(R Z802 u8 8)⟩,⟨Z1532,Z4676,Z1532,Z1532⟩,⟨Z2376,Z5584,Z2376,Z2376⟩,⟨(R Z3207 u128 128),(R Z6719 u70 70),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,(R (R Z6892 u70 70) u99 99),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z4230,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u91 Z982 91)⟩,⟨Z1752,(R Z4905 u14 14),Z1752,Z1752⟩,⟨Z2585,(R Z6045 u70 70),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z450 65),Z3689,(R (R Z7006 u70 70) u99 99),(R u65 Z450 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4394,(R Z7803 u104 104),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1998 101),(R Z5114 u14 14),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2834 120),(R Z6345 u128 128),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z720 u74 74),Z3873,(R Z7312 u104 104),(R Z720 u74 74)⟩,⟨(R u91 Z1392 91),Z4562,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2267 108),Z5353,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6548,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z818,Z4084,(R (R (R Z7492 u21 21) u85 85) u99 99),Z818⟩,⟨Z1549,Z4732,Z1549,Z1549⟩,⟨Z2404,Z5716,Z2404,Z2404⟩,⟨Z3257,Z6767,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R Z6805 u128 128),(R u1 Z15 1)⟩,⟨Z887,(R Z4134 u14 14),(R Z7530 u128 128),Z887⟩,⟨(R u91 Z1592 91),(R (R Z4769 u8 8) u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2445,Z5851,Z2445,Z2445⟩⟩,⟨⟨Z189,Z3550,(R Z6940 u70 70),Z189⟩,⟨Z1026,Z4282,(R Z7661 u104 104),Z1026⟩,⟨Z1825,Z5011,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z6080 u70 70),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,Z7062,(R u91 Z550 91)⟩,⟨Z1248,Z4446,Z1248,Z1248⟩,⟨Z2117,(R Z5142 u14 14),Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R (R Z6405 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z753,(R Z3988 u8 8),(R (R Z7376 u104 104) u128 128),Z753⟩,⟨(R u91 Z1428 91),Z4604,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),(R Z5454 u22 22),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z6594 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,Z6829,(R u65 Z33 65)⟩,⟨Z923,(R Z4164 u14 14),(R Z7566 u128 128),Z923⟩,⟨Z1628,(R (R Z4806 u8 8) u22 22),Z1628,Z1628⟩,⟨(R u121 Z2523 121),(R (R Z5978 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3594,(R (R (R Z6960 u21 21) u70 70) u85 85),(R Z322 u8 8)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4320 u22 22),(R Z7739 u99 99),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1890 101),(R (R Z5073 u14 14) u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6150,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z600 108),Z3792,(R (R Z7104 u21 21) u85 85),(R u108 Z600 108)⟩,⟨Z1351,Z4492,Z1351,Z1351⟩,⟨(R Z2168 u74 74),(R Z5175 u14 14),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2946,(R (R Z6442 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z774,(R Z4020 u8 8),(R (R (R Z7422 u21 21) u85 85) u128 128),Z774⟩,⟨Z1507,Z4648,Z1507,Z1507⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z5492 u22 22),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3180,(R (R Z6628 u104 104) u128 128),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3434,Z6871,(R (R Z87 u70 70) u74 74)⟩,⟨(R u27 Z951 27),Z4200,(R (R Z7591 u21 21) u85 85),(R u27 Z951 27)⟩,⟨(R Z1658 u128 128),(R Z4866 u8 8),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2570 116),Z6022,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z400 u70 70),Z3642,(R (R Z6983 u70 70) u99 99),(R Z400 u70 70)⟩,⟨Z1193,(R Z4366 u22 22),(R (R Z7774 u99 99) u104 104),Z1193⟩,⟨(R u101 Z1939 101),(R (R Z5099 u14 14) u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2792 120),Z6301,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z650,Z3840,(R Z7143 u99 99),Z650⟩,⟨(R u91 Z1379 91),Z4532,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),(R Z5216 u22 22),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z6495,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4054,(R (R Z7460 u99 99) u128 128),Z806⟩,⟨Z1537,Z4688,Z1537,Z1537⟩,⟨Z2380,Z5606,Z2380,Z2380⟩,⟨Z3211,(R (R Z6723 u70 70) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3486,(R Z6898 u70 70),Z141⟩,⟨Z992,Z4248,(R (R Z7618 u21 21) u85 85),Z992⟩,⟨Z1760,(R Z4909 u14 14),Z1760,Z1760⟩,⟨Z2594,(R (R (R Z6049 u21 21) u70 70) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R u10 Z473 10),Z3694,(R (R Z7011 u70 70) u104 104),(R u10 Z473 10)⟩,⟨(R u120 Z1231 120),Z4402,(R Z7809 u104 104),(R u120 Z1231 120)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5121 u14 14),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u120 Z2840 120),Z6355,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z724,Z3879,(R (R (R Z7324 u21 21) u85 85) u104 104),Z724⟩,⟨(R u27 Z1396 27),Z4570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2271 108),Z5372,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3074 u52 52),Z6564,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z822,Z4096,(R (R Z7499 u21 21) u85 85),Z822⟩,⟨Z1553,(R (R Z4751 u8 8) u14 14),Z1553,Z1553⟩,⟨Z2424,Z5750,Z2424,Z2424⟩,⟨(R Z3262 u128 128),Z6776,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R (R Z6810 u21 21) u85 85) u104 104),(R u65 Z21 65)⟩,⟨Z903,(R Z4140 u14 14),(R Z7537 u99 99),Z903⟩,⟨Z1606,(R Z4777 u8 8),Z1606,Z1606⟩,⟨Z2455,Z5862,Z2455,Z2455⟩⟩,⟨⟨Z193,Z3566,(R (R (R Z6946 u21 21) u70 70) u85 85),Z193⟩,⟨(R u116 Z1030 116),Z4290,Z7676,(R u116 Z1030 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5056,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R Z6084 u70 70),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z560,Z3756,Z7083,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4462,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2134,(R Z5150 u14 14),Z2134,Z2134⟩,⟨(R u121 Z2933 121),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z758,(R Z3996 u8 8),Z7401,Z758⟩,⟨Z1470,Z4618,Z1470,Z1470⟩,⟨(R u101 Z2313 101),(R Z5462 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z6608 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3378,(R (R Z6848 u99 99) u104 104),(R u10 (R u1 Z37 1) 10)⟩,⟨Z929,(R Z4172 u14 14),(R (R (R Z7570 u21 21) u85 85) u104 104),Z929⟩,⟨Z1632,(R (R Z4812 u8 8) u22 22),Z1632,Z1632⟩,⟨Z2548,Z5992,Z2548,Z2548⟩⟩,⟨⟨Z334,Z3602,(R (R (R Z6965 u21 21) u70 70) u85 85),Z334⟩,⟨Z1155,(R Z4330 u22 22),(R Z7745 u104 104),Z1155⟩,⟨(R u101 Z1894 101),(R Z5077 u14 14),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),(R (R Z6241 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u108 Z611 108),Z3813,(R Z7109 u99 99),(R u108 Z611 108)⟩,⟨(R Z1357 u74 74),Z4506,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2188,(R Z5182 u14 14),Z2188,Z2188⟩,⟨(R u57 Z2950 57),Z6453,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z783,(R Z4028 u8 8),Z7428,Z783⟩,⟨(R (R Z1524 u14 14) u22 22),Z4656,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2362,(R Z5506 u22 22),Z2362,Z2362⟩,⟨Z3193,(R Z6669 u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,Z6881,(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z4210,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4884 u8 8),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2577,(R Z6030 u70 70),Z2577,Z2577⟩⟩,⟨⟨(R Z404 u104 104),Z3653,(R Z6995 u70 70),(R Z404 u104 104)⟩,⟨(R Z1197 u85 85),Z4374,(R Z7785 u99 99),(R Z1197 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5103 u14 14),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z6312,Z2804,Z2804⟩⟩,⟨⟨Z669,Z3859,(R (R Z7151 u104 104) u128 128),Z669⟩,⟨(R u91 Z1383 91),Z4544,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z5276,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2982 121),Z6509,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z810,(R Z4064 u22 22),(R Z7466 u104 104),Z810⟩,⟨Z1541,Z4700,Z1541,Z1541⟩,⟨Z2386,Z5671,Z2386,Z2386⟩,⟨Z3221,(R Z6729 u70 70),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3508,(R (R (R Z6919 u21 21) u70 70) u85 85),(R Z163 u8 8)⟩,⟨Z1003,Z4258,(R (R Z7625 u21 21) u85 85),Z1003⟩,⟨Z1771,(R Z4915 u14 14),Z1771,Z1771⟩,⟨(R Z2616 u52 52),(R Z6058 u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R u10 Z482 10) u14 14),Z3713,(R Z7022 u70 70),(R (R u10 Z482 10) u14 14)⟩,⟨(R u120 Z1236 120),Z4416,(R (R Z7816 u104 104) u128 128),(R u120 Z1236 120)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5128 u14 14),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2886 116) 120),(R Z6369 u104 104),(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z733,Z3884,(R Z7354 u104 104),Z733⟩,⟨(R u27 Z1400 27),Z4582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2275 108),Z5402,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6569 u99 99) u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z826,Z4112,Z7506,Z826⟩,⟨(R u27 Z1560 27),(R (R Z4755 u8 8) u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z5760,Z2429,Z2429⟩,⟨Z3270,Z6781,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3280,(R (R Z6793 u21 21) u85 85),(R u1 Z4 1)⟩,⟨(R u1 Z840 1),(R Z4122 u14 14),Z7516,(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),(R (R Z4760 u8 8) u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,Z5787,Z2434,Z2434⟩⟩,⟨⟨Z179,Z3515,(R Z6926 u70 70),Z179⟩,⟨(R Z1014 u52 52),Z4268,(R Z7643 u99 99),(R Z1014 u52 52)⟩,⟨Z1787,(R Z4955 u22 22),Z1787,Z1787⟩,⟨(R u116 Z2627 116),(R (R Z6068 u70 70) u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3721,(R Z7029 u70 70),(R u27 Z522 27)⟩,⟨Z1241,Z4432,(R Z7841 u128 128),Z1241⟩,⟨(R u57 Z2080 57),(R Z5135 u14 14),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2916 57),Z6380,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z742,(R Z3976 u8 8),(R Z7367 u99 99),Z742⟩,⟨(R u91 Z1421 91),Z4590,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),(R Z5431 u22 22),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z6578 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3341,Z6819,(R u65 Z26 65)⟩,⟨(R Z909 u22 22),(R Z4150 u14 14),(R Z7544 u104 104),(R Z909 u22 22)⟩,⟨Z1620,(R Z4798 u8 8),Z1620,Z1620⟩,⟨(R u108 Z2474 108),(R Z5955 u70 70),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3575,(R (R Z6951 u70 70) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1036,Z4306,(R Z7699 u99 99),Z1036⟩,⟨(R u37 Z1878 37),(R Z5065 u14 14),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2703 37),Z6110,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z576 10),Z3780,Z7092,(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4472,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2144 108),(R Z5162 u14 14),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z765,(R Z4008 u8 8),(R Z7410 u128 128),Z765⟩,⟨(R Z1495 u85 85),Z4628,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2329,(R Z5471 u22 22),Z2329,Z2329⟩,⟨Z3170,(R Z6619 u104 104),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,(R (R Z6855 u99 99) u128 128),(R u1 Z42 1)⟩,⟨Z934,(R Z4186 u14 14),(R (R (R Z7579 u21 21) u85 85) u99 99),Z934⟩,⟨Z1646,(R Z4852 u8 8),Z1646,Z1646⟩,⟨Z2561,(R Z5998 u104 104),Z2561,Z2561⟩⟩,⟨⟨Z349,Z3619,(R Z6972 u70 70),Z349⟩,⟨Z1168,(R Z4346 u22 22),(R Z7758 u128 128),Z1168⟩,⟨(R u101 Z1899 101),(R (R Z5088 u14 14) u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6262 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z634,Z3820,(R Z7128 u99 99),Z634⟩,⟨(R u27 Z1367 27),Z4518,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2197 108),(R Z5192 u14 14),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2955 57),(R Z6458 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4040 u8 8),(R Z7445 u104 104),(R (R Z799 u8 8) u14 14)⟩,⟨Z1529,Z4670,Z1529,Z1529⟩,⟨Z2372,Z5550,Z2372,Z2372⟩,⟨Z3204,(R Z6716 u70 70),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z113,Z3464,(R (R (R Z6888 u21 21) u70 70) u85 85),Z113⟩,⟨(R u91 Z977 91),Z4222,(R (R (R Z7603 u21 21) u85 85) u99 99),(R u91 Z977 91)⟩,⟨(R Z1734 u38 38),(R Z4897 u8 8),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2582 116),(R Z6042 u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3666,(R (R (R Z7001 u70 70) u99 99) u104 104),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1206,Z4384,(R Z7794 u99 99),Z1206⟩,⟨(R u37 Z1972 37),(R Z5110 u14 14),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),(R Z6319 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z713,Z3864,(R Z7172 u128 128),Z713⟩,⟨(R u91 Z1389 91),Z4556,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),(R Z5326 u22 22),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6538 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z815,Z4078,(R Z7482 u128 128),Z815⟩,⟨Z1546,Z4726,Z1546,Z1546⟩,⟨Z2395,Z5710,Z2395,Z2395⟩,⟨Z3237,Z6745,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3288 u56 56),Z6800,(R u1 Z9 1)⟩,⟨(R Z878 u85 85),(R (R Z4130 u14 14) u22 22),Z7526,(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),(R (R Z4766 u8 8) u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z5840,Z2439,Z2439⟩⟩,⟨⟨Z186,Z3545,(R (R (R Z6933 u21 21) u70 70) u85 85),Z186⟩,⟨(R u116 Z1019 116),Z4276,Z7650,(R u116 Z1019 116)⟩,⟨Z1818,Z4988,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6077 u70 70),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3739,(R (R Z7036 u70 70) u128 128),(R u91 Z544 91)⟩,⟨(R u120 Z1245 120),Z4440,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u121 Z2100 121),(R Z5139 u14 14),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2925 57),(R Z6398 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z750,(R Z3984 u8 8),(R Z7372 u104 104),Z750⟩,⟨(R u91 Z1425 91),Z4598,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),(R Z5443 u22 22),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),(R Z6590 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z6824,(R u65 Z30 65)⟩,⟨Z920,(R Z4158 u14 14),(R Z7556 u128 128),Z920⟩,⟨Z1625,(R (R Z4803 u8 8) u22 22),Z1625,Z1625⟩,⟨(R u57 Z2499 57),Z5970,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),Z3589,(R Z6957 u70 70),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R Z1143 u85 85),(R Z4314 u22 22),(R Z7735 u99 99),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5070 u14 14),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),(R Z6134 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z590 u44 44),Z3787,(R (R (R Z7098 u21 21) u85 85) u99 99),(R Z590 u44 44)⟩,⟨(R u10 Z1326 10),Z4486,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u108 Z2155 108),(R Z5171 u14 14),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),(R (R Z6430 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z771,(R Z4014 u8 8),(R (R Z7417 u21 21) u85 85),Z771⟩,⟨Z1500,Z4642,Z1500,Z1500⟩,⟨Z2341,(R Z5485 u22 22),Z2341,Z2341⟩,⟨Z3174,(R (R Z6625 u104 104) u128 128),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z6861 u104 104),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),(R Z4194 u22 22),(R (R (R Z7587 u21 21) u85 85) u128 128),(R u27 Z941 27)⟩,⟨(R Z1655 u128 128),(R Z4861 u8 8),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2565 u52 52),Z6010,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z385,Z3637,(R Z6979 u70 70),Z385⟩,⟨Z1180,(R Z4360 u22 22),(R (R Z7770 u99 99) u104 104),Z1180⟩,⟨(R u101 Z1904 101),(R (R Z5092 u14 14) u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2783 120),Z6295,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z643 u14 14),Z3833,(R Z7139 u99 99),(R Z643 u14 14)⟩,⟨(R u27 Z1374 27),Z4526,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2251 108),(R Z5213 u22 22),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),(R Z6489 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4048 u8 8),(R Z7456 u99 99),(R (R Z803 u8 8) u14 14)⟩,⟨Z1534,Z4682,Z1534,Z1534⟩,⟨Z2377,Z5587,Z2377,Z2377⟩,⟨(R Z3208 u128 128),(R Z6720 u70 70),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3475,(R (R Z6893 u70 70) u104 104),(R u65 Z125 65)⟩,⟨Z985,Z4232,(R (R (R Z7609 u21 21) u85 85) u104 104),Z985⟩,⟨Z1755,(R (R Z4906 u14 14) u22 22),Z1755,Z1755⟩,⟨Z2586,(R Z6046 u70 70),Z2586,Z2586⟩⟩,⟨⟨(R Z455 u74 74),Z3690,(R (R Z7007 u70 70) u99 99),(R Z455 u74 74)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4396,(R Z7805 u104 104),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1999 101),(R Z5115 u14 14),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2836 120),(R (R Z6349 u21 21) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z721 u70 70),Z3874,Z7314,(R Z721 u70 70)⟩,⟨(R u91 Z1393 91),Z4564,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z5363,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6550,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z819,Z4086,(R (R (R Z7493 u21 21) u85 85) u104 104),Z819⟩,⟨Z1550,(R (R Z4733 u8 8) u14 14),Z1550,Z1550⟩,⟨Z2414,Z5735,Z2414,Z2414⟩,⟨(R Z3258 u128 128),(R Z6770 u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R (R Z6806 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z892,(R Z4135 u14 14),(R (R Z7531 u99 99) u104 104),Z892⟩,⟨(R u91 Z1596 91),(R Z4771 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,Z5852,Z2449,Z2449⟩⟩,⟨⟨Z190,Z3551,(R Z6941 u70 70),Z190⟩,⟨Z1027,Z4284,(R Z7664 u104 104),Z1027⟩,⟨Z1831,Z5020,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z6081 u70 70),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,Z7068,(R u91 Z554 91)⟩,⟨Z1254,Z4448,Z1254,Z1254⟩,⟨Z2122,(R Z5145 u14 14),Z2122,Z2122⟩,⟨(R u121 Z2930 121),(R (R Z6410 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z754,(R (R Z3990 u8 8) u22 22),Z7383,Z754⟩,⟨Z1446,Z4612,Z1446,Z1446⟩,⟨(R u101 Z2307 101),(R Z5455 u22 22),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),(R Z6595 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R Z6839 u99 99),(R u65 Z34 65)⟩,⟨Z924,(R Z4166 u14 14),(R (R Z7567 u21 21) u85 85),Z924⟩,⟨Z1629,(R (R Z4807 u8 8) u22 22),Z1629,Z1629⟩,⟨Z2537,Z5984,Z2537,Z2537⟩⟩,⟨⟨(R Z323 u8 8),Z3595,(R (R (R Z6961 u21 21) u70 70) u85 85),(R Z323 u8 8)⟩,⟨(R Z1147 u70 70),(R Z4324 u22 22),(R (R Z7740 u99 99) u128 128),(R Z1147 u70 70)⟩,⟨(R u101 Z1891 101),(R Z5074 u14 14),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6162,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z608,Z3805,(R (R Z7105 u21 21) u85 85),Z608⟩,⟨(R Z1354 u74 74),Z4494,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2170,(R Z5176 u14 14),Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z775,(R Z4022 u8 8),Z7424,Z775⟩,⟨Z1513,Z4650,Z1513,Z1513⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z5493 u22 22),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3181,Z6654,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z88,Z3436,(R Z6873 u128 128),Z88⟩,⟨(R u27 Z953 27),Z4202,(R (R Z7592 u21 21) u85 85),(R u27 Z953 27)⟩,⟨Z1659,(R Z4867 u8 8),Z1659,Z1659⟩,⟨(R u116 Z2571 116),Z6024,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3644,(R Z6989 u70 70),(R (R Z401 u70 70) u104 104)⟩,⟨Z1194,(R Z4368 u22 22),(R (R (R Z7775 u99 99) u104 104) u128 128),Z1194⟩,⟨Z1958,(R (R Z5100 u14 14) u22 22),Z1958,Z1958⟩,⟨(R u120 Z2794 120),Z6305,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z665,Z3841,(R (R Z7144 u99 99) u128 128),Z665⟩,⟨(R u91 Z1380 91),Z4534,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),(R Z5219 u22 22),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z6496,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z807,Z4058,(R Z7462 u104 104),Z807⟩,⟨Z1538,Z4690,Z1538,Z1538⟩,⟨Z2381,Z5616,Z2381,Z2381⟩,⟨Z3213,(R Z6725 u70 70),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z149,Z3489,(R Z6899 u70 70),Z149⟩,⟨Z995,Z4252,(R (R Z7620 u21 21) u85 85),Z995⟩,⟨Z1761,(R Z4910 u14 14),Z1761,Z1761⟩,⟨Z2606,(R (R (R Z6050 u21 21) u70 70) u85 85),Z2606,Z2606⟩⟩,⟨⟨(R u10 Z475 10),Z3696,(R (R Z7013 u70 70) u104 104),(R u10 Z475 10)⟩,⟨Z1232,Z4404,(R Z7810 u104 104),Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5122 u14 14),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u120 Z2841 120),Z6362,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z726,Z3880,(R (R (R Z7331 u21 21) u85 85) u128 128),Z726⟩,⟨(R u27 Z1397 27),Z4572,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),Z5381,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6566 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z823,Z4098,(R (R (R Z7500 u21 21) u85 85) u128 128),Z823⟩,⟨(R u27 Z1554 27),(R (R Z4752 u8 8) u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2425,Z5751,Z2425,Z2425⟩,⟨Z3265,(R Z6778 u128 128),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z6812 u21 21) u85 85),(R u65 Z22 65)⟩,⟨(R Z904 u22 22),(R Z4142 u14 14),(R (R Z7538 u99 99) u128 128),(R Z904 u22 22)⟩,⟨Z1608,(R Z4778 u8 8),Z1608,Z1608⟩,⟨(R Z2458 u44 44),Z5872,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z194,Z3568,(R Z6947 u70 70),Z194⟩,⟨(R u116 Z1031 116),Z4292,Z7685,(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5059 u14 14),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6090 u70 70),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z565,Z3760,Z7085,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4464,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2135 10),(R Z5155 u14 14),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2934 121),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z759,(R Z4000 u8 8),(R Z7402 u99 99),Z759⟩,⟨(R Z1473 u21 21),Z4620,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),(R Z5463 u22 22),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R Z6610 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R Z6850 u99 99),(R u1 Z38 1)⟩,⟨Z930,(R Z4178 u14 14),(R (R Z7572 u21 21) u85 85),Z930⟩,⟨Z1634,(R Z4815 u8 8),Z1634,Z1634⟩,⟨Z2551,(R Z5993 u99 99),Z2551,Z2551⟩⟩,⟨⟨Z335,Z3603,(R (R (R Z6966 u21 21) u70 70) u85 85),Z335⟩,⟨Z1156,(R Z4332 u22 22),(R Z7746 u104 104),Z1156⟩,⟨(R u101 Z1895 101),(R Z5081 u14 14),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,(R (R Z6242 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R Z612 u74 74),Z3814,Z7112,(R Z612 u74 74)⟩,⟨(R Z1358 u74 74),Z4508,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2191 u44 44),(R Z5184 u14 14),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2951 57),Z6454,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z784,(R Z4030 u8 8),Z7434,Z784⟩,⟨(R (R Z1525 u14 14) u22 22),Z4662,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2365,(R Z5507 u22 22),Z2365,Z2365⟩,⟨Z3194,(R Z6670 u128 128),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3446,(R Z6882 u128 128),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z4212,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4886 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2578 116),(R Z6032 u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3656,(R Z6996 u70 70),(R (R Z405 u70 70) u104 104)⟩,⟨(R Z1198 u85 85),Z4376,(R (R Z7786 u99 99) u128 128),(R Z1198 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5106 u14 14),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,(R Z6314 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z670,Z3860,Z7158,Z670⟩,⟨(R u91 Z1384 91),Z4546,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2260 108),Z5310,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2998,Z6510,Z2998,Z2998⟩⟩,⟨⟨Z811,Z4066,(R (R Z7467 u104 104) u128 128),Z811⟩,⟨Z1542,Z4704,Z1542,Z1542⟩,⟨Z2388,Z5691,Z2388,Z2388⟩,⟨Z3225,(R (R Z6730 u70 70) u128 128),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3509,(R Z6921 u70 70),(R Z164 u8 8)⟩,⟨Z1006,Z4260,(R (R (R Z7626 u21 21) u85 85) u128 128),Z1006⟩,⟨Z1772,(R Z4916 u14 14),Z1772,Z1772⟩,⟨(R Z2618 u52 52),(R Z6061 u70 70),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z3715,(R Z7024 u70 70),(R (R u10 Z484 10) u14 14)⟩,⟨(R u120 Z1237 120),Z4420,(R (R Z7817 u104 104) u128 128),(R u120 Z1237 120)⟩,⟨Z2064,(R Z5130 u14 14),Z2064,Z2064⟩,⟨(R u120 Z2889 120),(R Z6370 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z735,Z3891,Z7356,Z735⟩,⟨(R u27 Z1401 27),Z4584,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,Z5415,Z2276,Z2276⟩,⟨Z3105,(R (R Z6570 u99 99) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z827,Z4114,Z7509,Z827⟩,⟨(R u27 Z1564 27),(R (R Z4756 u8 8) u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z5768,Z2430,Z2430⟩,⟨Z3271,(R Z6784 u99 99),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,Z6794,(R u1 Z5 1)⟩,⟨(R Z852 u21 21),(R Z4124 u14 14),(R Z7522 u99 99),(R Z852 u21 21)⟩,⟨(R u91 Z1580 91),(R (R Z4761 u8 8) u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,Z5788,Z2435,Z2435⟩⟩,⟨⟨Z181,Z3536,(R Z6929 u70 70),Z181⟩,⟨(R Z1015 u52 52),Z4270,(R Z7644 u104 104),(R Z1015 u52 52)⟩,⟨Z1788,(R Z4956 u22 22),Z1788,Z1788⟩,⟨(R Z2646 u99 99),(R (R Z6070 u70 70) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u27 Z524 27),Z3722,(R (R Z7030 u70 70) u128 128),(R u27 Z524 27)⟩,⟨(R u120 Z1242 120),Z4434,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u57 Z2083 57),(R Z5136 u14 14),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2917 57),Z6384,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z747,(R (R Z3978 u8 8) u14 14),(R Z7368 u99 99),Z747⟩,⟨(R u91 Z1422 91),Z4592,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2287 37),(R Z5432 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),(R Z6579 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3343,(R Z6820 u99 99),(R u65 Z27 65)⟩,⟨Z910,(R Z4152 u14 14),(R (R Z7545 u104 104) u128 128),Z910⟩,⟨Z1621,(R (R Z4800 u8 8) u22 22),Z1621,Z1621⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z5956 u70 70),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3577,(R Z6953 u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1132,Z4308,(R Z7702 u99 99),Z1132⟩,⟨(R u37 Z1879 37),(R Z5066 u14 14),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),(R (R Z6117 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 Z577 10),Z3783,(R Z7094 u128 128),(R u10 Z577 10)⟩,⟨Z1307,Z4476,Z1307,Z1307⟩,⟨(R u108 Z2145 108),(R Z5163 u14 14),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),(R (R Z6425 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z766,(R Z4009 u8 8),(R (R Z7413 u21 21) u85 85),Z766⟩,⟨Z1496,Z4630,Z1496,Z1496⟩,⟨Z2330,(R Z5472 u22 22),Z2330,Z2330⟩,⟨Z3171,(R Z6620 u104 104),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3390,(R Z6857 u104 104),(R u10 (R u1 Z43 1) 10)⟩,⟨Z935,(R Z4188 u14 14),(R (R (R Z7580 u21 21) u85 85) u104 104),Z935⟩,⟨Z1649,(R Z4856 u8 8),Z1649,Z1649⟩,⟨(R Z2562 u52 52),(R Z5999 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z350,Z3620,(R (R Z6973 u70 70) u99 99),Z350⟩,⟨(R Z1170 u21 21),(R Z4348 u22 22),(R Z7762 u128 128),(R Z1170 u21 21)⟩,⟨(R u101 Z1901 101),(R (R Z5089 u14 14) u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6264 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z639 u14 14),Z3823,Z7131,(R Z639 u14 14)⟩,⟨(R u27 Z1368 27),Z4520,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2203 108),(R Z5193 u22 22),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),(R Z6461 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z800 u14 14),(R Z4042 u8 8),Z7447,(R Z800 u14 14)⟩,⟨Z1530,Z4672,Z1530,Z1530⟩,⟨Z2374,Z5569,Z2374,Z2374⟩,⟨(R Z3205 u128 128),(R Z6717 u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z6889 u70 70),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),Z4224,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R u91 Z979 91)⟩,⟨(R Z1735 u38 38),(R Z4902 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2583 116),(R Z6043 u70 70),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3668,(R (R Z7003 u70 70) u99 99),(R u1 Z417 1)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4388,(R (R Z7795 u99 99) u128 128),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z1973 37),(R Z5112 u14 14),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),(R Z6320 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3866,(R (R Z7294 u21 21) u85 85),(R (R Z718 u70 70) u74 74)⟩,⟨(R u91 Z1390 91),Z4558,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2265 108),Z5341,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6540 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z816,Z4080,(R (R Z7489 u21 21) u85 85),Z816⟩,⟨Z1547,Z4728,Z1547,Z1547⟩,⟨Z2398,Z5714,Z2398,Z2398⟩,⟨Z3251,(R Z6747 u128 128),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3289 u56 56),Z6803,(R u1 Z10 1)⟩,⟨Z883,(R (R Z4132 u14 14) u22 22),Z7528,Z883⟩,⟨(R u91 Z1590 91),(R (R Z4767 u8 8) u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z5842,Z2443,Z2443⟩⟩,⟨⟨Z187,Z3546,(R Z6936 u70 70),Z187⟩,⟨Z1021,Z4278,(R (R Z7652 u99 99) u104 104),Z1021⟩,⟨Z1819,Z5005,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z6078 u70 70),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3742,(R Z7059 u99 99),(R u91 Z546 91)⟩,⟨(R u120 Z1246 120),Z4442,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u121 Z2106 121),(R Z5140 u14 14),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),(R (R Z6401 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z751,(R Z3985 u8 8),(R Z7374 u104 104),Z751⟩,⟨(R u91 Z1426 91),Z4600,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),(R Z5444 u22 22),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),(R Z6592 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z6826,(R u65 Z31 65)⟩,⟨Z921,(R Z4160 u14 14),Z7558,Z921⟩,⟨Z1626,(R (R Z4804 u8 8) u22 22),Z1626,Z1626⟩,⟨(R u57 Z2503 57),Z5974,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3591,(R (R Z6958 u70 70) u128 128),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4316 u22 22),(R Z7736 u99 99),(R (R Z1144 u70 70) u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5071 u14 14),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2722 u21 21),(R Z6138 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z596,Z3789,(R (R (R Z7099 u21 21) u85 85) u104 104),Z596⟩,⟨Z1329,Z4488,Z1329,Z1329⟩,⟨(R u108 Z2157 108),(R Z5172 u14 14),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2944 121),(R (R Z6438 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z772,(R Z4016 u8 8),(R (R Z7418 u21 21) u85 85),Z772⟩,⟨Z1501,Z4644,Z1501,Z1501⟩,⟨(R Z2350 u38 38),(R Z5487 u22 22),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3178,(R (R Z6626 u104 104) u128 128),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R (R Z6862 u104 104) u128 128),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),(R Z4196 u22 22),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u27 Z945 27)⟩,⟨(R Z1656 u128 128),(R Z4862 u8 8),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2567 u52 52),Z6018,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z387,Z3639,(R Z6980 u70 70),Z387⟩,⟨Z1182,(R Z4362 u22 22),(R (R Z7771 u99 99) u104 104),Z1182⟩,⟨(R u101 Z1936 101),(R (R Z5093 u14 14) u22 22),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2788,(R (R Z6297 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨Z647,Z3835,(R Z7140 u99 99),Z647⟩,⟨(R u27 Z1377 27),Z4528,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),(R Z5214 u22 22),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),Z6493,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z804,(R Z4050 u14 14),(R Z7458 u99 99),Z804⟩,⟨Z1535,Z4684,Z1535,Z1535⟩,⟨Z2378,Z5591,Z2378,Z2378⟩,⟨Z3209,(R Z6721 u70 70),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3477,(R Z6895 u70 70),(R u65 Z126 65)⟩,⟨Z989,Z4244,(R (R (R Z7610 u21 21) u85 85) u104 104),Z989⟩,⟨Z1758,(R Z4907 u14 14),Z1758,Z1758⟩,⟨Z2587,(R Z6047 u70 70),Z2587,Z2587⟩⟩,⟨⟨(R u10 Z463 10),Z3691,(R (R (R Z7008 u70 70) u99 99) u128 128),(R u10 Z463 10)⟩,⟨Z1229,Z4398,(R Z7806 u104 104),Z1229⟩,⟨(R u101 Z2000 101),(R Z5116 u14 14),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2837 120),(R (R Z6350 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3875,Z7317,(R (R Z722 u70 70) u74 74)⟩,⟨Z1394,Z4566,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z5366,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,Z6552,Z3052,Z3052⟩⟩,⟨⟨Z820,Z4088,(R (R Z7495 u21 21) u85 85),Z820⟩,⟨Z1551,(R Z4741 u8 8),Z1551,Z1551⟩,⟨Z2418,Z5736,Z2418,Z2418⟩,⟨(R Z3259 u128 128),(R Z6771 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R (R Z6808 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z898,(R Z4136 u14 14),(R Z7533 u99 99),Z898⟩,⟨(R u91 Z1597 91),(R Z4774 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2450,Z5860,Z2450,Z2450⟩⟩,⟨⟨Z191,Z3563,(R Z6943 u70 70),Z191⟩,⟨(R u116 Z1028 116),Z4286,(R Z7665 u104 104),(R u116 Z1028 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5040,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6082 u70 70),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3749,Z7080,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4452,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u10 Z2124 10),(R Z5146 u14 14),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2931 121),(R (R Z6412 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z755,(R (R Z3992 u8 8) u22 22),(R Z7387 u128 128),Z755⟩,⟨Z1447,Z4614,Z1447,Z1447⟩,⟨(R u101 Z2310 101),(R Z5457 u22 22),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),(R (R Z6598 u99 99) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6842,Z35⟩,⟨Z926,(R Z4168 u14 14),(R (R Z7568 u21 21) u85 85),Z926⟩,⟨Z1630,(R (R Z4810 u8 8) u22 22),Z1630,Z1630⟩,⟨Z2541,Z5989,Z2541,Z2541⟩⟩,⟨⟨(R Z324 u8 8),Z3596,(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R Z324 u8 8)⟩,⟨Z1148,(R Z4326 u22 22),(R Z7742 u104 104),Z1148⟩,⟨(R u101 Z1892 101),(R Z5075 u14 14),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),(R Z6166 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3810,(R (R (R Z7106 u21 21) u85 85) u128 128),(R u108 Z609 108)⟩,⟨Z1355,Z4502,Z1355,Z1355⟩,⟨Z2181,(R Z5177 u14 14),Z2181,Z2181⟩,⟨(R u57 Z2948 57),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z776,(R Z4024 u8 8),(R Z7425 u99 99),Z776⟩,⟨(R (R Z1521 u14 14) u22 22),Z4652,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z5496 u22 22),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3183,Z6656,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z6875,(R u1 Z89 1)⟩,⟨(R u27 Z954 27),Z4204,(R (R Z7594 u21 21) u85 85),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4876 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2573,(R Z6026 u128 128),Z2573,Z2573⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3645,(R (R Z6992 u70 70) u99 99),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1195 u85 85),Z4370,(R Z7782 u99 99),(R Z1195 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z5101 u14 14) u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2795 120),Z6306,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z666,Z3854,(R Z7146 u104 104),Z666⟩,⟨(R u91 Z1381 91),Z4536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),(R Z5221 u22 22),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R Z6497 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z808,Z4060,(R Z7463 u104 104),Z808⟩,⟨Z1539,Z4692,Z1539,Z1539⟩,⟨Z2382,Z5636,Z2382,Z2382⟩,⟨Z3219,(R Z6726 u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R (R Z6900 u70 70) u128 128),Z161⟩,⟨Z1000,(R Z4254 u22 22),(R (R Z7621 u21 21) u85 85),Z1000⟩,⟨Z1762,(R Z4913 u14 14),Z1762,Z1762⟩,⟨Z2613,(R (R (R Z6051 u21 21) u70 70) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z3707,(R (R Z7014 u70 70) u104 104),(R (R u10 Z480 10) u14 14)⟩,⟨(R u120 Z1234 120),Z4412,(R (R Z7811 u104 104) u128 128),(R u120 Z1234 120)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5124 u14 14),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2850,Z6364,Z2850,Z2850⟩⟩,⟨⟨Z728,Z3881,Z7333,Z728⟩,⟨(R u27 Z1398 27),Z4578,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2273 108),Z5400,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6567 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z824,Z4100,Z7502,Z824⟩,⟨(R u27 Z1558 27),(R (R (R Z4753 u8 8) u14 14) u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z5752,Z2427,Z2427⟩,⟨Z3267,Z6779,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R Z6813 u21 21) u85 85),(R u65 Z23 65)⟩,⟨(R Z905 u22 22),(R Z4144 u14 14),(R Z7540 u104 104),(R Z905 u22 22)⟩,⟨Z1615,(R Z4783 u8 8),Z1615,Z1615⟩,⟨(R u108 Z2462 108),(R Z5879 u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3570,(R Z6948 u70 70),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1032,Z4294,(R Z7688 u99 99),Z1032⟩,⟨(R u108 Z1859 108),(R Z5060 u14 14),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R u116 Z2692 116) 120),(R Z6092 u70 70),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u10 Z566 10),Z3763,(R Z7086 u99 99),(R u10 Z566 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4466,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2136 10),(R Z5156 u14 14),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2935 121),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z760,(R Z4002 u8 8),(R Z7403 u104 104),Z760⟩,⟨Z1476,Z4622,Z1476,Z1476⟩,⟨(R u101 Z2317 101),(R Z5466 u22 22),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3160,(R Z6612 u104 104),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R Z6851 u99 99),(R u1 Z39 1)⟩,⟨Z931,(R Z4180 u14 14),(R (R Z7575 u21 21) u85 85),Z931⟩,⟨Z1635,(R Z4828 u8 8),Z1635,Z1635⟩,⟨Z2558,(R Z5994 u99 99),Z2558,Z2558⟩⟩,⟨⟨Z346,Z3613,(R (R (R Z6968 u21 21) u70 70) u85 85),Z346⟩,⟨Z1157,(R Z4336 u22 22),(R (R Z7747 u104 104) u128 128),Z1157⟩,⟨(R u101 Z1896 101),(R Z5085 u14 14),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,Z6249,Z2758,Z2758⟩⟩,⟨⟨Z618,Z3816,Z7115,Z618⟩,⟨(R u27 Z1363 27),Z4512,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),(R Z5185 u14 14),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2952 57),Z6455,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z787,(R Z4032 u8 8),(R Z7435 u99 99),Z787⟩,⟨(R (R Z1526 u14 14) u22 22),Z4664,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2367,(R Z5508 u22 22),Z2367,Z2367⟩,⟨Z3201,(R Z6688 u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R Z6883 u128 128),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),Z4214,(R (R (R Z7599 u21 21) u85 85) u99 99),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4887 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2579 116),(R Z6038 u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z406,Z3658,(R Z6998 u70 70),Z406⟩,⟨Z1199,Z4378,(R Z7788 u99 99),Z1199⟩,⟨(R u37 Z1969 37),(R Z5107 u14 14),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2819,(R Z6316 u99 99),Z2819,Z2819⟩⟩,⟨⟨Z700,Z3861,Z7160,Z700⟩,⟨(R u91 Z1385 91),Z4548,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2261 108),(R Z5317 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6512,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z812,Z4068,Z7474,Z812⟩,⟨Z1543,Z4706,Z1543,Z1543⟩,⟨Z2389,Z5696,Z2389,Z2389⟩,⟨Z3227,Z6734,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z172,Z3510,(R Z6922 u70 70),Z172⟩,⟨(R Z1011 u52 52),Z4262,(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z1011 u52 52)⟩,⟨Z1773,(R Z4918 u14 14),Z1773,Z1773⟩,⟨(R Z2619 u52 52),(R Z6062 u70 70),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R u10 Z485 10) u14 14),Z3716,(R Z7025 u70 70),(R (R u10 Z485 10) u14 14)⟩,⟨Z1238,Z4422,Z7834,Z1238⟩,⟨(R u57 Z2067 57),(R Z5131 u14 14),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R Z6371 u104 104),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨Z737,Z3930,(R Z7361 u128 128),Z737⟩,⟨(R u27 Z1402 27),Z4585,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2278 37),Z5416,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R (R Z6571 u99 99) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z828,Z4116,Z7510,Z828⟩,⟨(R u27 Z1565 27),(R (R Z4757 u8 8) u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,Z5772,Z2431,Z2431⟩,⟨Z3274,Z6787,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3285 u56 56),(R Z6797 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z859 65),(R Z4126 u14 14),(R Z7523 u104 104),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R (R Z4762 u8 8) u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z5801,Z2437,Z2437⟩⟩,⟨⟨Z184,Z3539,(R (R Z6931 u70 70) u128 128),Z184⟩,⟨Z1016,Z4272,Z7646,Z1016⟩,⟨Z1789,(R Z4957 u22 22),Z1789,Z1789⟩,⟨(R u120 (R u116 Z2674 116) 120),(R (R Z6071 u70 70) u104 104),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3724,(R Z7034 u70 70),(R u27 Z531 27)⟩,⟨(R u120 Z1243 120),Z4436,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u121 Z2093 121),(R Z5137 u14 14),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),Z6390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z748,(R (R Z3980 u8 8) u14 14),(R (R Z7369 u99 99) u128 128),Z748⟩,⟨(R u91 Z1423 91),Z4594,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),(R Z5433 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z6580 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3345,(R Z6821 u104 104),(R u65 Z28 65)⟩,⟨Z911,(R Z4154 u14 14),Z7552,Z911⟩,⟨Z1622,(R (R Z4801 u8 8) u22 22),Z1622,Z1622⟩,⟨(R u57 Z2490 57),Z5958,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3578,(R Z6954 u70 70),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1139,Z4310,(R Z7703 u99 99),Z1139⟩,⟨(R u37 Z1880 37),(R Z5067 u14 14),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z6118 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u10 Z579 10),Z3784,(R (R Z7095 u21 21) u85 85),(R u10 Z579 10)⟩,⟨Z1322,Z4480,Z1322,Z1322⟩,⟨Z2148,(R Z5165 u14 14),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R (R Z6426 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z768,(R Z4010 u8 8),(R (R (R Z7414 u21 21) u85 85) u99 99),Z768⟩,⟨(R Z1498 u85 85),Z4638,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2332,(R Z5478 u22 22),Z2332,Z2332⟩,⟨Z3172,(R Z6622 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3413,(R Z6858 u104 104),(R u10 (R u1 Z44 1) 10)⟩,⟨Z936,Z4190,(R (R Z7583 u21 21) u85 85),Z936⟩,⟨Z1653,(R Z4857 u8 8),Z1653,Z1653⟩,⟨(R Z2563 u52 52),(R Z6000 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z352,Z3633,(R (R Z6974 u70 70) u104 104),Z352⟩,⟨Z1173,(R Z4352 u22 22),(R Z7767 u128 128),Z1173⟩,⟨(R u101 Z1902 101),(R (R Z5090 u14 14) u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6270,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z640 u14 14),Z3824,Z7135,(R Z640 u14 14)⟩,⟨(R u27 Z1369 27),Z4522,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2222 u99 99),(R Z5209 u22 22),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2973 121),(R Z6463 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4044 u8 8),(R (R Z7453 u99 99) u104 104),(R (R Z801 u8 8) u14 14)⟩,⟨Z1531,Z4674,Z1531,Z1531⟩,⟨Z2375,Z5570,Z2375,Z2375⟩,⟨(R Z3206 u128 128),(R (R (R Z6718 u21 21) u70 70) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,(R Z6891 u70 70),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z4228,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),(R Z4904 u14 14),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2584,(R Z6044 u70 70),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R (R Z7004 u70 70) u99 99),(R u65 Z443 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4392,(R (R Z7796 u99 99) u128 128),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u37 Z1974 37),(R Z5113 u14 14),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z6338,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3868,Z7310,(R (R Z719 u70 70) u74 74)⟩,⟨(R u91 Z1391 91),Z4560,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2266 108),Z5350,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6546,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z817,Z4082,(R (R Z7491 u21 21) u85 85),Z817⟩,⟨Z1548,Z4730,Z1548,Z1548⟩,⟨Z2401,Z5715,Z2401,Z2401⟩,⟨Z3252,(R (R Z6766 u21 21) u85 85),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z6804,(R u1 Z11 1)⟩,⟨Z885,(R Z4133 u14 14),Z7529,Z885⟩,⟨(R u91 Z1591 91),(R Z4768 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2444,Z5850,Z2444,Z2444⟩⟩,⟨⟨Z188,Z3547,(R (R Z6938 u70 70) u104 104),Z188⟩,⟨(R u116 Z1025 116),Z4280,(R Z7654 u99 99),(R u116 Z1025 116)⟩,⟨Z1822,Z5010,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6079 u70 70),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3743,(R Z7060 u104 104),(R u91 Z548 91)⟩,⟨(R u120 Z1247 120),Z4444,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2112,(R Z5141 u14 14),Z2112,Z2112⟩,⟨(R u57 Z2928 57),(R (R Z6402 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z752,(R Z3986 u8 8),(R Z7375 u104 104),Z752⟩,⟨(R u91 Z1427 91),Z4602,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2299,(R Z5452 u22 22),Z2299,Z2299⟩,⟨(R u121 Z3137 121),(R Z6593 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z6827,(R u65 Z32 65)⟩,⟨Z922,(R Z4162 u14 14),(R Z7565 u128 128),Z922⟩,⟨Z1627,(R (R Z4805 u8 8) u22 22),Z1627,Z1627⟩,⟨(R u121 Z2516 121),(R (R Z5977 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z300,Z3593,(R (R (R Z6959 u21 21) u70 70) u85 85),Z300⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4318 u22 22),(R Z7738 u99 99),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1889 101),(R Z5072 u14 14),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6146,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3791,(R (R Z7101 u21 21) u85 85),(R u108 Z598 108)⟩,⟨Z1344,Z4490,Z1344,Z1344⟩,⟨Z2160,(R Z5173 u14 14),Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R (R Z6441 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z773,(R Z4018 u8 8),(R (R Z7421 u21 21) u85 85),Z773⟩,⟨Z1504,Z4646,Z1504,Z1504⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z5491 u22 22),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3179,(R (R Z6627 u104 104) u128 128),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z6869,(R u65 Z71 65)⟩,⟨(R u27 Z947 27),Z4198,(R (R (R Z7589 u21 21) u85 85) u104 104),(R u27 Z947 27)⟩,⟨(R Z1657 u128 128),(R Z4865 u8 8),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2568 116),Z6020,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z396,Z3641,(R Z6982 u70 70),Z396⟩,⟨Z1184,(R Z4364 u22 22),(R (R Z7773 u99 99) u104 104),Z1184⟩,⟨(R u101 Z1937 101),(R (R Z5095 u14 14) u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2790 120),(R (R Z6298 u21 21) u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z648,Z3839,(R Z7142 u99 99),Z648⟩,⟨(R u91 Z1378 91),Z4530,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),(R Z5215 u22 22),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z6494,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z805,(R Z4052 u14 14),(R Z7459 u99 99),Z805⟩,⟨Z1536,Z4686,Z1536,Z1536⟩,⟨Z2379,Z5601,Z2379,Z2379⟩,⟨(R Z3210 u128 128),(R (R Z6722 u70 70) u99 99),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3483,(R Z6896 u70 70),(R Z139 u99 99)⟩,⟨Z990,Z4246,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z990⟩,⟨Z1759,(R Z4908 u14 14),Z1759,Z1759⟩,⟨Z2592,(R Z6048 u70 70),Z2592,Z2592⟩⟩,⟨⟨(R u10 Z469 10),Z3692,(R (R Z7010 u70 70) u104 104),(R u10 Z469 10)⟩,⟨Z1230,Z4400,(R (R Z7807 u104 104) u128 128),Z1230⟩,⟨Z2016,(R Z5120 u14 14),Z2016,Z2016⟩,⟨(R u120 Z2839 120),Z6353,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3876,(R (R Z7322 u21 21) u85 85),(R (R Z723 u70 70) u74 74)⟩,⟨(R u27 Z1395 27),Z4568,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2270 108),Z5371,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6558,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z821,Z4090,(R (R Z7496 u21 21) u85 85),Z821⟩,⟨Z1552,(R Z4749 u8 8),Z1552,Z1552⟩,⟨Z2420,Z5737,Z2420,Z2420⟩,⟨(R Z3260 u128 128),Z6773,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R (R (R Z6809 u21 21) u85 85) u99 99),(R u65 Z20 65)⟩,⟨Z899,(R Z4138 u14 14),(R Z7536 u99 99),Z899⟩,⟨(R u91 Z1598 91),(R Z4776 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,Z5861,Z2451,Z2451⟩⟩,⟨⟨Z192,Z3564,(R (R Z6945 u70 70) u128 128),Z192⟩,⟨Z1029,Z4288,Z7675,Z1029⟩,⟨(R (R Z1843 u44 44) u52 52),Z5041,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2688 116),(R Z6083 u70 70),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3750,(R (R Z7082 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4460,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2126 10),(R Z5147 u14 14),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2932 121),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z757,(R Z3994 u8 8),(R (R Z7398 u21 21) u85 85),Z757⟩,⟨(R Z1469 u21 21),Z4616,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2311 101),(R Z5461 u22 22),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),(R (R Z6600 u99 99) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R Z6847 u128 128),(R u1 Z36 1)⟩,⟨Z927,(R Z4170 u14 14),(R (R (R Z7569 u21 21) u85 85) u99 99),Z927⟩,⟨Z1631,(R (R Z4811 u8 8) u22 22),Z1631,Z1631⟩,⟨Z2547,Z5990,Z2547,Z2547⟩⟩,⟨⟨Z331,Z3599,(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),Z331⟩,⟨Z1154,(R Z4328 u22 22),(R Z7743 u104 104),Z1154⟩,⟨(R u101 Z1893 101),(R Z5076 u14 14),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),Z6233,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3811,Z7108,(R u108 Z610 108)⟩,⟨(R Z1356 u74 74),Z4504,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2185,(R Z5180 u14 14),Z2185,Z2185⟩,⟨(R u57 Z2949 57),(R (R (R Z6447 u21 21) u85 85) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,(R Z4026 u8 8),(R Z7426 u104 104),Z777⟩,⟨(R Z1523 u14 14),Z4654,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2361,(R Z5502 u22 22),Z2361,Z2361⟩,⟨Z3192,Z6664,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,(R Z6877 u128 128),(R u1 Z92 1)⟩,⟨(R u27 Z956 27),Z4206,(R (R Z7595 u21 21) u85 85),(R u27 Z956 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4882 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2574,(R Z6028 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3649,(R (R Z6993 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R Z1196 u85 85),Z4372,(R Z7784 u99 99),(R Z1196 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5102 u14 14),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z6310,Z2797,Z2797⟩⟩,⟨⟨Z668,Z3858,(R Z7149 u104 104),Z668⟩,⟨(R u91 Z1382 91),Z4542,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),Z5270,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2981 121),(R Z6499 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,(R Z4062 u22 22),(R Z7465 u104 104),Z809⟩,⟨Z1540,Z4698,Z1540,Z1540⟩,⟨Z2385,Z5656,Z2385,Z2385⟩,⟨Z3220,(R Z6728 u70 70),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,(R Z6918 u70 70),(R Z162 u8 8)⟩,⟨Z1001,(R Z4256 u22 22),(R (R (R Z7622 u21 21) u85 85) u128 128),Z1001⟩,⟨Z1763,(R Z4914 u14 14),Z1763,Z1763⟩,⟨(R Z2615 u52 52),(R (R (R Z6052 u21 21) u70 70) u85 85),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z3708,(R (R (R Z7015 u70 70) u104 104) u128 128),(R (R u10 Z481 10) u14 14)⟩,⟨Z1235,Z4414,(R Z7815 u104 104),Z1235⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5127 u14 14),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2858,(R Z6366 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z729,Z3883,Z7343,Z729⟩,⟨(R u27 Z1399 27),Z4580,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2274 108),Z5401,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6568 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z825,Z4102,(R Z7504 u104 104),Z825⟩,⟨(R u27 Z1559 27),(R (R Z4754 u8 8) u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2428,Z5755,Z2428,Z2428⟩,⟨Z3268,(R (R Z6780 u21 21) u85 85),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z6815 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R Z906 u22 22),(R Z4146 u14 14),(R Z7541 u104 104),(R Z906 u22 22)⟩,⟨Z1616,(R (R Z4784 u8 8) u22 22),Z1616,Z1616⟩,⟨Z2465,(R Z5953 u70 70),Z2465,Z2465⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3572,(R Z6949 u70 70),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1034 116),Z4296,Z7691,(R u116 Z1034 116)⟩,⟨(R u116 Z1860 116),(R Z5061 u14 14),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2697 116),(R (R Z6097 u70 70) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u10 Z567 10),Z3775,(R Z7087 u104 104),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4468,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u10 Z2137 10),(R Z5158 u14 14),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2936 121),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z761,(R Z4004 u8 8),Z7405,Z761⟩,⟨Z1483,Z4624,Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R Z5467 u22 22),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3166,(R Z6617 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3384,(R Z6853 u99 99),(R u10 (R u1 Z40 1) 10)⟩,⟨Z932,(R Z4182 u14 14),(R (R (R Z7577 u21 21) u85 85) u128 128),Z932⟩,⟨Z1640,(R Z4836 u8 8),Z1640,Z1640⟩,⟨Z2559,(R Z5996 u99 99),Z2559,Z2559⟩⟩,⟨⟨Z347,Z3615,(R (R (R Z6969 u21 21) u70 70) u85 85),Z347⟩,⟨Z1158,(R Z4342 u22 22),Z7754,Z1158⟩,⟨(R u101 Z1897 101),(R Z5086 u14 14),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6254,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z630,Z3817,Z7118,Z630⟩,⟨(R u27 Z1364 27),Z4514,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2194 u44 44),(R Z5190 u14 14),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2953 57),Z6456,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z796,(R Z4037 u8 8),Z7439,Z796⟩,⟨Z1527,Z4666,Z1527,Z1527⟩,⟨Z2368,Z5519,Z2368,Z2368⟩,⟨Z3202,(R Z6713 u70 70),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R Z6885 u70 70),(R u1 Z103 1)⟩,⟨(R u91 Z971 91),Z4218,(R (R (R Z7600 u21 21) u85 85) u99 99),(R u91 Z971 91)⟩,⟨Z1712,(R Z4888 u8 8),Z1712,Z1712⟩,⟨(R u116 Z2580 116),(R Z6040 u70 70),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3661,(R Z6999 u70 70),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1200 u85 85),Z4380,(R Z7789 u99 99),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5108 u14 14),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,(R Z6317 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z701,Z3862,(R Z7162 u128 128),Z701⟩,⟨(R u91 Z1387 91),Z4550,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),(R Z5318 u22 22),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6534 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z813,Z4074,(R Z7478 u128 128),Z813⟩,⟨Z1544,Z4708,Z1544,Z1544⟩,⟨Z2392,Z5705,Z2392,Z2392⟩,⟨Z3233,(R (R Z6735 u21 21) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z175,Z3512,(R (R Z6923 u70 70) u99 99),Z175⟩,⟨(R Z1012 u52 52),Z4264,(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z1012 u52 52)⟩,⟨Z1775,(R Z4919 u14 14),Z1775,Z1775⟩,⟨(R u116 Z2621 116),(R Z6064 u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3718,(R (R Z7026 u70 70) u128 128),(R u27 Z515 27)⟩,⟨Z1239,Z4426,Z7835,Z1239⟩,⟨(R u57 Z2070 57),(R Z5132 u14 14),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z6372 u104 104),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨Z738,Z3951,(R (R Z7362 u99 99) u104 104),Z738⟩,⟨(R u27 Z1403 27),Z4586,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2281 37),Z5417,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3110 57),(R (R Z6572 u99 99) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z829,Z4118,Z7512,Z829⟩,⟨(R u27 Z1566 27),(R (R Z4758 u8 8) u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z5773,Z2432,Z2432⟩,⟨Z3276,Z6790,Z3276,Z3276⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39174 ok39174)
