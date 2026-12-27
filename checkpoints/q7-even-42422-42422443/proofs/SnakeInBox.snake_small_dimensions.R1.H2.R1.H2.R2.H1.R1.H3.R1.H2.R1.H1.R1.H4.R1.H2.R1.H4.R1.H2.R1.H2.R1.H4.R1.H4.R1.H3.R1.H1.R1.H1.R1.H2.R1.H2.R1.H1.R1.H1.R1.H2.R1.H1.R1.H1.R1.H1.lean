import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s14710 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 103365099356196) (lf 90119) (lf 90119)) (lf 106114751783081) (lf 6510321697) (lf 3441003)) (node (lf 96766755192968) (lf 103915996946589) (lf 68726792429613) (lf 878304193461829676)) (node (lf 105014166282383) (lf 1695949) (lf 8389501021) (lf 136349912006776)) (node (lf 31339370061861) (lf 1008923978503880856) (lf 3195173) (lf 1117018062383415396))) (node (node (node (lf 13221568645) (lf 129754184122416) (lf 13221568645) (lf 13221568645)) (lf 134153036562613) (lf 59930162520101) (lf 3375481)) (node (lf 10671546503) (lf 17114325167) (lf 1648378493627318318) (lf 878307492533633076)) (node (lf 123708011454623) (lf 15906611405) (lf 8523735135) (lf 1008916277358231624)) (node (lf 97318121808009) (lf 14832853147) (lf 3506487) (lf 8265042163909842763828))) (node (node (node (lf 1188989886728839174) (lf 8191345238716696985614) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12416622761) (lf 134705543946405) (lf 123158389719136)) (node (lf 50029859659795) (lf 869299194305118368) (lf 8389599349) (lf 13423370312)) (node (lf 1351717) (lf 6241820741) (lf 8389599297) (lf 783718704608559144)) (node (lf 103365905588388) (lf 9298167940976811344028) (lf 3195211) (lf 107761266884616))) (node (node (node (lf 1171595) (lf 8707863098672456384560) (lf 1171595) (lf 1171595)) (lf 68723570860085) (lf 1117019166727536808) (lf 136352529350776)) (node (lf 120958896832669) (lf 8412670172895966150788) (lf 2040053) (lf 15436636262)) (node (lf 8412526040113556504708) (lf 15101255881) (lf 3211535) (lf 1144009973333737518)) (node (lf 131403384938639) (lf 140202833862871) (lf 3195229) (lf 122055320911886)))) (node (node (node (node (lf 1204357) (lf 129753378816036) (lf 1204357) (lf 1204357)) (lf 106114751733905) (lf 123710025212065) (lf 3260781)) (node (lf 1204243) (lf 9298023808194401632412) (lf 1639378441399468076) (lf 1008913530458210348)) (node (lf 122606218076303) (lf 1679499) (lf 139105067180221) (lf 10604380190)) (node (lf 10920724719606218145828) (lf 1794139) (lf 3408175) (lf 17046929534))) (node (node (node (lf 73735) (lf 122058944790596) (lf 73735) (lf 73735)) (lf 1396149973103722518) (lf 64328208785445) (lf 3187075)) (node (lf 2214797321) (lf 35738221944865) (lf 1076488969238724782) (lf 1026927929504596020)) (node (lf 123708011454621) (lf 130856783569038) (lf 140204578824383) (lf 14362476630)) (node (lf 101716705222793) (lf 1810525) (lf 3195197) (lf 9150485886046581620800))) (node (node (node (lf 92919001325701) (lf 8117360116132747804708) (lf 92919001325701) (lf 92919001325701)) (lf 12953526425) (lf 7449927719) (lf 136352529252472)) (node (lf 8043492070650799079562) (lf 1614019) (lf 7852564565) (lf 1144030866671910996)) (node (lf 55528357437477) (lf 16443482325) (lf 1729451534465302592) (lf 11275567144)) (node (lf 26941189316623) (lf 1826911) (lf 3244369) (lf 130851011411976))) (node (node (lf 1215997189164187654) (lf 11658630518499585720364) (lf 7449976939) (lf 1008913529518686238)) (node (lf 18144022421519) (lf 179227241021446) (lf 8389615723) (lf 17047249022)) (node (lf 6912548903) (lf 14430052505) (lf 3326223) (lf 1026937273742819412)) (node (lf 1071961176731410574) (lf 9371954918371161194654) (lf 3318163) (lf 1261594)))) (node (node (node (node (lf 1335431) (lf 1605700) (lf 1335431) (lf 1335431)) (lf 864788446778294416) (lf 6913040483) (lf 3285391)) (node (lf 115459056910483) (lf 12953575611) (lf 1067481769849749676) (lf 1144021519279570988)) (node (lf 8191210140627843072142) (lf 1794243) (lf 139104664395965) (lf 1008900884195442732)) (node (lf 10920724719606218129416) (lf 8255168603) (lf 3309873) (lf 7379508369780556333096))) (node (node (node (lf 9597689991) (lf 129757136912476) (lf 9597689991) (lf 9597689991)) (lf 1564823) (lf 15369789605) (lf 3383707)) (node (lf 10805780631) (lf 4362477601) (lf 811091) (lf 878307492936286266)) (node (lf 8264866511433774596240) (lf 2752608) (lf 140204511576254) (lf 16644178040)) (node (lf 1417261) (lf 1567305453124927572) (lf 3178821) (lf 138552693194836))) (node (node (node (lf 6198790635083801870468) (lf 120958090969136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 138001394393243) (lf 130857387704486) (lf 1144021517937393688)) (node (lf 103914654638235) (lf 55531042054213) (lf 16712114357) (lf 15033171979)) (node (lf 99517145063587) (lf 6376054867) (lf 3162371) (lf 1008900885000749100)) (node (lf 61026049777679) (lf 69825498701911) (lf 3359063) (lf 8191345235418162102280))) (node (node (lf 7600842263877932630150) (lf 103916399665325) (lf 8255299691) (lf 878304193193394216)) (node (lf 52228882915343) (lf 598025) (lf 16980599019) (lf 92369446895656)) (node (lf 11342766215) (lf 15101239449) (lf 3440927) (lf 1008923974744932438)) (node (lf 35737416622125) (lf 1843297) (lf 3391845) (lf 122056126218266)))) (node (node (node (node (lf 1597587) (lf 1949806) (lf 1597587) (lf 1597587)) (lf 11363716799950966136868) (lf 15504007331) (lf 3391859)) (node (lf 2080579607) (lf 12819325103) (lf 1957999) (lf 1026927929101942830)) (node (lf 1297089473536073758) (lf 1925259) (lf 1139548161054572732) (lf 900818891184865332)) (node (lf 97318121824393) (lf 104576584825608357357961242) (lf 3359031) (lf 8412724196293774934056))) (node (node (node (lf 11208351879) (lf 130857722298476) (lf 11208351879) (lf 11208351879)) (lf 8120639541) (lf 15906676901) (lf 107215269789760)) (node (lf 12416458905) (lf 106115557171361) (lf 2007251) (lf 13087801408)) (node (lf 1306097770557636643) (lf 5839151123) (lf 8523817057) (lf 1008893188419354654)) (node (lf 103915728511141) (lf 139103322218653) (lf 3162439) (lf 90169080578056))) (node (node (node (lf 7379454317793767399558) (lf 122060555403356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1548349) (lf 16711753897) (lf 107215269888064)) (node (lf 103364831715482) (lf 8412670172896167502018) (lf 16443547829) (lf 1144037463741677664)) (node (lf 6641602578041397330052) (lf 14967038103) (lf 3211529) (lf 837765198671986734)) (node (lf 131403519221927) (lf 52232909938719) (lf 3490135) (lf 96766553096206))) (node (node (lf 97316511015049) (lf 139101174472885) (lf 16846266603) (lf 1026927928699289640)) (node (lf 88521357615247) (lf 13490495625) (lf 9372081034554964132026) (lf 116558702706772)) (node (lf 8486285992611741450374) (lf 16711950537) (lf 3326241) (lf 1026943870812586080)) (node (lf 1369129474381430828) (lf 794719) (lf 3424615) (lf 122056528871456))))) (node (node (node (node (node (lf 1161947396767301638) (lf 107763145932836) (lf 1161947396767301638) (lf 1161947396767301638)) (lf 106114751783057) (lf 6510321697) (lf 3178861)) (node (lf 96767761850510) (lf 139100905971885) (lf 1639378441399517284) (lf 878307491996762156)) (node (lf 122606352326799) (lf 1679555) (lf 68726792364093) (lf 138548935262332)) (node (lf 26940786647049) (lf 1117015867253227672) (lf 3375401) (lf 1135032460892930148))) (node (node (node (lf 13221798021) (lf 107764756545596) (lf 13221798021) (lf 13221798021)) (lf 134152768102564) (lf 55531981545509) (lf 3408249)) (node (lf 7895918115861830975622) (lf 17114325151) (lf 1648386740300103726) (lf 900827139937992756)) (node (lf 106113677893785) (lf 16040845519) (lf 69827243663455) (lf 13422952520)) (node (lf 11879653541) (lf 14967070931) (lf 3522871) (lf 123157382692916))) (node (node (node (lf 84122371432583) (lf 8191093043734633545754) (lf 84122371432583) (lf 84122371432583)) (lf 12416622745) (lf 9003074083391570215076) (lf 125357412974692)) (node (lf 10404368998033136959498) (lf 869299194305052832) (lf 8121131093) (lf 1144024269602144328)) (node (lf 24741763391523) (lf 14832804051) (lf 8389402689) (lf 963862689703706664)) (node (lf 129754989961380) (lf 9298167940976811278492) (lf 3260747) (lf 120955406614536))) (node (node (lf 1269899) (lf 68723570860077) (lf 136354878521512) (lf 138551552606332)) (node (lf 1302559) (lf 6912925769) (lf 2039993) (lf 16644595832)) (node (lf 8412526040113757855876) (lf 16711950551) (lf 3244303) (lf 12483526714)) (node (lf 131404458745999) (lf 140202833862815) (lf 3244381) (lf 129751902421006)))) (node (node (node (node (lf 1335429) (lf 130852890460196) (lf 1335429) (lf 1335429)) (lf 7084346957107568115856) (lf 15101321377) (lf 3309933)) (node (lf 221203) (lf 1564735) (lf 139104127590573) (lf 1026927928967725100)) (node (lf 122606218043535) (lf 1695939) (lf 139105067049149) (lf 1144001176435408926)) (node (lf 10920688686960707141640) (lf 6376104027) (lf 3440943) (lf 1135043456009207928))) (node (node (node (lf 1543626759) (lf 129755526299716) (lf 1543626759) (lf 1543626759)) (lf 1564857) (lf 13134604257418382426148) (lf 3219847)) (node (lf 3825410057) (lf 4362575921) (lf 1144045712696787118) (lf 13087703092)) (node (lf 106113677861009) (lf 22549364808) (lf 140203773386943) (lf 1144031962760986710)) (node (lf 12416589993) (lf 68725987057755) (lf 3277117) (lf 8412724213885960978504))) (node (node (node (lf 92919001391241) (lf 8117414159328276348964) (lf 92919001391241) (lf 92919001391241)) (lf 16711688377) (lf 1612349146651181094) (lf 107212853936152)) (node (lf 8043618172539944263818) (lf 1728707) (lf 16980582645) (lf 1008923977362178134)) (node (lf 55528894308389) (lf 16443416773) (lf 1729451534465105984) (lf 1134999475544096808)) (node (lf 34637904994319) (lf 53332690034775) (lf 3260753) (lf 8117306057544056471560))) (node (node (lf 96217938927759) (lf 11658900736126696718380) (lf 7315742819) (lf 1144021518340046878)) (node (lf 34636831121423) (lf 1646665) (lf 8389615675) (lf 1135043458626453624)) (node (lf 6912532515) (lf 16711868569) (lf 3227925) (lf 14228357204)) (node (lf 1071961176664227982) (lf 9371954918371161129118) (lf 3342687) (lf 96767358402586)))) (node (node (node (node (lf 1597575) (lf 1802332) (lf 1597575) (lf 1597575)) (lf 1482805) (lf 7181492323) (lf 3309935)) (node (lf 5704458259) (lf 12953575599) (lf 1135037413930401964) (lf 878304193596047406)) (node (lf 1318945) (lf 1925315) (lf 139104127525053) (lf 1116987275252531244)) (node (lf 97318121824421) (lf 6376087579) (lf 3326257) (lf 7379535391378320605224))) (node (node (node (lf 10134560903) (lf 130856648556636) (lf 10134560903) (lf 10134560903)) (lf 104465954029718) (lf 125909316706469) (lf 3473791)) (node (lf 10268893321) (lf 106115691421873) (lf 1666398940121808978) (lf 13087752250)) (node (lf 8265006124671624773776) (lf 22549364808) (lf 140203706269886) (lf 17046831230)) (node (lf 33538393350181) (lf 1567320846489067610) (lf 3195205) (lf 139653010145376))) (node (node (node (lf 7379382255801213173892) (lf 122058407919676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 137451705696443) (lf 16711999717) (lf 107213927710764)) (node (lf 121506840682651) (lf 178126521434181) (lf 16980549861) (lf 15033524320)) (node (lf 99517145063557) (lf 6376054807) (lf 3195139) (lf 1116987276057837612)) (node (lf 61027123585039) (lf 53332690001951) (lf 3408215) (lf 84671925010446))) (node (node (lf 7600842271574581174410) (lf 139100906021021) (lf 13355992209000642732130) (lf 900827139132686376)) (node (lf 52228882882575) (lf 4899512329) (lf 16980598971) (lf 94568470151212)) (node (lf 15503532199) (lf 16711852233) (lf 3490079) (lf 14362574934)) (node (lf 35737416622121) (lf 6510338141) (lf 3457381) (lf 129752707727386)))) (node (node (node (node (lf 1597603) (lf 107763951239216) (lf 1597603) (lf 1597603)) (lf 134702859460773) (lf 8634112179769926238370) (lf 3473779)) (node (lf 5838675991) (lf 12819325087) (lf 61030076833839) (lf 13087653934)) (node (lf 1297089473536073752) (lf 8634058124478226382986) (lf 1139548160517701820) (lf 12080775220)) (node (lf 11879653543) (lf 14967087323) (lf 3408183) (lf 7379508371979579588652))) (node (node (node (lf 1122313) (lf 8191093037137563779086) (lf 1122313) (lf 1122313)) (lf 3825541145) (lf 16443547845) (lf 109964250185800)) (node (lf 12416393353) (lf 106115557105825) (lf 2056403) (lf 1116999922857476160)) (node (lf 11208532131) (lf 8043744303020015894674) (lf 8523817025) (lf 10604478494)) (node (lf 130304007577765) (lf 139103053717661) (lf 3211591) (lf 1114120))) (node (node (node (lf 7379454317793767399556) (lf 129757136912476) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 35738222026805) (lf 136354878750920) (lf 116561320050772)) (node (lf 120957017759898) (lf 7822338331541218279556) (lf 16443416757) (lf 15302418532)) (node (lf 8412526040113757855906) (lf 122060220809366) (lf 3227913) (lf 1008901984512376878)) (node (lf 105015240155279) (lf 69825364451359) (lf 3539287) (lf 103363622961166))) (node (node (lf 97317584773263) (lf 106115557073053) (lf 16040943843) (lf 13087604776)) (node (lf 122606352326811) (lf 1646729) (lf 2072701) (lf 123155772473440)) (node (lf 1384489) (lf 15101141145) (lf 3391779) (lf 15033663584)) (node (lf 1369129474381414440) (lf 6510338081) (lf 3457383) (lf 129753110380576))))) (node (node (node (node (node (lf 1106053) (lf 120957285662756) (lf 1106053) (lf 1106053)) (lf 106114751766697) (lf 794657) (lf 3195245)) (node (lf 792721505079378056) (lf 139100905906333) (lf 1639370194860933164) (lf 900827139401121836)) (node (lf 87421577519247) (lf 1794253) (lf 114852565098911132447113276) (lf 963857191340261406)) (node (lf 31338833158153) (lf 1117010369560772760) (lf 3408169) (lf 16644276344))) (node (node (node (lf 1105927) (lf 129754989428796) (lf 1105927) (lf 1105927)) (lf 134153036538020) (lf 64328745918501) (lf 3449251)) (node (lf 1253401) (lf 1581121) (lf 140203773452463) (lf 954870335466537012)) (node (lf 106113677893777) (lf 14966972559) (lf 14093884496544365527102) (lf 14228258900)) (node (lf 101716168319113) (lf 16846151899) (lf 3359035) (lf 7822320312737077985344))) (node (node (node (lf 92919001325703) (lf 8191093047033168429088) (lf 92919001325703) (lf 92919001325703)) (lf 16711622837) (lf 1892455) (lf 1179659)) (node (lf 10404369013426299748362) (lf 869299194036617376) (lf 8121131061) (lf 14228676692)) (node (lf 55528088969251) (lf 14295916741) (lf 8120967233) (lf 1008898685977493544)) (node (lf 1062952877965025444) (lf 9298154428528259072156) (lf 3178833) (lf 122054918258696))) (node (node (lf 1171471) (lf 35738221977645) (lf 136354744303784) (lf 139651064234110)) (node (lf 18144022454287) (lf 179227241136200) (lf 2056315) (lf 16913031292)) (node (lf 1368103) (lf 15101255833) (lf 3260687) (lf 1116994972639232058)) (node (lf 1071961176731410598) (lf 9371954918371161194702) (lf 3277149) (lf 130851414065166)))) (node (node (node (node (lf 1597573) (lf 1441840) (lf 1597573) (lf 1597573)) (lf 797232803100295312) (lf 15101304993) (lf 3342701)) (node (lf 679955) (lf 4228341807) (lf 1135037413930598604) (lf 13087637548)) (node (lf 122608365592719) (lf 1794255) (lf 139104664527069) (lf 900812294115098664)) (node (lf 10920724715757726105608) (lf 6241869907) (lf 3178801) (lf 8265042151815214858270))) (node (node (node (lf 122887) (lf 130855037943876) (lf 122887) (lf 122887)) (lf 1515687) (lf 15906676963) (lf 3375485)) (node (lf 31338296188937) (lf 4362575905) (lf 1144045712428351662) (lf 1135014320561684532)) (node (lf 123708011454617) (lf 22549364808) (lf 140204511707358) (lf 15033565280)) (node (lf 11879653513) (lf 68725987057749) (lf 3350935) (lf 123158724870216))) (node (node (node (lf 110511187435657) (lf 103365904662576) (lf 110511187435657) (lf 110511187435657)) (lf 12416524441) (lf 16040911075) (lf 13087473688)) (node (lf 8043618171440365453450) (lf 1859779) (lf 16712114405) (lf 14362894422)) (node (lf 55528894341157) (lf 1098999269653364932) (lf 1729451534196670528) (lf 1144006674798854184)) (node (lf 61027123601455) (lf 69825498701915) (lf 3293521) (lf 8191093033839028895752))) (node (node (lf 6420178585566483398790) (lf 106115557187765) (lf 8255283307) (lf 878296496611885096)) (node (lf 52229017165839) (lf 598085) (lf 8255135803) (lf 1144050657881211000)) (node (lf 6912598055) (lf 15101239497) (lf 3195163) (lf 1117009266290393172)) (node (lf 1450033) (lf 9371954918370892693662) (lf 3514795) (lf 107762474844186)))) (node (node (node (node (lf 1597579) (lf 1818718) (lf 1597579) (lf 1597579)) (lf 64325255864357) (lf 6913024035) (lf 3482023)) (node (lf 5704687641) (lf 12953575583) (lf 9298226494919463764140) (lf 900827139535339566)) (node (lf 1297089471455674392) (lf 1925339) (lf 1139548161054703836) (lf 1135001673762045996)) (node (lf 92919941079177) (lf 6107586587) (lf 3391797) (lf 7379562412976084877352))) (node (node (node (lf 11208302727) (lf 129757271130206) (lf 11208302727) (lf 11208302727)) (lf 3825639465) (lf 16443613413) (lf 3309953)) (node (lf 101715631349897) (lf 106115691421857) (lf 2056437) (lf 1144021520219095098)) (node (lf 8265006124671624741008) (lf 5839167571) (lf 8523849849) (lf 756691609286148126)) (node (lf 59926672416805) (lf 1567320846489067604) (lf 3227973) (lf 78074452492296))) (node (node (node (lf 7379454313395251101828) (lf 129754989428796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1126004373065261210) (lf 16711983305) (lf 107214464581684)) (node (lf 121508719730843) (lf 178127595176005) (lf 16980549845) (lf 15033983072)) (node (lf 125906229469349) (lf 1540282755446358038) (lf 3383707) (lf 1135001674567352364)) (node (lf 11142328850567662002214) (lf 69825498701855) (lf 3424599) (lf 90169483231246))) (node (node (lf 7600842271574514024582) (lf 106115557138605) (lf 16040960235) (lf 954870334661230632)) (node (lf 52231030431759) (lf 1646789) (lf 17114816747) (lf 95667981778990)) (node (lf 15503515811) (lf 14295834777) (lf 3244321) (lf 1117010365802020950)) (node (lf 35737416605737) (lf 6510338141) (lf 3359079) (lf 90170691190816)))) (node (node (node (node (lf 7158066364012550996100) (lf 120958090969136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103366442524836) (lf 1876069) (lf 3506547)) (node (lf 5838725143) (lf 17114325179) (lf 69826438291503) (lf 1135014320159031342)) (node (lf 106113677910173) (lf 14832738501) (lf 1139544861982818492) (lf 900825488254632000)) (node (lf 11342766217) (lf 14832853203) (lf 3424567) (lf 109962706092076))) (node (node (node (lf 40134926082057) (lf 107761669537806) (lf 40134926082057) (lf 40134926082057)) (lf 8120639529) (lf 15369543845) (lf 116561319952468)) (node (lf 828750302635278472) (lf 106115288670369) (lf 137455329886418) (lf 1144021520621748288)) (node (lf 15235063971) (lf 1744981) (lf 8523620417) (lf 1116979579476443166)) (node (lf 130304812916909) (lf 9298167940976811344076) (lf 3227975) (lf 96766150443016))) (node (node (node (lf 122891) (lf 129757271130206) (lf 122891) (lf 122891)) (lf 35738222026797) (lf 136354878750888) (lf 123158389817440)) (node (lf 990895282853224602) (lf 8412634141899923931268) (lf 2039929) (lf 1135032463510175844)) (node (lf 8412490009117514285188) (lf 16711868629) (lf 3326217) (lf 1116988375569465390)) (node (lf 131404458762415) (lf 69825364418591) (lf 3391835) (lf 107761669537806))) (node (node (lf 97317584773257) (lf 139101174472877) (lf 16846282987) (lf 1135014319756378152)) (node (lf 88521357582479) (lf 876635) (lf 8389615709) (lf 125354795728996)) (node (lf 22542605918217) (lf 16711950489) (lf 3457315) (lf 1117015863360159840)) (node (lf 106114751783085) (lf 6510338081) (lf 3506535) (lf 1343524))))) (node (node (node (node (node (lf 1138821) (lf 122056797306916) (lf 1138821) (lf 1138821)) (lf 106114751766673) (lf 15101321437) (lf 3244397)) (node (lf 96767761850504) (lf 7084401006900703232156) (lf 1639378441399517228) (lf 954870334929666092)) (node (lf 105014032031887) (lf 1925325) (lf 139105067180253) (lf 1008893187614048286)) (node (lf 31339370061833) (lf 1117015867118911640) (lf 3457321) (lf 16912711804))) (node (node (node (lf 1006706695) (lf 120959433146436) (lf 1006706695) (lf 1006706695)) (lf 466983) (lf 59930162274341) (lf 3473785)) (node (lf 2214797335) (lf 35738222010417) (lf 1144045712696983726) (lf 1008913530995081268)) (node (lf 123705863938193) (lf 16040714383) (lf 140204578824415) (lf 1008923973939626070)) (node (lf 11342749833) (lf 14967070875) (lf 3391803) (lf 8265042170506912530496))) (node (node (node (lf 84122371432581) (lf 120957017227296) (lf 84122371432581) (lf 84122371432581)) (lf 12953526441) (lf 7449927779) (lf 1597584)) (node (lf 102815008792731) (lf 869298094524989600) (lf 8389566517) (lf 1135023667417153620)) (node (lf 29140078370853) (lf 14832804037) (lf 1729451534465302624) (lf 1026913084487008296)) (node (lf 1433647) (lf 9298167940976408625308) (lf 3211601) (lf 129751499767816))) (node (node (lf 1215988393071165446) (lf 68723570810925) (lf 1925227) (lf 963877533244899358)) (node (lf 52229017165851) (lf 179226167279622) (lf 8523849851) (lf 17046683659)) (node (lf 3154452519) (lf 16711868617) (lf 3293455) (lf 1008922875233304660)) (node (lf 1071953480082833550) (lf 8265145767599913156766) (lf 3342685) (lf 90170288537626)))) (node (node (node (node (lf 1204359) (lf 1540156) (lf 1204359) (lf 1204359)) (lf 864788446912512144) (lf 123709958095008) (lf 3162479)) (node (lf 10403111059) (lf 4228243487) (lf 1135037413930598572) (lf 1135014320024813612)) (node (lf 8191210140627843104918) (lf 1925327) (lf 139104664527037) (lf 11275468840)) (node (lf 10920724719606218145800) (lf 6241869851) (lf 3244337) (lf 109961766567966))) (node (node (node (lf 319495) (lf 122060555403356) (lf 319495) (lf 319495)) (lf 1564839) (lf 15369789637) (lf 3416479)) (node (lf 88520954929289) (lf 4362543153) (lf 1007699) (lf 1144021519816441908)) (node (lf 123708011454609) (lf 2752584) (lf 140204511707326) (lf 1144037460319125600)) (node (lf 12416524425) (lf 12839492374438441861204) (lf 3547567) (lf 139651399532616))) (node (node (node (lf 110512261177481) (lf 107763951239216) (lf 110512261177481) (lf 110512261177481)) (lf 1414197357364871227) (lf 16040911015) (lf 1135014318682636312)) (node (lf 8043618172539877081226) (lf 1613893) (lf 16712114389) (lf 1144031966183538774)) (node (lf 10773348927599370633253) (lf 1761367) (lf 1729450434685042752) (lf 954857689472204844)) (node (lf 61026184060943) (lf 53332690034719) (lf 3342673) (lf 8117360100739585015816))) (node (node (lf 7600770206283894702214) (lf 139101174472891) (lf 7449960547) (lf 878300894658461736)) (node (lf 17044242358287) (lf 4899512329) (lf 17114833147) (lf 1144052856904466556)) (node (lf 11342766243) (lf 16711950549) (lf 3277083) (lf 1135023664799907924)) (node (lf 26941189365801) (lf 9371950412022486253726) (lf 3375461) (lf 120956614574106)))) (node (node (node (node (lf 1335443) (lf 1933420) (lf 1335443) (lf 1335443)) (lf 4094074917) (lf 15504023779) (lf 3359091)) (node (lf 151738242203672) (lf 17114341567) (lf 1135037413527748780) (lf 954870335063883822)) (node (lf 10625756967207516225560) (lf 1794187) (lf 1139548161054703804) (lf 864786795630952494)) (node (lf 11342766245) (lf 8255135771) (lf 3473717) (lf 9371846801737359360040))) (node (node (node (lf 10134610055) (lf 130856782774366) (lf 10134610055) (lf 10134610055)) (lf 3825639449) (lf 15906676933) (lf 13087506576)) (node (lf 10805780617) (lf 106115691323553) (lf 2007267) (lf 1008913531800387648)) (node (lf 8265006124671490523280) (lf 6107619411) (lf 8523849825) (lf 963857192145567774)) (node (lf 59927477755949) (lf 139103322218709) (lf 3260741) (lf 84671522357256))) (node (node (node (lf 7379454317793297612932) (lf 130855037943876) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 137451705688218) (lf 16711983273) (lf 107214867234874)) (node (lf 121508719763613) (lf 125908377247941) (lf 16980549813) (lf 1117015865977405536)) (node (lf 125906229502117) (lf 14967038163) (lf 3178761) (lf 1144008873822109740)) (node (lf 97318524477583) (lf 69825364451415) (lf 3473751) (lf 1163278))) (node (node (lf 88520417992841) (lf 106115557138589) (lf 15906726115) (lf 1008913530189774888)) (node (lf 86441664369572614550798358) (lf 13490495625) (lf 17114816699) (lf 98966516662324)) (node (lf 15503581351) (lf 16711852185) (lf 3277089) (lf 1144031963566293078)) (node (lf 1369121227842879528) (lf 53332690051105) (lf 3408231) (lf 1310752)))) (node (node (node (node (lf 11074084997) (lf 122057602613296) (lf 11074084997) (lf 11074084997)) (lf 1098981675520925860) (lf 59930162520133) (lf 3252619)) (node (lf 10671562903) (lf 12819226783) (lf 1648386740300103782) (lf 878304193998700596)) (node (lf 106113677910169) (lf 15906480325) (lf 2089087) (lf 12886081600)) (node (lf 101716705222821) (lf 16846135515) (lf 3473719) (lf 8412724199592309817390))) (node (node (node (lf 1188989885655097350) (lf 8117360104038119899150) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 12953526453) (lf 130307497435301) (lf 123154967126112)) (node (lf 1269787) (lf 869299194305118384) (lf 2007157) (lf 13422362635)) (node (lf 124255955353763) (lf 5704933445) (lf 8389599329) (lf 1144001177240715294)) (node (lf 130304812884133) (lf 8265136760400524181660) (lf 3162443) (lf 103363220307976))) (node (node (node (lf 221195) (lf 8117450194722365145136) (lf 221195) (lf 221195)) (lf 33539064504365) (lf 126459139653800) (lf 1597596)) (node (lf 120958896808090) (lf 8412670170696942895236) (lf 206716307144760) (lf 1144039662764933220)) (node (lf 8412526037914533249156) (lf 14430150809) (lf 3162383) (lf 1135002774078980142)) (node (lf 131403519221903) (lf 12913153249393756520478) (lf 3490139) (lf 120955809267726))) (node (node (lf 87970662170760) (lf 139101174472861) (lf 1941613) (lf 878300894926897196)) (node (lf 122606352326807) (lf 181426532859914) (lf 8389566573) (lf 1278096)) (node (lf 26940786663433) (lf 16711753881) (lf 3522851) (lf 1144037461124431968)) (node (lf 97318524526737) (lf 794717) (lf 3539303) (lf 96768029491236))))))
set_option maxRecDepth 524288 in
private def p14710 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x168c2ed835510de0e341d840118022057a2bbc5a30bb5159649481150aee1592495c0e500cd24a60768066924f0d5c19d462980c618a221fc43f12112496013803e924702a401f43f587ea0eba47ec31f11f9014600f80509243054400e491f82060c94468491d80ee0c9c03888cb11a1246e23c891988ee12f248bc2e9038e1114254491591d612f423c831a921b0184193847508722432489c41d05a924460bd80408c230c7c308490f802e0572308c43f0c212436218890a81fb01ec30081df00e2040407e88cb03360af4107490b8642123435ec50d0a0e23ac35e84bc921311d40dd8490920f03c4033490580ee00c417c805291fb10dc47e490386820b4a057c1bb015d17a6011843f05c116fe21585e90b7d2406180830f092115be037803704650bfe2b782fe91ff11d424848f3864a0faa307c345069612f2062c38f018902be00f807d03420834479821103b202bc30740b587160ec2057c0b5015d23d621c84909177135428c48878b72155a028c1a700a118d643980668c5f022c061462b82f6083a244c501091118a619188868c4b14042434431827a10c230fc5df0bed18760e3807488830bf41d944338866110425e461b81e6168a30cc2f900b1185601380668c1f23d402844318862113420d460180f6077c19380728be7069c02b457f827215fa2f8c4f7053a094a2f6c1cf10f116be23481cf094506660cc81a9046516b602f88ba818b017c06240c380be030a033c05d00cd15ee2d7857a8afb18942be45698b5a15a22cfc62b0b3d000e31580028b0318ac2c043998bda0e622ecc5ed0bb104e630a81388bd318542f945df8c5e18622d0c62f0b41154e31785528bbb18bc2f845a78c5e169a2e1c5e90c6916f630f85bc8b3b18a42ce45518c5215422e0c6290c1d12ce30e84b28b7f186c25944738c0211ca1ccc5df073116862ee839885ff170c17f459f8b820bfa2cec5bf05fd08a62d082288aff167c114457d8b3a08a209cc57d027115ee2bf81388aa715ec09c40038aa6000a2a8c551000521e602e887891fb008416e48c5859223121f6c2c907d90b1e03182c68197018c06540cd80c60332067c063019d01b6030806c90cf0184433407580c201d2064c06301910cee165833a85b70b2416d441b859a106a16cc2c905b10b8616482e085bf0b2416f42dd85920b72039c06100e501be030806e80e30c9c03848fb881a235a475c39f11d5235e18e88d691f30c0418683be826701ec03080f9058e04cc007808f056e0af403688f783ae08ca309c5e90c25233629084a288130c941cd8409119923d615e803480b701f417d805a806b00cc01a48f3856e077410748f1888a117a01ac035046523be23484a2912b22540c446078c0e12122aec5ad0ab921f6178832e80b702dc0d6805980b2001402d459b85920c741a3802305b5058e11484b310fa166a0adc1630016056a038c0610072078403848ed820a08ca475c39d0979168e11485af0b4515b6315856c882f1194231841708a123a6265851691cf007c0d3816291730b2418e82f9004222e235ec2cb06351846164802305b9179635b86bd0a721aea2dbc5e50c2216da472c4030765238e15481f88bf318942fc45938b5a164a30cc61909652386008815c8ae717b42b946058bc2171a2c7c6050c56171a2adc55b0c3e163a2b5c61f0ad5175631285d48af316b42bc48df88fa11ec25e48d580c2235208cc2a902312376164802105ee0b7246dc4f304a5236616684bc8b5318ac2d445ab8c2216aa46bc347077d15de30885768bc318ac2f048d580e601d4469c031010d2346030803100ee01ba2b7c6110add233e01080568b2317a42c848cd82060f9a465c0fd020208ca464c16910c5182e2f4860a87db008c16f43e987da0c341f448c7861e0c541f348a3853a228a462c02105ee0b7a2afc55f0c52155a461c44f02f123062d985c6917f187c2ad48bd8c56181245dc39301e2030a2d9c62b0b6522e61a382da8c6316f430f85628b4b18c42d244c5813a1742029c0b700a508e62628238916f0d0c25e4595852a0b1211cc2390b2922b612182208ba3130c43784df115a174245ac4d7044522ce277852c916309e411f88af89ae0882456c6310c41063e11e818e8b0f18542c348ab89de145a0c7c18f1153137c2c386150c4d229e11f82208c4708f426281470b2b137c10c85950c45229614b82c48c2f175c2fdc6150bf515562aa8617096516563178594914713dc29845998aaa166411445f58c6217d2450c4d90445227e150853303b208ca44ec1590885226e110815e913302cc1194897854614ca146c28d09d6093a02ac2fb00a922562fa86310b05147631885d083d30bb43e041e783ce08bc0f4451b827605e2163c3a101910b0e28e84b50a3508ae163822b0585181e30385b58c3e16d2449c06100e1224611f82c0911f18442f2488d884e0b52445c475063522260e78068910f0e9c18d488580520102034c05d00d1220e0d6805491030924162487f86aa12cc2e9887d8c5e18622dcc6290b7107ae14981ea90f7068402a4879805a01a243bc1a700a921d615184ef10d921ce314855e815f02bc11948718ada18ac2b0486f866a0d52436c3e30a6121ae0b9823290d30a7427b825490cf0c9c03a4865894a05dc22841ab882210aa0cdc1ab033608ca431c4110895) (q (ReplayFast.packedGroup 6 0x27c42e385b3111a1ff43fb82ed00d627c42e385b3034e007c01882fb00ae02ec500828080d701ac4f885c70b66069c00f803105da0bec02b80bb0503244c1408392922704ec09e84511226117a1c9c2d5083a057c11084e108c90a064f885c50b72173430985c70b66276416982d5067a107422f815f02ba1114141828105d20b9440c8813000211a424f83c10b3e0f5c203881480d727c42e3856d00620c9c44981a7003e00c417d8057064e0e4c03587e901862052477c2fb13a5235628f88ee8533260c44641e585320792007c3250212003c067410d83c60434433406b864a01ac46a8a0183c6078444c406b834e00c4086806b126222624ffc21704d527f602f838f137e27ee4c085c4872700c400f8057034e00c41c981e11263113c28d439381762264476893085ff017c1c982ff018527e61a080b493ef0e8406549f380be27ca487c3c307820d24475421182b622c410848b38012243a085c031116500de01b810a814301ec050463f837a18fa48ac32112290c56190848d062a0ef24fac8c107bd27ce1c9859c92770c94018807912750a7e0378105053d27c6176832e93df034c07c82c7001f003c03749ed87f60cc24f5c305062a12524dbc5c7136d27a6192810300e5279e006801b02b115be1928074892f0c0418784948547232c2b740a183be0c9c23a84970956083403980a10546066a4f2c23f1385278617689e2916701e444940e785ea039a144c8b3051126160dd89e092cf08fc4b348f5837623d2493c3a3124d181e30382d4843f09e410f447b84862612218c47b0861278e460832e8c7f0c8431f48c191820b524f0c321035a007c21c890902ba04ec4eac13d05f627524efc2b103f1035628980d493bb069c02c44a188d212824e3c01f138d276e1ff833093b325ec4a049d785e2268a49bc39b126d03561d080d5078903ee07d83a701a203224eac45108bd274e44c805680a700c403b80529107008417c888293a30bb444648d985962362491c029124526ae4d5887c90db060c4dc44a78952129c151847d10d923ee1d080d311f5273e21b89a693330ec44478998928710dc16c45e9863e17a21fbc94312810f7e1fd832c81db03b41fb838b07bd27361c5859c895b00c403c8496894f12b418784a686b30d641f342898a66228c14b828893970f4c12644db89b622b2316c51d0c5927260b38188843f08fc26b821e938f06840ae42a1854214ca4e2c5cd0661055612084d902aa088a4e1c2950581190612282208b1715f42c581d48c7f144c24945698c8218fc00e43df8ad20f7a4e0c27b0455238e0d988e28a23144425e49ad836626b22c6c58d03ed26fe2008330937b090c10e45eb8bd601a24a2c945065500ae01580e900cd125e0ef849691c3001447045eb8ace184c25145698bd615a403349bb804e0cbc2ae804093730bc443e855d110926de1f98330929b0c144a649b580420b7a4d9c903118225624d8c0eb0c2916fe23484710b7d245e01688730b72245c03449af82ba056c09e821b097926b615481fa9357163c24249a985e60b4a4d3c2f5068e225a4d2c5b910e600b44ba8067069e25fa4d1c02905d1268627d8482933f10e4247424d813a21ba025c04b049a02f24b2c027007e22fc4b2499d817200fa4cdc8a90311265614a89949333172c1964997841208aa4cac249058126260148988932705240a5826a93230014008498f840e08aa4c6c01702bd262e0788614912f0c7416c443387c6225a170c43300460b8231ac0270c6a01024c4c2f3007d261e2e2832e930b136c111498391820cba4b6c96d065d20060da81b7100121c601380408b5b21c42d6498188d216724bfc0e307cd25f64b882ed12f7171c2d9890292f30e2c2cf43c7805a0ba21e0c3c1060a0f1a4bbc0d3058d25d601682e692e70e9c07d83e68c5f0e3c317497185da25024b7c02905cd25b646082d2892f0c9c449448f891e0c1c24b403d807a063a4b5c3a7019525a6176832c92cf04a413b82c092cb17241974963865e251c034496187360c8c18d495f87e60caa4aec5bd10f9256e29087b292b30ffc1954957867613c2233c46709f6124a4aac5f90baa112c2588354918f231c1f282a30a5d254e2e488bf124525462e4887c8c3f187c46445978b0e165a2c2c1890b0a10aa4a7c07b020604d2099c0d30265253618a84908bbb034c1d083be8b0b17742c240b98aba0cb2058c0b9016208ca31ac6350aad24661c783b089e3125c24884f11231252e0d181bb04212526192810300dd251e2b485ce928b16742e249438b8a21cc30a494188020cb249fc5c5065515762ae85ce8b7b16f42e446058c0a0ed249ec38f0b3d23ce08188f2841701ec30081df11960af40cf820a8aef15dc1aa458d90e61632279c00f00ad0956279825492770a7c085c10b00dd24e6016806691fb0bec02c416385f223f2053c0a702c516de1a089030b6e02d2495c50108060ed2061c08b018513de27b829d0a5d159607683f70ac9179e05a89290ad2179a20cc0271246155c439892a82eb05d420c813e926f101c1de493588d2121244cc0bb11310a7e037829f112523de0f081e304650a7e14f88f690f7007c018807910f524ce19e80b587ee02d2073c2db05ba10bc30740c381ce0e4c061493183c6235221fc31f087d23b608388ec925f1344271821e925b) (ReplayFast.packedGroup 6 0xe244bf42ef85de12ca2dac0e50a16019a2d8c5b10b6a21cc2dc85c902df24e44ba83d3065900760b7801c89eb13d4296488b80c20c9c4454605880218144a0487f877209fc16140f181e218d2433c939128e25a201bc037066118c60148630883f237c20f4349813621fa0f1c349126d039e18380e68243078c4334111852a048408843df87be251c49448d39252251c4f643af867a0eba442c1831109233608981da8f1f065c3c74139882a04e2465c1bb133d231e28585ec83bb21cc2dc81dc916f0f4c4294897860a0f9a447c2fb13b922360c18040886b10b421a48838ae203da23ec18310e1039e23e80e690f7182c4e2463185e22672120c24111951636318897483cb00b43ee40738b1a01a2037c07b03b5003e0378109001e00e40f280728adf00c42b7487781ca24e230fc4110c3d218e3c487850a721dea41bc4770835107e164831d12c1004600f801100ad069600f815d0482069401a808e8807100c20f482592ba275a405c297052213e20adc1bb034610e40ad43db8a260f6a1c0c0b705f60e02400c00100d51fe617a8610853f10dc14f479b8092011400e463f864e219c46980728c0f219423145f5863e10dc24645cb837e10e447345b790e617144f8450b90e617144df41df83be0c9c23a84a8874f103c1c0400f874e003a21ac435122908b6116822f05810b9618e8347126e0b9444b439387261712278c7c5095b01bc3db449f88d226aa1ebc30d07890d5e45f8950861f0c3c2038357118d0ed61da888f0b9626fa199c43d134d0cae01482ed0b8e17142e485b30b7222fc16a89d700821074222817b08b90bfe01482ed0be90b9620e89a083b7076c10787f6853f0bd422f420f85e2181a0edc0010f75075e49b89270a1506a618f8437033e0d14278419f863e0bd44a1410b917e172419941078a02120a082c23d0311027e48d849480f300844824059880a0cc202ac67f02961a2a000c00100f200c44418810806f163c49a40018f3612b408582ed1016016c04f800100f200c40d680548003042c03c800b003e1fd400081c703b601644038325006e24ec0cc832a80b311a41ef85cd0c262332000c7f508d200c403c889300da0c9440382ff07be1f9c2e685c5020e041430985b903320bec02c889902f2111424f82e905ca0f5c00089808217016c0d682ed00f2067c19280370216075c0ed82fb00b202ec119419f813e22342da85c9041d027e40b805b05da027c03c81a90216075c0ed819f006e066440041a9813e0c940cfc8150fee16dc409409f813e00c403c819f053e06a403c832b817623f20cfc30f006201e40d682fb0c7e067c02c409f813e042c0ed81d700f206b4400420f865610142df87f8813f0c940188079035a083c17d882500b2027c036420f806201e40ed806d052a083a288c09b0ba1027e04f810e8a17142c288419f833e20960d6807900b2075c0ed8898833f01b44ca820e8327067c0c9823290030bec44c8058842306ec0d184390422267a28cc4cb0a3113c60de848f0a1e13c23d7c41d11e11e764a68956892b144c190849483bb0f1c4ba893910f205b44318617139507660ec81dc8f370bec43d406f864a042403741dd83ba08ca3c7c03912611b4614b824b05810a8e03d89e903b6102c4a48039064a0a8a15ec23d13350a8e05882a3057a253a2dfc3f90655154e28089d8890711a4241455193f60cba17ec2fd075d15361a488b68a07140447244a585f60ae2238c0d313ed09be148826f11b504e60b5813888df274c01f441f8562046a1c8c471072216721ccc4d308850236046808b07310f6e06b83c0876308fc1194333880a0cca15cc01f10ed014e00f80528503129422e41f3871e0d041d841c587fe1eb2035c2ed00d5040606988f913dd01ae406806b020104d628183b282030cbc2e385b31206204a035c10100d6205c2068135038a2064234832f0b8a171c2d989a9067a172445f85b90b9a170c30989b912de26241a780a5070613741fc88cd0a4207cc2a641c5826a103424c832f0b8e16cc16a841f1352172445f85c50b720a6401489b905d226240bf88c9012617dc2a983f90da2154209ac32f0b8a16e409a8814826f00a44dc896f05d2262404d8a02826b10241a7896e826311bc2df41018f7604c45038101026e281c03580b7020201dc48f82fb00b206bc0ce891d11960a0409a82b50a661afc3c787af07aa0f6c19585c70b8a16cc4c0888d101504d609a83f10656171c2d9888d12062012098c101140e04c409bc1c510020bec3ce413180d6103405b807701ae04c409b82b9016e01dc17d8059033a232a140c807050220da080c06b0202247c41a8831043b0fcc2594101940e01ac03b80b70202071440488250366085c17d80590f3606bc10e4101881a02dc48f883500ee035c098813702020ae448e83f9107214cc4ad4a0780d6014603b8031016e0142502c4690b3d25ee2ec8354912b0a5c29944b392f60caa1ccc399096502b64648169015a2252501c86f0c2e232209ec13d08350e4e02f8392940306dc28189d988d2121a4e9c0930aa1244e14c87fc80d71fdc03582ed0f76181e43e85c9117e248a2fac95310f906ae26481ab10c617d42f745f3803e0bec2f94393871e2602140c4690501023e047801c8503109c0da860680d701ac40b41a5834a0654119406b85da))) (q (ReplayFast.packedGroup 6 0x13616582c906060f0c1a6404b84ee09e43bd80d90f09011e27c88d8802f005c0aa8047009602c413b8043048604b40368700809702c413b8749008e08f4058827904ee04b41b8824305260b1408283650096227c1e4876b0ee6131439d4047816209dc0238741016209e413b875f04da1d6427580430eba130409682590486013431085a5012207b4162828b049d024609680b104ee010c3ae82790ebe130412180970122063a04bc27904ee1d7c0b287250a6a1d82023c371008602c413b826d04f209643c287870e92011c02686210b4a0a343b1406d8526080c162404d847a137a025c12d07c6044405e4047898613043d840438486011c0588017114205541bb837d06d602f40258043009a09dc03688a511420b1414a843d07d21c24414406d8162005c12188a102aa0ddc1be8047017a012c021804d087204fa026c2b304060ec4229851a809709dc13c83c100da204a023c0b104ee04ac37f4017802e0ddc00b847b016209d4121804705760acc05e80450761011e00b80b104ee09e4023837107ad011600f8044808f02c413a812b002e012c23d8243017a011c09d837106be165439283e904ee1c2440a40499062209c2138804802f0124058827704ea1bcc02480b104ee005c13c870309021bf201cc80d036a1ff200bc049002e123c0588039025a09dc13c806d10b500e60248039002e123c058827704da09e41528243014a084c05e870f009a1fec418882b0682025c397856b07e215d42f1811713f207cc071883512d61fca024c0b104ee09d42478017023e012413c8039021e05c442d410f86fa118a024c11f048604ac05e8047009600e424780b104ea09dc13c815106fa01241b58153052a0a5c14983e90de21c24087886082a713440ca83b0823f090c09580bd009600e400b80b104ea09dc13c815106fa01241b582c5052e047c12182c5052e0a541f482930f0e12041d681530f321e7c0f7885082a7211c1fe885882a304ac025803908c904fe04388010105012626880b104ea090c159819907620694024411f8ea21d5429b8756821f07bc087404d89a202c413a804984861c14111403986fe00e417d80b10576055a01cc243009a02c401c86f9056a0ec201cc243045e0b14058827704ea123c00b837b009209e40368151016209e413b8275002e0dec1b4811f016e01b40cb8153027e00e40bb845c82a70f242e84151803a1c54389853f0e2104fe11782eb0486029409f82530a620a2425a8223032e113c14088e10a3504fe3e889651081024601d80bc80931be41bd82eb002e123c058827704f2029409580b700da1f3c17a885f00d6259441f401d906206d440240178162005c1bd837d04f209dc1b8815102a60244188830908ca090c02481a7003a1e6c0c982228123054400b812d016209dc13682430122032c20381108123005c20380b104f2005c1b88277078a05441bd837d012206b4232410f8e9a1d2c3a387350e8612041ee885c8123005c0878151016209e413b812d06e20af41218091058a00c414980748123005c09680b104ea0544041830304f209dc1b8815304860dec1be8705058a088c11784b9096e024409f879b08c9044614a870702210c261d0839d0121069602381958276088a0a9c309062e0f120a8c017025a055a00bc0b104ee09b413c8243078211ec00b80bd06860ddc1ba811f056a11c4048846502a2054c43583b106321bd420d890e802f02c413b8279078211ec13a801f002e01160ca813a802f02c413b8279078211ec00f82750686005c18b831107420e7c0488045135d005e058827704f20f041a1872508f609d413683c306120c0c18384f90e1603340658017052a0692385c01f016209d404889af06060c24022c01f008a2482383c00105891c160d386fb91c20ae2247c0b104f209d424743ad8f061da41d687788deb0c24181801c86330c64189801c8de31d843af85370eb518b626882208a0b07bc378418d8b0e0632058c0b10a0a048c11545058486088426888b1016208ac096812b07af1c0437d853f0e050af618083d684a71c1c129870b07a21c12129c3d307aa1caa0c9c4b7027d043e08f8295021d055e12180bc820b1e1c29a878881b314fc3c340b181b2055c0f6825309b6090c4de82211162050425f84d109b21bd41bd80bd056e04ac08f83690162064c0b281050e5e0af43c5873d0eea1d4c3c0877d0eca120427589cb04c60eb43168504857b0af43a5853f0e891cbe3b3876d0a7e1dba37ac2fb02ad036637a812301b11bd60ab82430e5e1bd2082c14103da07f4082472f8486088426884b504a604b415b811f024625ac2988862827704ec0ae43bf86060c441df404d8256013405e46f984861bd617d80bc8de3059c15e41058de21be437a870102ce041411e84c31151055e0ab89bc8e4f0f741264157915a1364268815708c704ac025846482af068c232846302ae05dc10647078e5e1c9c1ee87068e5310e42324725852e0ec20bbc29302ee0ec2387c8c501791c26384870f0ee20f743bf470f87aa0f4c3bb47098e721cdc1e8873e84a7090c1488221096a094a036c7030df60eb437c4039807201b22e8c7250e1e1c243948731013a08f42e841b7905606dc41141718ea21d541d6874e803b05c400e4619816e186246dc0b711f916762bc811489670174439859d00ce) (q (ReplayFast.packedGroup 6 0xa5c01e86ab12ce197a01ec03d008e0dec3264047807a0254186403d81461b8c1a083c301461ba414b804704ba0b3426086c1017a07b401e82c104b2031c33d823d09be18842d280df0c0e1a6a06fc647040e1a340f7828d0d5609b435940c78682011c1e186e904ba130436080bd03da00f4009830b0412080444981ad04b500f6166824905ee193401e816702d21a6c43286e0817b0d041e186e9052e011c12e822b058a096411f82f70d56188c1a6868c814701341b783410496011c1e183a101460a74160829711b213341bc8462814701341bc80a280ab015433c866f029a19b2051c04d06de0d041e180a306d21b24357837d012a1942051c0470682013412c824b114a0e840cc80c702460dbc05180df03fa02f40268341052e13341eb89670c6d037e0cc820d03720fa405e40a3808e0d0412588a5009a0dbc1d083110606004c185806d00fe081c03a843307c6129c2078453078a043c06f80ff05a21a1434a867301461a8a091c00d0026065a07fc6990cf21a2c05186a881bf19d434b868701461a92063c36f0742115c10480bd8c8618ec168863c809b0d04125804707861ba4452804d0412191a026c341018e133c1bb80bd008e092c1e186e9114a0a5c160819904b20b3402686ab0762055434683d708be2194326867b0d3608dc0f7404d899e0c4413b804c818f02f436080470682092c1e186e9114a0a5c160819901be0fa40dc8159099a031c32f40df87fa0e8205ec37f0682092c1b9804707861ba414b82c1003600340c886ab04ea116422a815d0179028e11a81ee808f097435c812906ca0f0c18882cb0616028c1188297052a0a4402382b50db21ad433583eb09a20d6c35786cf04c222da051c0a306ca092c15f80df0d1a0c4c1818493048a0eb40ac40df8c8e0d9412580a3057e09ec12a83b10256095a051c3c30dd20aec15b83650496037c2978533096a03fc0cd82330146048c125801b001a004c0fe81c302f2114c44d412386260c0c00d8013092612340fe845302f103fe188830b01fe0d6206fc36506260c0c18580df03fa12a4229848d06ca0c4c18580df03fa12a4229801b040a0aec125800d038618b40af40df85760d9412580a381460d94316815881470aec15b836504960f0c188830b003224bc13385f104c6048c08e80cf01be0d741f380a31129037e188830301bd098e15d83c306ca24bc13385f104c5037e1de80de84cf1a443578267101d098e407865304c6195a1b2c25d06ca0fb429f86b708e2049c31c447184ba19621b2c3ed0a7e11c4094c12906c911c600d800d0026006432e81250ad10fb612e86bb0c92049433043c38a3e0fb41e1426d847e0a4413682c0808f0c4c1888291008d10d609782c487db147c1a08369086a0dbc36283ed0d5510d637285370da90da6189831109a2236427c826d01b10d0635c825d86d209741b7834107420ff421a4341854a114c37083630d9a0b8c1a0446787fa1b02231c6c30dbe0b44364443586f21b0212ec2a504b90ff636d82d10d890fd61fa86b886d31b942a186d4819b0ff42f240c98622006406683690191056600d800d02b2058220dc6d50a8a1b8a1fec3fd0db214ec36b43fd8a8a14f437643f58dd214f436a43ed812a0df43264147859a0b240a381490d5a1b7426c844287d30b3416484cd08850f5e16682c90886115c4f343c38dc61ba429a86e481470c4400d8013061600641f380a3113e08cc0cd88c2878314e437143b18622133c02643ad84ee197a1d0c2c910210dd613c889086d71ab431186ea86d30f8c4514365825e18da1a6c27b0cbd0d0e26a834c844f1aac0c8c64d012a1b120c5c191044e062a02ac055028e0524354434184ba11543604319824e197a18bc01b001a10e40af430d86da1b12184c51d0499094e41e8253109d0bf6040864685ef19ec12386b885e713bc46c415988ae056215ec6e90dc614ec35c42b38cf6052c355429d86260c44125880b0581097637286e30a821ae212dc07f0c8d06f636a86e50a7e1b8a0bfc247040105ce0b9845082af055c341825f0d41055e12e825b0cfd04de4dd817f030e055c16982d5005a21f441289630b8a172446481cb10e616e445f81370bfe186c30a40438086160c0c4419986260c0c0de8198853717b44a3832e851322f42f083ff0a020bf4312421989de23a2047c3bb1175018e0318033011d08061498201058907be26381470432165c0f740c784ee229a058c0c7053602c20f7c1ef13910a0617b88ce84af192c32a80950cb504ae095888084ab08fc13a82be84a7073c42b42458072205a111c3ff10f61222109c32111b223ac44541f9834a222a04fc1bf013d07ce14e8256834b0e7418b830d086906660ca8492832f0df402b41958a12143c46c4193871614041fa4151830605420c7c2f1128105de2f0859f08ce0eca0b8c3f3071625120b2c3f3071626620abc2f31305055613d82c082a710f417a83ec82a3009c438855f111104ee0e786030c1a182c2e085930b9a16bc096c1f90a7a0cc208fc9bb12c60cbc4b2817d030a17144398067051e02642c5411787f21e8a088c4c3066a177a087c27713c9041609380e081b3134432040bd89a2091411140b184e6095204bc33d118902460d0807d0c3101ce17a8722809700b40e7807280870a3c04c8598802f02c400b80430095) (ReplayFast.packedGroup 6 0x241a082c393065d03fe0e7896281db0bb414c40e58b6e17b206fc2170e3503760ef844d0109036e2e385c50b9216cc45f82d505a601040a2846e819b017417885c70b8a21cc2dc88791272275c4b789b903a2126c0e9809d030a167c4e680cc819f017401482f10b8e17142e488730b7222fc43c893913ae25bc020816d051e02740c2857d0b4615c42ff844b0826167c4bc838f01ed03362be838f1105010e412816d05e226e44b2823b0085032604e80f70ae217541aa40c785e2278c4b689f1104a26e420884c90b9205a445f85850476262205ec1c1129902c64f181ab12d9025617889b2811f0bc44f889e312da20942e285c9099210442dc88bf085625bc4c485ef0136051a042c00d08ea0c9c030832103f2242a013c027023d01d619e89b480db0bc4442405584e2136a026c4690276121201ec2f103d1004e4d28986801b0e8400680130681006e4b485bd05d10066195832c802b00b40764013807a004c00680150dd60dcc036401589ba0064009836f06da0212009c2a5001a191c009829700360054026812f03c210d4115803d0d1e08fc17b825906d5013600d8019801a06f200ac01b001a191c1048203040e006401e80150dd5006e0068013007a006c026837f011d0136363864f012a1ab413b866280371b443238125025e013433140198c8e0c4c18182070925005633e86c70d3a1a3c06f84c30a09004e087800d802a02c41fa800d0cbe09fc3238125132d003632f827f0c8e0494115865f04fe191c09280b1002a01b417583110606006c006801306160064101820704de057c265824b06ce0dcc17d845513860f943ce815d019e01d407f80550f9a20ec4218419108901560a08159043e0152058c06d002a02c405e88b106f2047205ec01500da0ee4323812706f202c4188830b06c2103c1f780bd057902c603680150c8e0c4418580c7024e0ee41bc83610192103c1f780b104fe0af2058c0b1101e1aac346825f0d6503261dc82850209031e036837b06da095a027c2fb00fd0056323801b001a004c18584ef032e0054063804f07e221d4066812f10fe03240cd813f02c20824101805500ea1f543f387f501ca219a066c04f10ea031c00a84ef032e006406d8259019a0b0c43483b9058d036e02784ef018e065c06e80db019204aa06dc0dd009e21d4188801904e6033c06d40dd802a13bc0cb851710aa134c10c80dc81b7191c09383b901b5037636d86e30d56109c11c40cd82ae1ac40c8869e809f01b406684590c8e013c00a80dd041205ca066c1fd019a096406384ef032e00544f381730d1a091415d87f7080a0552066c179097e031c1668015043213bc0cb89e702b2117443285f100aa1a3406686e30d56097c34985050ce105e600a88aa82b30b341648398819b13bc0cb819b0199055634486a70cee188c36b412b83e60a1a024c2d512060122063c01509de01b406384cb04321454142837306f20efa063c06d05f6005406380dd80d60bf2066c6e30d56033411c40c7802a13bc0cb806d0c8e081c0b9815506f6031c161828504ad031e323820702e60ee432f401580da191c1898303059a0054009830b018e06640cd86bd02f2124410381ff02e621d403a81730c8e0bec18c807e818f01b4063845902aa04ac1bd80dc825713bc0cb822681bb191c0b982970255031e0cd80c709de065c066c2b30db5031e2778197062e147c03682eb09f60c4c18182cd002a0c2c0ca86bd018e26cc42587cb10920aac014832f12da26e42e685c50b92061c2e185b9117e15242a5896f007e0fe428840c785f601b632f806d0c8e049c092808f010a132c0e1408f868201b43238125019901b601e86e50cbe0214323831306220b3418580190996023c0ac824b00da09fc17982c1138608ac137822f019e0824255845108be037411080c681bb0c4c18182cd002a0c2c35e80dc82b3197c047808509960c4c18181ef02b213bc248817f077614520acc1ef02b202120f7c0850d82114c0f781fd89960bca0f7c3f506c61b3417186e0811f02143238285131e023c233848b058608641dc83f4811f0a141b7808f09de0fd20e1c2f307e905fe04286c10682065c06383fc82b30fd41b78466819b00f43314085819a070c32382cd0592004c185810f09a60af40af812f02b208240bf8247086a08ac14a819500ea02140d3844282b3070c066815f0c8e0af4097810f06260c2c0ac822b040612ac116841682b3134c16682c90036003413e8279032a227208ec6650cc214ec32c40cd838604740ac80cc823b070c3238313061607bc0978465023a05fc25541ef8386057e0af86e882b3119c0ac81ee81ff07f436c80ff0cd507f60fe866907a2199a0fec3d507ba1b2a0f7c1c3021d0476232811d08b5070e10081c303de1194323834103fa0a5c1048434840307bc0de41fd8682091c2324197859a0b2c0cb41ef83861b040aa83fc8387066c0e141e1807a191c09782071382198a0e1c03d0dc9066e26982f2832f135c25e419184ca1a020bcc4ef0a3105ce20d86b882bf0f0436a415985920b2c1db834282ab135417941478a3a21ba094c3ab0b3d048e035881a823b0b340b9410f807a0f0c37740ff87a61b3a06fc141028d011e1ce8046818f13341eb40bd823a043a051c1e10f1d00f627d803c808f12ec187403d814606f41a083c30dd2)))) (q (q (ReplayFast.packedGroup 6 0x178448c800f801e1eda027c7f702c2204a010c119102100163fb80050042013c04240a7863a0d1c17a89a705b610ec0048007012f249c20f40858fee204445c8059841e1eea01bc32108ea00da027c04f080a11fc176849912d2171c2e285b30b72274402c87d5005a0f7c4338975100e038c1a7839b0646101c1f3405992d2172445f85c50b72171c2d9880100d61ee40f680ac809f101402782ed093225a404b80a90b8e16a42d982d5083a021402c87e3064211d417d848d09f6144c3ed82ad014e06b4232892f042e264c3c840a7810602ca02cc80100020c8423a8058810b1f1c3da832108ea037402cc48d0a2602f2027c2ed10120c8423a840512d2171408d803781ba0212010c0050fee008402780a7018600dc05a802d11a611a440888b905ea1f14172860b0b9a016201bc04f014e030c40884051172269c20e8037036a05e40ed820f0f69030e40188b902e9029e41688b9041e1f22027c2ed1225008640b800501aa008400287f7005a0bb41ef881505da019420384050e5a013c3d64021814e1fdc00280210ffa03a43f1882b106a076c45c83fb10421f1c17880c281d3001406ac9cf1021030e014800c814f1f5c04680a703b62032053c7f7000a00843fe89e108460bb44b684c913e2173c2bc85cd0b22171c2d4856d0fee0cf4190881507f6030c19f87e9014e0354407402180421ff2025c16310590086010804b01cf1f8c4e787dc80970184192804b11720054415404b864a018400a87c71056076c1788029063a0d1c17a89a710420b6c217804b0012075c42a402185da101c01080bb85f610143d6402180420184192808d002b0e6c190801480430bfc3da401580aa0c840108014808703941768299008502e6176896d13e227840ee85c4816708ac38e409785da00b41ef886712d2006c07485c70b8a16cc43985b905a60b5443c8975084605b44378617089502360ed806a809722342ad81831359011e15882ad1099008628681e2802b011c48d400d81722232002c7f7000a204c0b9804b0ffa023404b817f001a0bd401680151029003607587bb001a00840e3850b10f1025e01685b50fd1023601c84010662171c2f088bd0a021104312404d8a020524241404b8fee00140b988130ffa05fc07587bb0802206419885c70bc222f4083892b083a025a010c02101ce0bd40aa82d7016500764028469005a017400e8889039e04ec026804b13b215842f58421084a05142738a05011a000a00ac15d002902ce19184a90956113c229852b11320e141f08386800b1f5c0c7800500022032002c18f000a204c0b987f702ce064419384010662173c2bc85cd0b2200c400082f90072051c46780a5016602ec09581148323100419885c70b9a16440c885e1000200e417c84011032205401b841d032b24cc4da4191800204242b781c70072277a0b3c7f7102610040b983310b8e17843f4838f0a05001640981730fee00143ea81670fb90016002818f100220420c7c7f7102605843dd417f82ce20420bcc20f0f7905d610787b8828f00c40a34173800a205a0b3c42702cd03ae0c785c510e621e42dc89d702da0bc44b785c9117e171c2f083f701d203ac01683df080221c40c2892c816b21f4178802d07be01742e285c910e616e445f8879005626c44eb896f10e205b40c285a30bfe176c1aa84b1066e260422540ad85da00a431889d7008202b416a4043805a0cbc2e2896310e6010c49c4005902600143fb897d0169038600484f2800b001440987f7023205cc3dc87c10352067c0ed87bf01c20d2c03f8217044a1bda0b9c2f10052063c2e285c90b7222fc4eb8445008205ec14f881082bf172445f80291222057a0b3c2ed118225c20b0c2f10052254c0c7415f8b8e17142d985b905aa1ebc174410b889a20da002c119000a1fdc05a810a82bb15942f3834f067a02941d3410b88ea021c0ac810b10361ef40cf85f505e20cf427d86048217100423a810b033e17d419e84fb076902a6054863082171f04085880282b3209c3e182f505e21c8a085c18f0aba01b2002c119000a02d60b18810800b04643fb810b137e021c08585c9117e00143de82f1124500162e385e10802056417582f10f821f2418f8437033e231c16e833d0f6a001448c80b509e105662e488bf0b8e1784200815900da1f043e482f5063e10dc0cf88c70e420b7419e87b5081e001448c84ac82b3248c3dc410b8f86201440e82f1021601b208dc7d5005a0f7c48b8323100d04663fb897d1025029e0d982a9042e26b4471811904d2046c135818102ce0a3c27580a682af017c49e4085810a02f421685130919032623282f9087a26d426781ad09c60ddc2f9801111c206e4110400d8042039c17c81ad11ba26d422f846506020d2c1a2844f089a05d427184bd001a08cc0ec85290955018e234802d00ba0cbc082896302e2171c2e281d3140a21cc2dc838d12720324173400d801a018a0aac00d0c510156006831a806b0be421e8431034e05544ee88dd136a1bec4c88305060e136c02a8243050600d4307852909f1055617c82b8828f05ec0ce81af03ee23b430e412f8aa6163c4ed412b91ee038c31f4127864223d2092c1a1000206ec21c894b041a01140f540bd801a0c8444581a50179047e48b83ff0b8a25a208ec47505da27c44f185c5083a240448b410f8b5a) (q (ReplayFast.packedGroup 6 0x1ef44dc896f1312052c1a780a5081a00541c183db103e24bc08b403985da00e2025c0ed104101263fe8049000e012c1768299009e1eea024c00713c201e40a681b1009201dc4f885c50b7221cc2e685c305da25b42148423083a012c002806d0fae02e443c8939078e25d40e481f1066a112c2fb85fd0bbe176408e883309fa1c9c2a5406d85da01b203cc00713e217142dc88730b9a164417689e10846012c03c8007000a0bb401c87d6809301dc00389f10b8e16cc17682cf009101de00389e1083a012c03b81b1048a0c8447f881880ef001c4f885c50b7221cc2e6859105da2784211804b00ee01e643c8939078e25d40e481cb089602742ff85a303020abc0fd4077800e012c00282ed0072278420e82ed0532007419087e508ea23fc049848c80db01dc17d88db0e3206bc0ce88b5092e0904468404b90da1eec003800505da00e407287d6807301dc17d8722803b01ac3f14007800e2032006c979136d001e0038810801711a43ee81e50bda073c2b388730bd616442e2812c800f00743fe8005000e012c45c803900da0bc4014800d001605441a780e70812273c1fc883480db273c3e34039917221b40da831d068e269c206841d087610bc49a88eb0c12235c1de85ab01ae13ec01c87be809721b445c87c8803b204400e87fd10da001403c87ba803b1ff4003801d009620cc41887df0bda058c2b187c3117e01b2025c7fd000a044c003807f009621b43da404b809601a62f688730b8a276a025c0690095007623f808b10661f7c23485ed039e0174016801d0ac221cc2f58a050b8a0f34198408b8fae06d402e802d103211a4444856110e622f42e2848702520cc2005c06d110e25ba003c005000e002c3ee88031036022c03b891d035e236a005c80d000a1ff443687bb00f21f5a003c00b000e22e440840938a260702003c00b000a20340038803011721b43e04007863a0d1c4e789a705ea23ec16d843b0012001c04580970f8a024c41a408b91f6022c1788093101203743f9409390da024a045c8fb0f6e022c05e40938f721f9c17880d480172034005881280730aac4ff400b801600e4408807f82c6205a033c3f30716017419681710b8e17142f080c909d20eca01cc00b00ce0bac408803900eb0ffc19885c704460a2420e807480cf0cbc2e28873127216e44ba809d078e17342c885c70ada00b44b181cb03920014089800b09321ff40da806707e6030c0ab846b08da112c2fb85fd0bfe169c2ec83550672168c0c081fb054e093c0624067800a0cbc2e385e10b9a170c2e28873127216e44ba87fd036a02742c088bd005a258c0e581c9016e0bec14482230c4a019c1268335084211b42e985db036a177c2d18215084a06040a740678a020d3c0c983dd067a151c26e8384801701fc033806501021f043e387b9063e11d421b85f501260bac16c82dd068a0d2c005810b097a14243df822501bd024e3e08065010201ca03fc065010201fc0ac406985e200b423e8183019e15642ab863512be21cc2dc810700d2268c4b780ef02ae072420980c9089612bc4bd85fc80ff001408982f1093221f406780731005019e3dd8067001f044c007406780ce0bc424c807f01261ffa03fc2f1005a126443e886d12c620942e385cd0b8a1f9c40281cb0392055c2e1887308d611b44c58939089603bc2ff85fb0b4618cc03f4067817e0bc424c806710da024e084881c80cf0bc43ff880510fa019c4b285c5012605940834067805a0cbc2e2887300ce16e44ba809d078e172445f85c712c607240e5886d000701744928003015610542bf4109819e2562083c8730b72030a078c0030286051424f40eb81b60cba074c04704561e5206ac86d01a903760c180f081ab00a4045805f10fa171c2e285c9104a000c2dc88bf12de00fc04d841502d6017c09c857b0bae17fc2258469140a27cc1ca8354819321cc2dc8879078e0724209844b0bf211ca03fc2af0a4a01fa061c93910f20f1c4ba828f02da027407b89550ae102f6016810e80ff0ffc03f40b58226018a027c8251372060c0274035810e20e4415882101ca1f8a010c22b008e1c7200ac3250029003e00287f7001e204c0c78021034e10f417c80c9006a020c01880a3034e007c2008281014a23bc4df81210b9e038c2ce40b185da2042042c06b1021003e00287f7001e02c440984010662171c2f08059004610f417c82df067a24aa03fc5010a95003e00280b3102e001400787f70872021405e807f034e206406181bb0169030e463880c80ff00b40a0807f0186231c46982110f7a023c40d40c3805a20b43e482ed07be023a05ec97d0fb9021641987df104e039440e81bb0346021405ac9c7008a2752042c1a302b6232c0dd807f129608341498374801f00143fb800f1026100405a808502c20cc42e385e1102a10f43dd82f9032902d6002802101671fe440b404b9072012c3e440b1902625f44084087811a20aa027c2f1137205a4058400f8fee204c200804f000a021440c89fd06621734309820f0fee233421e8023064a003c17c88dd0062069c4da8057060a0d7c3f481090ade0fbc0e388d4801f0c94043800e810b11fc0468810809f00144098021009e008c3fb8401010a1f1c0ed82f90062069c4108057066202942e7857908050216200832502c618442f482eb067a076c4a080870b8e) (ReplayFast.packedGroup 6 0x9621880230ff210f417a815305ba20c419e860f060a002c0b288348033009c3eb400d836201d2005c40b0a4e23ca004c38f0269000640c80090fee00140058001001a006417582f10b36016c0f4401980320cbc2e488bf0b8a171c2d981ed000a0ccc02d87bb004a010c40840258b7225bc4128449088e00140a087dd135226244f189b909920cd411d809b0312160c28e85550b3221bc272852305160e4429786e680330014199882b03da050402d80c70f8d00363fb80090016000440b87f700b6006401e800d004a1f7c0218826804b0cbc2e385b300c6240c3ee40198fee016c00281a3004a001421e802305ea0b74180815308d21fdc19785c70b8a15b42dc800d005220944b78445069e11841b78019007e0104259897301c61f7c31787d2807f1f84031882e803300643eb400d8f86018c3da4001801a01240268469000200f419785c9117e17142dc85c70b66003420682a3007e20944b7844700a2017c4f9855110520cdc1cb89a91312278c264834880a3000401e832f081a171c2d9806f00a226a419e81010fd1014609987ec807f00043e28133007d01260068005000207b40a087c7009a031c415400d902e01bc1518815102611a4322800c804b0bc43dd400b80121fdc024800b00aa0134028880d009a02c419785c510e616e42f687dd000a02dc2f9802505ce0d3c01cc96d067a00e2028c03d00a201a43ec8043103501a604087f700a200a407f806181aa1f4c06986fe80ab001441087e301ca014e199882a80170124002805305d60bc4176805508d201840f487dd104e206c0d3805d0bda02dc005800d0ac203840db882902ae03ec3f640618092014c1788055000a10f43dd81a700d2018440e4069800a012402982f105d601543dd81a7087a01a403687de80d3012402982f100aa01a43dd406d8bda073c2b3861311e21282034c005087a069c030c0b70be623840d8812e80ab20c441080690fc5014e024805300aa207405a87d880ab0cbc2e288730bda1f5a029c7e3005a208407f87e280a31ed414d87bc809301ac4088049009b0ccc0024049800a012417582f100a61eea024c06b102200140248005087a008c40b832f0b8a16e423487bb12de0d3c028881d020a1fac07c82f505ba01341808041103d014619785c50b7200143dd896f069e10f40118051064a040c0204051902e00143dd8825088a204c21e802305ea054c16e8305060e04f419785c7117a11a40828a01009a1fc4429860f01f2034412880ca809b1afc006404985f2014a020c2f50816225c16e4009903201240208009000a01344c287ba809b0014199805480830014024847f0fee05040208061009a07b40638810809b1fdc024806100520bc40208051009a1f72030c041000a01543dd807d0249015605887d7005a014607f880c80831fe4002400985e20cbc002843906660bc42e385c50b9216cc2dc88bf134625bc222834f00aa20443fb840d000a10e401482f113522624020833d014a05ec1ed8383062a138c270850711d612f419d88af00122632024c819004e0144024405588ee04f2024c00508fe0504047804880a3009c23f804905e200140a0887d104a031c4dc896d13c617342e284470892061c26486130b7210ac4b785ef06a60d442aa85990262148c0e684a2809300143fc8810804f009c3fb403f93e61eda013c7bb00a2001200ac58d1271001e2b085bb0b8e05ba002c7fd002a001c0028049007e009a026c0950fbd00fe01482f1007e0174075403f85461f5a013c03f00da009a01fc027002a012402e83c900520bc41ab803f008206140be887d104a171c2e288730b7221e449c896f03a6126c04c859f066e15da013c01500920bc40038005004e013402a82a308160bd40e287de80ab01843ee404d85461f7405387e4804f005402482f1000e0014013804d0546102c3ee87df05ea067c0d4834b0fb6089410b83ff0f41013617882a30fc60cbc4dc85c7117a0132013c01500920bc400280070546039c3ee8469065e0bd42e388bd05c9005600a804905e200140898055004e20bc08480cd13b5009e02480070032009a02ac055002a01b60248007004f07b4178802680ab0054002806d102a019424c83290642126420683f90a421b4c3d9852d09ea0e7c02a406d802a0174024802905e20014089806d106a154419789631376171c2e281d303a2061443985b9127225bc04e82290ae603dc06080f080db0054024801980ba0bc4412887d0b8a21cc2dc8879127225bc24d83d307b2251200ac049000a001c036801500e6205403d82f107f20cbc00c815f06f21cb2039c2f10fc208743ef401580da01cc024802905e2001c0028015081a04cc03b87f0802b001c002807b081a005203bc05f01d501ce036804900520bc400287e1081a03b43f1832107f225a400c815f06e617743e9805f01b501b602482f1000a001c3eb806d00e620a2036c2f100da0184039c07b00e501b603d84990a421ccc4dc82a1112a18aa030c0fd105901363ef804d025d012e191811e8093001c002803780b61eea00ac3f90e59001e0038049000a005401b87d90ffe00b402e82ed13e225b42e2833d0b7225d41a7803901b61ef201cc40d070100560038049000a005401bc81d05da26ca00ac7ff009600dc03082ed13e227844b685c50b920cf42dc88bf0072))) (q (q (ReplayFast.packedGroup 5 0x4c17785c7060a0e241d283a3102217841d782e080070024008802905e200143fb81410016001c00a85c50b9221cc2dc88bf10f224e448383c702da038c07980f50fd2000c4bb401590fa0042005c7d700021fdc07e800a8013005400487d6802b004401482f1001a000400581ed0932017400385e1002a167c409846b08da0fcc4af85cd0b8a064c28085c310e616e44b18825127225d40b680f507ba07542a381110b11000e044800280130044178800d0016001400087f700f6180403880f907f216fc2e385e1001206e4105400990261fa4004880e802b005419685c510e616e449c83d912e900561e783cb0029004600580370fed0036008800d000a050400581ed018d003600587f7001a016c3e3400d80020014005801d00220bb400689b31061003600882ed001a002c00087f7000a11d405787c30032012c3e24019801a004417685b112061f0a008c0050fee000400580110032014c0058001000a007623a812680230bc40084019801a205c0058001000a10fc23a81bb104e0064414832307fe245c49f401988ea017400383f30716257c2e28917060205da008c011105602443e34011887e02bc3e0400d800a1fdc000800b001a06ec05087d6801b002c00087f701fa1f8a005c80d00021264006801d00160bb409b400b8fee002c006801d13e2171417685b912ea0d3c01c87ba801b0034008847f0032008e09187d88033006417880110076002c3fb802301020182011c01108fe01ac00ec00d10210046006800b0002004400e8005121a1f62008c011001a00740058001064211d424c8005086210e424685070a1a084c01f4011800a1fdc000800d003a002c01180b7064210e40d388ff05f61ca40df80d90021008e00580050002003400e890d0f690036026800b9026002c013800c8017002c006800500461fe421e82f502a60b7419e880d10260c14180800105e21264012887d0b8e17142f080d50326041a012c00109321fdc03388350816004a006c813001a02c4012400d9026010417a8005087a008c3fb87bb034e02dc02b800d11c101060598004804b0cbc2e385b312062042005c7d7004a11fc0358811004a00641788001000a10c424c87f7004610f417a815305ba0c14020881d0c1e21f406a84e5001617342e2882513721fbc41785c30b7211140bd80f912de11841a884dd06de0fe43d5878d0c3e0f7427f854680832034412844510fa17342e185c7000a054c19e82f5087a26e40bd846109ba0ffc280828903ea153a012c0190002001424c80250fb21f8c3fc803f809e1f72012c01905e200043fb8005004a009c409401d803a20aa013c0951021) (ReplayFast.packedGroup 4 0x24e41848974800f00140018007130a205a003c00d00ca00240018001022600140418035000e0bec0f3822b008e008438b82ed04a50036006804d000500363eb800d1022000408981db0002044c043840501521eec00081130006001421c82ed0012050400f81a705f600c402b8007008e08ac07487a706fa0dc423087a90f4a111411e84c309be006c313802f0319001e17d8439034e0c8428981bf0b96001c02289eb1166086c23c8477013e1534228833b077a0d8c230400d902211fc00081130119002e40c800980060134058800b0012000401683df102900264088001080a00340f6832f0b8a16e42e488bf0b8e16cc0048499000200140a080ad0f7620043eb400d80160024011881100120004089806b027e00043f082b10002001410789f50f6a0bec252888f083a069c38e8033002e2642005c0b10646002c002800d05da00f43ee80a3003e069c018810d11dd0036001800d080e003a006c00d119a0002007c001041e02ec3da400d801202143eb400b80060e6c203801280130014001832108722424000811308ea001c11580470012020c38f4009800a24340014007837e1252001c00f0003002c3fb8007081a000c00882f100022054191839b0025001e005800300220bc4006800500021fdc40988150646102c1ff89590a02)) (q (ReplayFast.packedGroup 2 0x3c00281a105f602c40f68001001a00b4469805d0012000c1d4800502820cbc2a889630b8a21cc2dc8877005625d41e38337093a0d542eb85d30b0e16840c584ed0f2e13dc3c9400f800a00ec0d382fb01620004089800d00ca020c016800b11a600140a0832f01fe1c342e2881b031621cc2dc896d0b06) (ReplayFast.packedGroup 0 0x14001833300020164003800b0076)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14710 : (runProg 6 (evenMask 217) (s14710,get4 s14710 0) p14710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  intro h2 h6 h8 h10 h14 h21 h38 h52 h56 h70 h74 h85 h99 h104 h108 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R (R (R (R Z6049 u6 6) u21 21) u70 70) u85 85)
  have u89 := (R (R (R (R Z6050 u6 6) u21 21) u70 70) u85 85)
  have u59 := (R (R (R (R Z6051 u6 6) u21 21) u70 70) u85 85)
  have u123 := (R (R (R (R Z6052 u6 6) u21 21) u70 70) u85 85)
  have u35 := (R (R (R (R (R Z6962 u6 6) u21 21) u70 70) u85 85) u99 99)
  have u40 := (R (R (R (R (R Z6963 u6 6) u21 21) u70 70) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z6970 u6 6) u21 21) u70 70) u85 85) u128 128)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have good : Claims4 f s14710 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6948 u6 6) u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1232,(R u40 Z2450 40),Z3805⟩,⟨(R (R Z402 u70 70) u104 104),Z1543,Z2771,Z4324⟩,⟨Z758,(R u101 Z1889 101),(R u64 Z3172 64),(R (R Z4765 u8 8) u14 14)⟩,⟨Z1000,(R u108 Z2271 108),Z3489,(R Z5180 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6979 u6 6) u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1356 u74 74) u89 89),Z2548,Z3858⟩,⟨(R u91 Z555 91),(R u91 Z1597 91),(R (R Z2829 u39 39) u56 56),Z4428⟩,⟨Z813,(R u101 Z1939 101),(R u64 Z3219 64),(R Z4861 u8 8)⟩,⟨Z1027,(R u101 Z2311 101),Z3578,Z5610⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z7158,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u91 Z1422 91),Z2587,(R Z4024 u8 8)⟩,⟨Z631,(R Z1655 u128 128),(R u57 Z2947 57),(R (R Z4576 u56 56) u120 120)⟩,⟨Z883,(R u10 Z2135 10),(R u64 Z3277 64),(R Z5074 u14 14)⟩,⟨(R (R Z1142 u70 70) u85 85),Z2378,Z3663,(R (R Z6721 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z7679,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1507,(R u116 Z2697 116),(R Z4180 u14 14)⟩,⟨(R (R Z723 u70 70) u74 74),Z1763,(R u116 (R u108 Z3092 108) 116),(R (R Z4696 u56 56) u120 120)⟩,⟨Z934,(R u108 Z2254 108),Z3384,(R Z5114 u14 14)⟩,⟨Z1193,Z2414,Z3743,(R (R Z6896 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6956 u6 6) u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1244,Z2465,Z3814⟩,⟨Z406,Z1550,(R (R Z2779 u38 38) u56 56),Z4344⟩,⟨Z765,(R u101 Z1893 101),Z3193,(R (R (R Z4780 u8 8) u56 56) u120 120)⟩,⟨(R Z1011 u52 52),Z2276,Z3538,(R (R (R Z5189 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z6996 u6 6) u70 70),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2561,Z3866⟩,⟨(R u10 Z576 10),Z1620,(R Z2855 u120 120),Z4448⟩,⟨Z819,(R (R Z2009 u99 99) u104 104),Z3252,(R (R (R Z4879 u8 8) u56 56) u120 120)⟩,⟨Z1032,Z2329,Z3599,Z5714⟩⟩,⟨⟨⟨Z181,Z7506,Z181,Z181⟩,(R u91 Z1426 91),(R u35 Z2613 35),(R Z4040 u8 8)⟩,⟨Z666,(R u101 (R u65 Z1692 65) 101),(R u57 Z2954 57),Z4620⟩,⟨Z896,(R u108 Z2155 108),(R u64 (R Z3286 u56 56) 64),(R (R (R Z5084 u14 14) u56 56) u120 120)⟩,⟨Z1154,Z2382,Z3691,(R (R Z6729 u6 6) u70 70)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z1521 u14 14),(R u37 Z2703 37),Z4228⟩,⟨Z729,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R u57 Z3110 57),(R (R Z4720 u56 56) u120 120)⟩,⟨(R u27 Z945 27),(R u108 Z2258 108),Z3390,(R Z5159 u14 14)⟩,⟨(R Z1198 u85 85),Z2431,Z3756,(R (R (R (R Z6919 u6 6) u21 21) u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z6961 u6 6) u21 21) u70 70) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1253 u120 120),(R u57 Z2490 57),Z3823⟩,⟨(R (R Z455 u74 74) u89 89),(R u91 Z1580 91),(R Z2802 u120 120),Z4368⟩,⟨Z775,(R u101 Z1898 101),Z3203,(R Z4806 u8 8)⟩,⟨(R Z1015 u52 52),(R u37 Z2290 37),Z3550,Z5342⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7024 u6 6) u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1388 91),(R u116 Z2571 116),Z3881⟩,⟨(R u108 Z598 108),(R u64 Z1626 64),(R u57 Z2926 57),Z4472⟩,⟨Z825,(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),(R (R Z3260 u123 123) u128 128),(R (R (R Z4898 u8 8) u56 56) u120 120)⟩,⟨Z1095,(R (R Z2351 u14 14) u38 38),Z3632,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨Z188,(R (R Z7572 u21 21) u85 85),Z188,Z188⟩,Z1483,(R (R Z2646 u99 99) u123 123),Z4120⟩,⟨Z700,Z1726,(R u121 Z2976 121),(R (R Z4657 u56 56) u120 120)⟩,⟨Z911,(R u35 Z2181 35),Z3317,(R Z5095 u14 14)⟩,⟨Z1167,Z2388,Z3716,Z6869⟩⟩,⟨⟨Z349,Z1531,(R u37 Z2714 37),Z4268⟩,⟨Z739,(R u40 (R u35 Z1825 35) 40),(R u121 Z3136 121),(R (R Z4752 u8 8) u14 14)⟩,⟨(R u91 Z970 91),(R u108 Z2262 108),Z3463,(R Z5165 u14 14)⟩,⟨Z1203,Z2435,Z3776,(R (R Z6927 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z6969 u6 6) u21 21) u70 70) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1329 u25 25),(R u121 Z2529 121),Z3835⟩,⟨(R u27 Z518 27),(R u91 Z1590 91),Z2806,Z4400⟩,⟨(R (R Z801 u8 8) u14 14),(R u101 Z1903 101),(R Z3207 u128 128),(R Z4828 u8 8)⟩,⟨Z1021,Z2299,Z3572,Z5397⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7034 u6 6) u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1398 27),(R u116 Z2580 116),(R Z4008 u8 8)⟩,⟨(R u108 Z610 108),Z1644,(R u121 Z2933 121),(R (R Z4540 u56 56) u120 120)⟩,⟨(R (R Z852 u21 21) u25 25),(R u57 Z2080 57),(R u64 Z3270 64),(R Z5066 u14 14)⟩,⟨Z1132,Z2371,Z3642,(R (R Z6717 u6 6) u70 70)⟩⟩,⟨⟨⟨Z192,(R (R Z7618 u21 21) u85 85),Z192,Z192⟩,Z1500,(R u116 Z2693 116),(R Z4148 u14 14)⟩,⟨(R (R Z718 u70 70) u74 74),Z1759,(R u121 Z2981 121),Z4672⟩,⟨Z930,(R u108 Z2203 108),Z3352,(R Z5103 u14 14)⟩,⟨Z1181,Z2395,Z3722,(R (R Z6889 u6 6) u70 70)⟩⟩,⟨⟨Z385,Z1539,(R u101 Z2734 101),Z4292⟩,⟨Z752,(R u116 Z1860 116),Z3155,(R (R Z4759 u8 8) u14 14)⟩,⟨Z985,(R u108 Z2266 108),Z3475,(R Z5172 u14 14)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u64 (R u40 Z2443 40) 64),Z3787,(R (R Z6941 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R (R Z6949 u6 6) u70 70),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,Z1235,(R u64 Z2451 64),Z3810⟩,⟨(R (R Z403 u70 70) u104 104),Z1544,(R (R Z2774 u38 38) u56 56),Z4328⟩,⟨Z759,(R u101 Z1890 101),Z3178,(R (R Z4766 u8 8) u14 14)⟩,⟨Z1001,(R u108 Z2272 108),Z3508,(R Z5181 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6982 u6 6) u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1357 u74 74) u89 89),Z2551,Z3859⟩,⟨Z560,(R u91 Z1598 91),(R (R Z2830 u39 39) u56 56),Z4432⟩,⟨Z815,(R u101 Z1998 101),Z3225,(R (R (R Z4864 u8 8) u56 56) u120 120)⟩,⟨(R u116 Z1028 116),(R u101 Z2313 101),Z3579,(R (R Z5634 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z7315,Z172,Z172⟩,(R u91 Z1423 91),Z2592,(R Z4028 u8 8)⟩,⟨(R Z640 u14 14),(R Z1656 u128 128),(R u57 Z2949 57),Z4588⟩,⟨Z884,(R u108 Z2144 108),(R u64 Z3280 64),(R Z5080 u14 14)⟩,⟨(R (R Z1146 u70 70) u85 85),Z2379,Z3666,(R (R Z6725 u6 6) u70 70)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z1509,(R (R u116 Z2698 116) u120 120),(R Z4184 u14 14)⟩,⟨Z724,(R u35 Z1773 35),(R u116 (R u108 Z3098 108) 116),(R (R Z4712 u56 56) u120 120)⟩,⟨Z935,(R u108 Z2255 108),Z3385,(R (R (R Z5134 u14 14) u56 56) u120 120)⟩,⟨Z1194,Z2418,Z3745,(R (R Z6898 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6957 u6 6) u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1248,(R u108 Z2468 108),Z3816⟩,⟨(R u10 (R u1 Z411 1) 10),Z1553,Z2797,Z4348⟩,⟨Z768,(R u101 Z1894 101),Z3194,(R Z4783 u8 8)⟩,⟨(R Z1012 u52 52),(R u37 Z2278 37),Z3539,(R Z5190 u14 14)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6998 u6 6) u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1379 91),(R Z2563 u52 52),Z3868⟩,⟨(R u10 Z579 10),(R u64 Z1621 64),(R Z2856 u120 120),(R (R Z4456 u56 56) u120 120)⟩,⟨Z820,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3257,(R Z4882 u8 8)⟩,⟨(R u116 Z1033 116),Z2332,Z3602,Z5768⟩⟩,⟨⟨⟨Z184,Z7516,Z184,Z184⟩,(R u91 Z1427 91),(R (R Z2616 u52 52) u59 59),(R Z4052 u14 14)⟩,⟨Z668,(R u101 (R u65 Z1703 65) 101),(R u121 Z2973 121),Z4624⟩,⟨Z898,(R u108 Z2157 108),(R u64 (R Z3288 u56 56) 64),(R Z5086 u14 14)⟩,⟨Z1156,Z2383,Z3692,Z6800⟩⟩,⟨⟨Z334,(R Z1526 u14 14),(R u37 Z2706 37),Z4252⟩,⟨Z732,Z1818,(R u57 Z3112 57),Z4724⟩,⟨(R u27 Z951 27),(R u108 Z2259 108),Z3415,(R (R (R Z5161 u14 14) u56 56) u120 120)⟩,⟨(R Z1200 u85 85),Z2432,Z3757,(R (R Z6920 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z6965 u6 6) u21 21) u70 70) u85 85),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1307,(R u57 Z2499 57),Z3824⟩,⟨(R u10 Z463 10),(R u91 Z1584 91),(R Z2803 u120 120),Z4376⟩,⟨Z777,(R u101 Z1899 101),Z3204,(R Z4810 u8 8)⟩,⟨Z1016,(R u37 Z2291 37),Z3551,Z5353⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7025 u6 6) u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2577,Z3884⟩,⟨(R u108 Z600 108),Z1634,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4500 u56 56) u120 120)⟩,⟨Z827,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R Z3262 u123 123) u128 128),(R (R (R Z4900 u8 8) u56 56) u120 120)⟩,⟨Z1106,(R (R Z2353 u14 14) u38 38),Z3633,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z7583 u21 21) u85 85),Z189,Z189⟩,(R (R Z1495 u85 85) u89 89),(R u116 Z2675 116),(R Z4132 u14 14)⟩,⟨Z701,(R (R (R Z1734 u2 2) u33 33) u38 38),(R u121 Z2977 121),(R (R Z4658 u56 56) u120 120)⟩,⟨Z923,(R u35 Z2188 35),Z3319,(R Z5099 u14 14)⟩,⟨Z1168,Z2389,Z3718,(R (R Z6885 u6 6) u70 70)⟩⟩,⟨⟨Z350,Z1536,(R Z2722 u21 21),Z4276⟩,⟨Z742,(R u40 Z1831 40),(R u121 Z3138 121),(R (R Z4753 u8 8) u14 14)⟩,⟨(R u91 Z971 91),(R u108 Z2263 108),Z3465,(R (R (R Z5168 u14 14) u56 56) u120 120)⟩,⟨Z1206,(R u40 Z2437 40),Z3780,(R (R Z6929 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6972 u6 6) u70 70),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1351,Z2537,Z3839⟩,⟨(R u27 Z522 27),(R u91 Z1591 91),Z2819,(R (R Z4408 u56 56) u120 120)⟩,⟨(R (R Z803 u8 8) u14 14),(R u101 Z1904 101),(R Z3208 u128 128),(R (R (R Z4834 u8 8) u56 56) u120 120)⟩,⟨(R u116 Z1022 116),(R u101 Z2304 101),Z3574,Z5433⟩⟩,⟨⟨⟨Z141,Z7090,Z141,Z141⟩,(R u27 Z1402 27),(R u116 Z2581 116),(R Z4012 u8 8)⟩,⟨(R u108 Z611 108),Z1646,(R u121 Z2940 121),Z4544⟩,⟨(R u65 Z859 65),Z2112,(R u64 Z3271 64),(R (R (R Z5069 u14 14) u56 56) u120 120)⟩,⟨Z1134,Z2374,Z3644,(R (R (R (R Z6718 u6 6) u21 21) u70 70) u85 85)⟩⟩,⟨⟨⟨Z193,(R (R Z7620 u21 21) u85 85),Z193,Z193⟩,Z1501,(R (R u116 Z2694 116) u120 120),(R Z4156 u14 14)⟩,⟨(R (R Z719 u70 70) u74 74),Z1760,(R u121 Z2982 121),(R (R Z4680 u56 56) u120 120)⟩,⟨Z931,(R (R Z2222 u99 99) u123 123),Z3353,(R Z5108 u14 14)⟩,⟨Z1182,Z2398,Z3724,(R (R Z6890 u6 6) u70 70)⟩⟩,⟨⟨Z387,Z1540,(R u101 Z2738 101),(R (R Z4300 u56 56) u120 120)⟩,⟨Z754,(R u116 (R u108 Z1864 108) 116),Z3158,(R (R Z4761 u8 8) u14 14)⟩,⟨Z989,(R u108 Z2267 108),Z3479,(R (R (R Z5174 u14 14) u56 56) u120 120)⟩,⟨(R (R Z1227 u8 8) u56 56),(R u40 Z2444 40),Z3789,(R (R Z6943 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6953 u6 6) u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1238,(R u64 (R u40 Z2455 40) 64),Z3811⟩,⟨(R Z404 u104 104),Z1546,(R (R Z2776 u38 38) u56 56),Z4332⟩,⟨Z761,(R u101 Z1891 101),Z3183,(R Z4776 u8 8)⟩,⟨Z1003,(R u108 Z2273 108),Z3509,(R (R (R Z5187 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z6989 u6 6) u70 70),Z88,Z88⟩,(R (R Z1358 u74 74) u89 89),Z2559,Z3861⟩,⟨Z565,Z1606,Z2850,Z4436⟩,⟨Z817,(R u101 Z1999 101),(R Z3237 u59 59),(R (R (R Z4872 u8 8) u56 56) u120 120)⟩,⟨Z1029,(R u101 Z2316 101),Z3589,Z5708⟩⟩,⟨⟨⟨Z175,Z7406,Z175,Z175⟩,(R u91 Z1424 91),Z2594,(R (R (R Z4033 u8 8) u56 56) u120 120)⟩,⟨(R Z643 u14 14),(R Z1657 u128 128),(R u57 Z2950 57),(R (R Z4608 u56 56) u120 120)⟩,⟨Z887,(R u108 Z2145 108),(R u64 Z3283 64),(R Z5081 u14 14)⟩,⟨(R Z1147 u70 70),Z2380,Z3689,(R (R Z6726 u6 6) u70 70)⟩⟩,⟨⟨Z300,Z1511,(R (R u116 Z2699 116) u120 120),(R Z4188 u14 14)⟩,⟨Z726,(R (R u35 (R Z1786 u33 33) 35) u39 39),Z3105,(R (R Z4716 u56 56) u120 120)⟩,⟨Z936,(R u108 Z2256 108),Z3386,(R Z5135 u14 14)⟩,⟨(R Z1196 u85 85),Z2429,Z3746,(R (R Z6899 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z6959 u6 6) u21 21) u70 70) u85 85),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1250 u120 120),(R u108 Z2474 108),Z3817⟩,⟨(R u10 (R u1 Z415 1) 10),(R u27 Z1564 27),(R Z2800 u120 120),(R (R Z4356 u56 56) u120 120)⟩,⟨Z770,(R u101 Z1895 101),Z3201,(R Z4789 u8 8)⟩,⟨(R Z1013 u52 52),(R u37 Z2281 37),Z3545,Z5270⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z6999 u6 6) u70 70),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,(R u91 Z1380 91),(R u116 Z2568 116),Z3873⟩,⟨Z582,(R u64 Z1622 64),(R Z2857 u120 120),Z4464⟩,⟨Z822,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),(R (R Z3258 u123 123) u128 128),(R (R (R Z4885 u8 8) u56 56) u120 120)⟩,⟨(R u116 Z1034 116),Z2341,Z3613,(R (R Z5770 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z7567 u21 21) u85 85),Z185,Z185⟩,(R u91 Z1428 91),(R u116 Z2621 116),(R (R Z4108 u56 56) u120 120)⟩,⟨Z669,(R u101 (R u65 Z1704 65) 101),(R u121 Z2974 121),(R (R Z4636 u56 56) u120 120)⟩,⟨Z901,(R Z2168 u74 74),(R u64 (R Z3289 u56 56) 64),(R Z5087 u14 14)⟩,⟨Z1157,Z2385,Z3694,Z6801⟩⟩,⟨⟨Z347,Z1527,(R u37 Z2708 37),Z4256⟩,⟨Z733,(R u40 (R u35 Z1819 35) 40),(R u57 Z3124 57),Z4728⟩,⟨(R u27 Z954 27),(R u108 Z2260 108),Z3443,(R Z5162 u14 14)⟩,⟨Z1201,Z2433,Z3763,(R (R Z6922 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z6966 u6 6) u21 21) u70 70) u85 85),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1322,(R u57 Z2503 57),Z3830⟩,⟨(R u10 Z475 10),(R u91 Z1585 91),Z2804,Z4384⟩,⟨(R (R Z799 u8 8) u14 14),(R u101 Z1901 101),(R Z3205 u128 128),(R Z4811 u8 8)⟩,⟨Z1018,(R u37 Z2294 37),Z3564,Z5363⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7028 u6 6) u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1396 27),(R u116 Z2578 116),Z3891⟩,⟨Z608,Z1635,(R u121 Z2931 121),Z4512⟩,⟨Z828,(R u57 Z2067 57),(R u64 Z3265 64),(R Z5057 u14 14)⟩,⟨Z1108,(R (R Z2355 u14 14) u38 38),Z3635,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨Z190,(R (R Z7585 u21 21) u85 85),Z190,Z190⟩,(R Z1496 u89 89),(R u116 Z2687 116),(R Z4140 u14 14)⟩,⟨Z707,(R (R (R Z1735 u2 2) u33 33) u38 38),(R u121 Z2978 121),(R (R Z4660 u56 56) u120 120)⟩,⟨Z924,(R (R Z2193 u44 44) u59 59),Z3341,(R Z5100 u14 14)⟩,⟨(R Z1170 u21 21),Z2392,Z3719,(R (R Z6887 u6 6) u70 70)⟩⟩,⟨⟨Z352,Z1537,(R u101 Z2729 101),Z4280⟩,⟨Z744,(R u116 (R u108 Z1858 108) 116),(R u121 Z3142 121),(R (R Z4754 u8 8) u14 14)⟩,⟨(R u91 Z977 91),(R u108 Z2264 108),Z3471,(R Z5169 u14 14)⟩,⟨Z1212,(R u64 Z2438 64),Z3784,(R (R Z6932 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6976 u6 6) u70 70),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1354 u74 74) u89 89),Z2541,Z3840⟩,⟨(R u27 Z531 27),(R u91 Z1592 91),Z2824,Z4416⟩,⟨Z806,(R u101 Z1936 101),(R Z3210 u128 128),(R Z4849 u8 8)⟩,⟨(R u116 Z1025 116),(R u101 Z2307 101),Z3575,(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R Z7097 u21 21) u85 85),Z161,Z161⟩,(R u27 Z1403 27),(R u116 Z2583 116),(R Z4016 u8 8)⟩,⟨(R Z612 u74 74),Z1649,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4552⟩,⟨(R u65 Z866 65),Z2117,(R u64 Z3274 64),(R Z5070 u14 14)⟩,⟨Z1136,Z2376,Z3645,(R (R Z6719 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7624 u21 21) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1502,(R (R u116 Z2695 116) u120 120),(R Z4164 u14 14)⟩,⟨(R Z720 u74 74),Z1761,Z3052,Z4688⟩,⟨Z932,(R u108 Z2252 108),Z3359,(R Z5112 u14 14)⟩,⟨Z1183,Z2401,Z3735,(R (R Z6891 u6 6) u70 70)⟩⟩,⟨⟨Z396,Z1541,(R u101 Z2740 101),Z4308⟩,⟨Z755,(R u37 Z1885 37),(R u64 Z3161 64),(R (R Z4762 u8 8) u14 14)⟩,⟨Z992,(R u108 Z2268 108),Z3483,(R Z5175 u14 14)⟩,⟨Z1229,(R u64 Z2445 64),Z3791,(R (R (R (R Z6946 u6 6) u21 21) u70 70) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6954 u6 6) u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1241,(R u108 Z2462 108),Z3813⟩,⟨(R (R Z405 u70 70) u104 104),Z1547,(R (R Z2777 u38 38) u56 56),Z4336⟩,⟨Z764,(R u101 Z1892 101),Z3192,(R Z4777 u8 8)⟩,⟨Z1006,(R u108 Z2275 108),Z3512,(R (R (R Z5188 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6995 u6 6) u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u27 Z1364 27),Z2560,Z3862⟩,⟨(R u10 Z566 10),Z1617,(R Z2854 u120 120),Z4444⟩,⟨Z818,(R u101 Z2000 101),Z3251,(R Z4876 u8 8)⟩,⟨(R u116 Z1031 116),(R u101 Z2317 101),Z3591,Z5710⟩⟩,⟨⟨⟨Z178,(R (R Z7417 u21 21) u85 85),Z178,Z178⟩,(R u91 Z1425 91),(R u35 Z2606 35),(R (R (R Z4036 u8 8) u56 56) u120 120)⟩,⟨Z647,(R Z1658 u128 128),(R u57 Z2953 57),Z4616⟩,⟨Z894,(R u108 Z2154 108),(R u64 (R Z3285 u56 56) 64),(R Z5082 u14 14)⟩,⟨Z1148,Z2381,Z3690,(R (R Z6728 u6 6) u70 70)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z1518,Z2700,Z4224⟩,⟨Z728,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R u57 Z3106 57),(R (R Z4717 u56 56) u120 120)⟩,⟨(R u27 Z941 27),(R u108 Z2257 108),Z3388,(R Z5158 u14 14)⟩,⟨(R Z1197 u85 85),Z2430,Z3749,(R (R Z6918 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z6960 u6 6) u21 21) u70 70) u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1252 u120 120),(R (R Z2485 u104 104) u128 128),Z3818⟩,⟨(R u65 Z443 65),(R u27 Z1570 27),(R Z2801 u120 120),Z4364⟩,⟨Z773,(R u101 Z1896 101),Z3202,(R (R (R Z4795 u8 8) u56 56) u120 120)⟩,⟨(R Z1014 u52 52),(R u37 Z2285 37),Z3547,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R Z7022 u6 6) u70 70),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R u91 Z1387 91),(R u116 Z2570 116),Z3875⟩,⟨Z596,(R u64 Z1624 64),(R u57 Z2924 57),Z4468⟩,⟨Z823,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),(R (R Z3259 u123 123) u128 128),(R Z4888 u8 8)⟩,⟨(R u116 Z1035 116),(R Z2350 u38 38),Z3620,(R (R Z5785 u56 56) u120 120)⟩⟩,⟨⟨⟨Z186,(R (R Z7568 u21 21) u85 85),Z186,Z186⟩,(R (R Z1469 u21 21) u25 25),(R u116 Z2627 116),Z4116⟩,⟨Z670,Z1712,(R u121 Z2975 121),Z4648⟩,⟨(R Z909 u2 2),Z2170,(R u64 (R Z3290 u56 56) 64),(R Z5093 u14 14)⟩,⟨Z1158,Z2386,Z3696,Z6823⟩⟩,⟨⟨Z348,Z1530,(R u37 Z2712 37),Z4264⟩,⟨Z735,(R u35 Z1822 35),(R u121 Z3132 121),Z4732⟩,⟨(R u91 Z964 91),(R u108 Z2261 108),Z3446,(R Z5163 u14 14)⟩,⟨Z1202,Z2434,Z3775,(R (R Z6926 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z6968 u6 6) u21 21) u70 70) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u10 Z1324 10),(R u121 Z2516 121),Z3833⟩,⟨(R (R u10 (R Z485 u2 2) 10) u14 14),(R u91 Z1586 91),(R Z2805 u120 120),Z4388⟩,⟨(R Z800 u14 14),(R u101 Z1902 101),(R Z3206 u128 128),(R Z4815 u8 8)⟩,⟨(R u116 Z1019 116),(R u37 Z2296 37),Z3568,Z5381⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7029 u6 6) u70 70),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1397 27),(R u116 Z2579 116),(R (R Z3980 u8 8) u14 14)⟩,⟨(R u108 Z609 108),Z1640,(R u121 Z2932 121),Z4528⟩,⟨Z829,(R u57 Z2076 57),(R u64 Z3267 64),(R Z5065 u14 14)⟩,⟨Z1110,Z2367,Z3637,(R (R Z6715 u6 6) u70 70)⟩⟩,⟨⟨⟨Z191,(R (R Z7595 u21 21) u85 85),Z191,Z191⟩,(R (R Z1499 u85 85) u89 89),(R u116 Z2688 116),(R Z4144 u14 14)⟩,⟨Z713,Z1755,(R u121 Z2979 121),Z4664⟩,⟨Z927,(R u108 Z2197 108),Z3351,(R Z5101 u14 14)⟩,⟨Z1180,Z2394,Z3721,(R (R (R (R Z6888 u6 6) u21 21) u70 70) u85 85)⟩⟩,⟨⟨Z384,Z1538,(R u101 Z2732 101),Z4288⟩,⟨Z747,(R u108 Z1859 108),(R u121 Z3144 121),(R (R Z4755 u8 8) u14 14)⟩,⟨(R u91 Z980 91),(R u108 Z2265 108),Z3472,(R Z5171 u14 14)⟩,⟨(R (R Z1224 u8 8) u56 56),Z2439,Z3786,(R (R (R (R Z6933 u6 6) u21 21) u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6977 u6 6) u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1355 u89 89),Z2547,Z3854⟩,⟨(R u91 Z544 91),(R u91 Z1596 91),(R (R Z2827 u39 39) u56 56),Z4424⟩,⟨Z809,(R u101 Z1937 101),Z3211,(R (R (R Z4855 u8 8) u56 56) u120 120)⟩,⟨Z1026,(R u101 Z2310 101),Z3577,Z5566⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z7112,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R u91 Z1421 91),Z2586,(R Z4022 u8 8)⟩,⟨Z618,(R Z1654 u128 128),Z2946,(R (R Z4573 u56 56) u120 120)⟩,⟨(R (R Z878 u85 85) u89 89),(R u10 Z2126 10),(R u64 Z3276 64),(R Z5072 u14 14)⟩,⟨Z1139,Z2377,Z3661,(R (R Z6720 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7646,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1505,(R (R u116 Z2696 116) u120 120),(R (R (R Z4176 u14 14) u56 56) u120 120)⟩,⟨(R (R Z722 u70 70) u74 74),Z1762,(R (R (R Z3076 u44 44) u52 52) u59 59),Z4692⟩,⟨Z933,(R u108 Z2253 108),Z3382,(R Z5113 u14 14)⟩,⟨Z1184,(R Z2404 u39 39),Z3739,(R (R Z6895 u6 6) u70 70)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z1542,Z2753,Z4320⟩,⟨Z757,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),(R u64 Z3169 64),(R (R (R (R Z4764 u8 8) u14 14) u56 56) u120 120)⟩,⟨Z995,(R u108 Z2269 108),Z3486,(R Z5177 u14 14)⟩,⟨Z1230,(R u64 (R u40 Z2449 40) 64),Z3792,(R (R Z6947 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14710 ok14710)
