import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s16256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371954901322555981888) (lf 57349) (lf 57349)) (lf 1515699) (lf 141302345490593) (lf 3277151)) (node (node (lf 1171471) (lf 693632417336082446) (lf 1171471) (lf 1171471)) (lf 12819226783) (lf 15906676941) (lf 783713205909569566)) (node (node (lf 121506840682637) (lf 1062970468674011162) (lf 121506840682637) (lf 121506840682637)) (lf 7449731143) (lf 974951) (lf 1144050657881211000)) (node (node (lf 810740302977712260) (lf 8781695135152958406748) (lf 810740302977712260) (lf 810740302977712260)) (lf 9224371956933029675162) (lf 141304359002337) (lf 126458870415456))) (node (node (node (lf 1335443) (lf 1466508) (lf 1335443) (lf 1335443)) (lf 4362543157) (lf 130307497681061) (lf 3449251)) (node (node (lf 5704687645) (lf 10738565152) (lf 5704687645) (lf 5704687645)) (lf 1153027620231119008) (lf 1144045712696983726) (lf 864786795295408174)) (node (node (lf 122606352326811) (lf 9445669802431304302624) (lf 122606352326811) (lf 122606352326811)) (lf 14698586323) (lf 16980599019) (lf 136349911810076)) (node (lf 15503515783) (lf 9298154428528259072156) (lf 3244303) (lf 9150593950447406153752))) (node (node (node (lf 4765048839) (lf 1933363) (lf 4765048839) (lf 4765048839)) (lf 1531963) (lf 9076843046387410583718) (lf 11275427880)) (node (node (lf 270361) (lf 990906276626792528) (lf 270361) (lf 270361)) (lf 114912455614601) (lf 2023669) (lf 1116998270033264704)) (node (node (lf 8191210140077751713934) (lf 13960183888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 122609976533143) (lf 141304224653533) (lf 126455112319016)) (node (lf 876603) (lf 122610245099679) (lf 3457321) (lf 9150539910550412492830))) (node (node (node (lf 110511187370117) (lf 846764700002942984) (lf 110511187370117) (lf 110511187370117)) (lf 1135012671898730676) (lf 16712016073) (lf 15436636262)) (node (node (lf 8043492070650799079562) (lf 936838891976654862) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1925315) (lf 8389566549) (lf 1026943873429831776)) (node (node (lf 123708011454621) (lf 130856648556636) (lf 123708011454621) (lf 123708011454621)) (lf 1549304248956272664) (lf 9445881521099734106302) (lf 138551351017536)) (node (lf 532521) (lf 70925010329633) (lf 3260743) (lf 8412724196293774934056)))) (node (node (node (node (lf 1106053) (lf 963886881912307796) (lf 1106053) (lf 1106053)) (lf 2023609) (lf 1153045214564942032) (lf 3391845)) (node (node (lf 1216014783430770703) (lf 999877191997833230) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 4362592289) (lf 69826438324327) (lf 878297596123529256)) (node (node (lf 990879889489084556) (lf 12617777184) (lf 990879889489084556) (lf 990879889489084556)) (lf 7449731087) (lf 2023655) (lf 116558433779736)) (node (lf 1026919682161262724) (lf 68725987057693) (lf 17249018081) (lf 136354743648356))) (node (node (node (lf 73733) (lf 12013649934) (lf 73733) (lf 73733)) (lf 8120639529) (lf 1892455) (lf 3219847)) (node (node (lf 10182981059645553180676) (lf 1540236) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 1728707) (lf 17248936169) (lf 1135014320159031342)) (node (node (lf 122606352326799) (lf 9445732852826087604256) (lf 122606352326799) (lf 122606352326799)) (lf 14698569875) (lf 17114816731) (lf 117658348077086)) (node (lf 10920940896786378440712) (lf 53332690001951) (lf 3195157) (lf 9297942725255005323292))) (node (node (node (lf 13355786375) (lf 129755661099078) (lf 13355786375) (lf 13355786375)) (lf 855787295844221082) (lf 66527500755045) (lf 12080734260)) (node (node (lf 101715631349897) (lf 1071971069919608912) (lf 101715631349897) (lf 101715631349897)) (lf 114362699792520) (lf 2023635) (lf 1144019867797536832)) (node (node (lf 10625756950164884652056) (lf 1933500) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1108007568553853078) (lf 139104127525053) (lf 13423198254)) (node (lf 7449468943) (lf 1008928926708973726) (lf 3391797) (lf 900825489865179176))) (node (node (node (lf 900812293645844612) (lf 9445453616455050592264) (lf 900812293645844612) (lf 900812293645844612)) (lf 4362592315) (lf 9150634525732254580904) (lf 16913031292)) (node (node (lf 1286173) (lf 15838855182) (lf 1286173) (lf 1286173)) (lf 14832771277) (lf 16712114405) (lf 1135030260728823904)) (node (node (lf 8265006124671624773784) (lf 130857453863016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8255152219) (lf 2105473) (lf 15436677222)) (node (lf 1482931) (lf 70925010313297) (lf 3195211) (lf 9371972902526925963304)))) (node (node (node (node (lf 1597573) (lf 8265105231896812109908) (lf 1597573) (lf 1597573)) (lf 1564839) (lf 6913040483) (lf 3285391)) (node (node (lf 95668115988618) (lf 103364428922906) (lf 95668115988618) (lf 95668115988618)) (lf 106115691421857) (lf 13503584176538181550126) (lf 109964250382376)) (node (node (lf 18144022454287) (lf 120957017227296) (lf 18144022454287) (lf 18144022454287)) (lf 22549241934) (lf 1153058410315284712) (lf 95667980976156)) (node (lf 6912598055) (lf 12839492374438441811996) (lf 3547567) (lf 139654889193596))) (node (node (node (lf 90169349832837) (lf 891811143248035872) (lf 90169349832837) (lf 90169349832837)) (lf 16711622837) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 14429659287) (lf 14765097052) (lf 14429659287) (lf 14429659287)) (lf 12027664488512300269574) (lf 17248919761) (lf 1144016569262653498)) (node (node (lf 122608365592731) (lf 13959987280) (lf 122608365592731) (lf 122608365592731)) (lf 14765695186) (lf 9372081034554964132026) (lf 139648580960286)) (node (lf 128105521160357) (lf 105784551419033653416149022) (lf 3195163) (lf 9371900838335818137628))) (node (node (node (lf 13355901063) (lf 9396355080) (lf 13355901063) (lf 13355901063)) (lf 106115557187765) (lf 15638257865) (lf 13087801408)) (node (node (lf 828750302635278472) (lf 1071977666989375580) (lf 828750302635278472) (lf 828750302635278472)) (lf 745551) (lf 1859795) (lf 126457260564582)) (node (node (lf 88521357631641) (lf 127556637229126) (lf 88521357631641) (lf 88521357631641)) (lf 8120967255) (lf 70927023726687) (lf 116560715481146)) (node (lf 104465350049934) (lf 1843297) (lf 3522871) (lf 1026930677478359080))) (node (node (node (lf 1155211) (lf 990882087102545928) (lf 1155211) (lf 1155211)) (lf 8523341883) (lf 16040960235) (lf 963877532842246168)) (node (node (lf 6241394717) (lf 87971265249306) (lf 6241394717) (lf 6241394717)) (lf 14832738445) (lf 16980549845) (lf 1035953271707844708)) (node (node (lf 11208532131) (lf 8191345269503022563398) (lf 11208532131) (lf 11208532131)) (lf 14832853203) (lf 70927023808609) (lf 123159530176596)) (node (lf 1482805) (lf 6510223393) (lf 3260753) (lf 9372080988917983051816)))) (node (node (node (node (lf 1597575) (lf 9150593984532266614870) (lf 1597575) (lf 1597575)) (lf 2023591) (lf 8634112179769926238370) (lf 3252619)) (node (node (lf 14161207443) (lf 999883789067599898) (lf 14161207443) (lf 14161207443)) (lf 141300197695649) (lf 17114718439) (lf 1035935127954047016)) (node (node (lf 52228882915343) (lf 140748226822176) (lf 52228882915343) (lf 52228882915343)) (lf 15101206729) (lf 1153058410315186360) (lf 116558702215196)) (node (lf 15503532199) (lf 139103322218709) (lf 3260681) (lf 8412670144302153367576))) (node (node (node (lf 1543626759) (lf 13289021510) (lf 1543626759) (lf 1543626759)) (lf 12416524441) (lf 131407143526599) (lf 3539327)) (node (node (lf 14429642887) (lf 15973056622) (lf 14429642887) (lf 14429642887)) (lf 1035945575462789314) (lf 140753462165712) (lf 1008911878976176192)) (node (node (lf 8191075032088930599054) (lf 1933476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 6376054855) (lf 1711438235534573660) (lf 116559507521576)) (node (lf 1044928033423917192) (lf 140202833862871) (lf 3211553) (lf 9371954881531346681884))) (node (node (node (lf 1188963496369373188) (lf 1044912088491556872) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 106115557138589) (lf 15638241481) (lf 14228676692)) (node (node (lf 10404369013426366930962) (lf 87970459942926) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1679555) (lf 8121131109) (lf 963886881576763476)) (node (node (lf 123705863954585) (lf 15839395920) (lf 123705863954585) (lf 123705863954585)) (lf 6510256153) (lf 141304358756543) (lf 13423345728)) (node (lf 1071961176664227982) (lf 6510338129) (lf 3522881) (lf 8265096200508301541416))) (node (node (node (lf 918820095354028164) (lf 114358336749576) (lf 918820095354028164) (lf 918820095354028164)) (lf 17114341567) (lf 1126030764565946594) (lf 864776899690758172)) (node (node (lf 103914386186381) (lf 120956614574106) (lf 103914386186381) (lf 103914386186381)) (lf 6376005711) (lf 16443416757) (lf 1144040762276560998)) (node (node (lf 125906229436579) (lf 8560289170271767347292) (lf 125906229436579) (lf 125906229436579)) (lf 16846151899) (lf 70926889590849) (lf 125358687682646)) (node (lf 846777897163571364) (lf 141302345490653) (lf 3227993) (lf 1008916280579457088))))) (node (node (node (node (node (lf 155653) (lf 9298276011418640646208) (lf 155653) (lf 155653)) (lf 1564857) (lf 141302345474257) (lf 3293535)) (node (node (lf 1215997190170861574) (lf 9530605582) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 17114325167) (lf 16980484301) (lf 837756401438113822)) (node (node (lf 121508719763613) (lf 9445723842328297963546) (lf 121508719763613) (lf 121508719763613)) (lf 5302181903) (lf 974935) (lf 1144052853146370172)) (node (node (lf 1026919682362613922) (lf 9445777921807710224476) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1810525) (lf 17249067257) (lf 136354475212896))) (node (node (node (lf 1597587) (lf 2023564) (lf 1597587) (lf 1597587)) (lf 3825639465) (lf 130307766132901) (lf 3473785)) (node (node (lf 10182836931263069306884) (lf 936836692819181600) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1153027620096901280) (lf 16040960233) (lf 878307492130979886)) (node (node (lf 88521357582479) (lf 8191345248612301635616) (lf 88521357582479) (lf 88521357582479)) (lf 14295916691) (lf 16980599003) (lf 138548935098396)) (node (lf 1384489) (lf 9298167940976408625308) (lf 3260687) (lf 8264898035527627112476))) (node (node (node (lf 9597689991) (lf 1933491) (lf 9597689991) (lf 9597689991)) (lf 11585104751532957909018) (lf 9076870068535266164902) (lf 13087604776)) (node (node (lf 204809) (lf 999913475881549904) (lf 204809) (lf 204809)) (lf 128106595147913) (lf 2056437) (lf 1116999922857476160)) (node (node (lf 1318945) (lf 14765490268) (lf 1318945) (lf 1318945)) (lf 1108007568553951430) (lf 141304224522429) (lf 136350717116456)) (node (lf 1433647) (lf 140202699612319) (lf 3522857) (lf 8412724190796216795166))) (node (node (node (lf 110512261243017) (lf 87970057289736) (lf 110512261243017) (lf 110512261243017)) (lf 1135012671898730652) (lf 16712016041) (lf 16644137080)) (node (node (lf 8043618172539944263818) (lf 990895281644732430) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1925339) (lf 8389566517) (lf 1035951072684589152)) (node (node (lf 123708011454617) (lf 15839510622) (lf 123708011454617) (lf 123708011454617)) (lf 1549304248956256280) (lf 9445881521099733975230) (lf 139650862661696)) (node (lf 167130062766120) (lf 6510321745) (lf 3293511) (lf 9150593959243499175976)))) (node (node (node (node (lf 1138821) (lf 1035953272043389028) (lf 1138821) (lf 1138821)) (lf 1564851) (lf 1153045214564941984) (lf 3457381)) (node (node (lf 9961593105864873598982) (lf 1044913188271620110) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4362543137) (lf 13503584176538450182222) (lf 878300894658461736)) (node (node (lf 990895282651873420) (lf 1044938478381236256) (lf 990895282651873420) (lf 990895282651873420)) (lf 1712209) (lf 2023639) (lf 123155503644696)) (node (lf 1026919682362613892) (lf 68725718556701) (lf 17249018049) (lf 136354877866086))) (node (node (node (lf 9463472261) (lf 129754385727502) (lf 9463472261) (lf 9463472261)) (lf 12953526453) (lf 61029942616135) (lf 3375485)) (node (node (lf 10268893331) (lf 120958896668764) (lf 10268893331) (lf 10268893331)) (lf 1859779) (lf 17248936145) (lf 1144009972192886830)) (node (node (lf 122608365609119) (lf 1540260) (lf 122608365609119) (lf 122608365609119)) (lf 8043744303020015894674) (lf 17114816699) (lf 123155906297886)) (node (lf 92919941079177) (lf 69825498701855) (lf 3227925) (lf 8265006121918684200988))) (node (node (node (lf 10134610055) (lf 1153057309192093790) (lf 10134610055) (lf 10134610055)) (lf 1126004373065261234) (lf 57731273498665) (lf 12483387450)) (node (node (lf 87971199107208) (lf 1153035863212425296) (lf 87971199107208) (lf 87971199107208)) (lf 1044949476249747592) (lf 2056419) (lf 1144021520621748288)) (node (node (lf 10625756967207516225564) (lf 15973449838) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6510272597) (lf 9445872513900345131228) (lf 116559910174766)) (node (lf 7449468943) (lf 1144037465621479582) (lf 3473717) (lf 8265006128515753967656))) (node (node (node (lf 7379454317793297612932) (lf 103365099978760) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4362592287) (lf 1925227) (lf 17046790270)) (node (node (lf 2214830107) (lf 130851414065166) (lf 2214830107) (lf 2214830107)) (lf 15906513101) (lf 16712114389) (lf 1135030264486920288)) (node (node (lf 1008911880453079196) (lf 140753058660456) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6241869851) (lf 70927023841401) (lf 16913072252)) (node (lf 1532083) (lf 53332555735073) (lf 3178833) (lf 9371981909726180720680)))) (node (node (node (node (lf 1138823) (lf 8412679184486756958292) (lf 1138823) (lf 1138823)) (lf 1564823) (lf 15504023779) (lf 3309935)) (node (node (lf 783713206178758790) (lf 10335911962) (lf 783713206178758790) (lf 783713206178758790)) (lf 141300197744801) (lf 110621361574202983892762670) (lf 954870334661230632)) (node (node (lf 52229017165851) (lf 122056528871456) (lf 52229017165851) (lf 52229017165851)) (lf 184724396580942) (lf 9445854497302812360888) (lf 102265050841116)) (node (lf 11342766243) (lf 123709890977949) (lf 3383707) (lf 954873082366558232))) (node (node (node (lf 1105927) (lf 12617932964) (lf 1105927) (lf 1105927)) (lf 12953526441) (lf 128108608643271) (lf 3539325)) (node (node (lf 10671546515) (lf 14899314782) (lf 10671546515) (lf 10671546515)) (lf 12027736546106338197510) (lf 17248886993) (lf 109964250579008)) (node (node (lf 122606218043535) (lf 14765293660) (lf 122606218043535) (lf 122606218043535)) (lf 16376307922) (lf 2072701) (lf 98967321215016)) (node (lf 128104447385737) (lf 105785658228184424664121374) (lf 3244315) (lf 8412724189696705167388))) (node (node (node (lf 13356032135) (lf 936825697434468360) (lf 13356032135) (lf 13356032135)) (lf 106115557187741) (lf 15638257833) (lf 1638539)) (node (node (lf 101165808427144) (lf 1153042460282191964) (lf 101165808427144) (lf 101165808427144)) (lf 876623) (lf 9224480056518695862450) (lf 136352865214584)) (node (node (lf 106113677910173) (lf 15839313990) (lf 106113677910173) (lf 106113677910173)) (lf 6510272537) (lf 115457138711704186634747966) (lf 123157785346106)) (node (lf 130854635823270) (lf 6510338141) (lf 3359035) (lf 1035937876733116456))) (node (node (node (lf 1171595) (lf 1153011673688178696) (lf 1171595) (lf 1171595)) (lf 12953575611) (lf 15906726115) (lf 1008913529116033048)) (node (node (lf 88521223397517) (lf 11007115290) (lf 88521223397517) (lf 88521223397517)) (lf 15906480269) (lf 16980549813) (lf 1144039662764933220)) (node (node (lf 15235063971) (lf 8191345275000580702288) (lf 15235063971) (lf 15235063971)) (lf 16846135515) (lf 70927023808577) (lf 136353669906516)) (node (lf 1387172460663054386) (lf 8657838113) (lf 3293521) (lf 1008916279371497518)))) (node (node (node (node (lf 1204363) (lf 9298276029010826690656) (lf 1204363) (lf 1204363)) (lf 2023575) (lf 1603345245998456930) (lf 3375481)) (node (node (lf 14161240211) (lf 1044919785341386778) (lf 14161240211) (lf 14161240211)) (lf 869299194305118368) (lf 16040911023) (lf 1116999921246863400)) (node (node (lf 88521357615255) (lf 8117459193125526880288) (lf 88521357615255) (lf 88521357615255)) (lf 123159329734856) (lf 8523849851) (lf 117658213859356)) (node (lf 11745419427) (lf 9298167940976811344076) (lf 3326217) (lf 9150539907251877609496))) (node (node (node (lf 2617368583) (lf 14765416540) (lf 2617368583) (lf 2617368583)) (lf 16711622825) (lf 131407143297191) (lf 13087473688)) (node (node (lf 7895918115861830975622) (lf 17181016192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 963880284776317062) (lf 140753327947984) (lf 1008913531800387648)) (node (node (lf 8191210140627843104918) (lf 15973253230) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5839052823) (lf 1711438235534524508) (lf 117659019165736)) (node (lf 1044936279962468488) (lf 123710025162911) (lf 3277089) (lf 9372062967922403770396))) (node (node (node (lf 1188972292462395396) (lf 1071933686255829000) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 139101174472885) (lf 15638241449) (lf 14362894422)) (node (node (lf 87421711769747) (lf 8117288046444081840142) (lf 87421711769747) (lf 87421711769747)) (lf 1794253) (lf 8121131093) (lf 1008922877850550356)) (node (node (lf 123708011454623) (lf 140751448047696) (lf 123708011454623) (lf 123708011454623)) (lf 8120868889) (lf 140204578824415) (lf 116561118134336)) (node (lf 385065) (lf 8657838175) (lf 3547567) (lf 9150539916047970631720))) (node (node (node (lf 112159649513604) (lf 120955406614536) (lf 112159649513604) (lf 112159649513604)) (lf 12819325103) (lf 15906726117) (lf 954848892238331932)) (node (node (lf 121506572230797) (lf 15838953498) (lf 121506572230797) (lf 121506572230797)) (lf 7449747535) (lf 9298276040562678857908) (lf 1135043454868357240)) (node (node (lf 99517145063557) (lf 8781650099156684619868) (lf 99517145063557) (lf 99517145063557)) (lf 14967070875) (lf 70926889394241) (lf 136353804124246)) (node (lf 1098981675520925874) (lf 123710025212065) (lf 3195229) (lf 8412724209487914467392))))) (node (node (node (node (node (lf 155655) (lf 9372062987713613070400) (lf 155655) (lf 155655)) (lf 1515687) (lf 123709890896033) (lf 3318163)) (node (node (lf 1216014782356905990) (lf 936826797214531598) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 17114325151) (lf 1135037413930598604) (lf 1144001176099864606)) (node (node (lf 121508719730829) (lf 103365100175392) (lf 121508719730829) (lf 121508719730829)) (lf 7449862223) (lf 2040055) (lf 1144052856904466556)) (node (lf 1026913085091496068) (lf 68725987057749) (lf 17249067201) (lf 138553498501216))) (node (node (node (lf 1597603) (lf 135803645821008) (lf 1597603) (lf 1597603)) (lf 8120639541) (lf 134706081079461) (lf 3539321)) (node (node (lf 10182981046451145162756) (lf 990879888347725856) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 581699) (lf 17248936173) (lf 109962840858670)) (node (node (lf 122606352326807) (lf 8560280130087163756576) (lf 122606352326807) (lf 122606352326807)) (lf 14698602707) (lf 16980598971) (lf 139648446742556)) (node (lf 7046897705) (lf 1826911) (lf 3293455) (lf 8264925057125391384604))) (node (node (node (lf 10134560903) (lf 1933431) (lf 10134560903) (lf 10134560903)) (lf 105016045559963) (lf 9076870067985174806694) (lf 11678081070)) (node (node (lf 2214797321) (lf 1044949472155336784) (lf 2214797321) (lf 2214797321)) (lf 128107132035209) (lf 2007251) (lf 1135012668542779456)) (node (node (lf 53330676293663) (lf 14899707998) (lf 53330676293663) (lf 53330676293663)) (lf 1108007568553951382) (lf 139104664527069) (lf 138549740404776)) (node (lf 385039) (lf 140202699579551) (lf 3178801) (lf 7822257249148155150376))) (node (node (node (lf 756688309476966532) (lf 8117288043145546956808) (lf 756688309476966532) (lf 756688309476966532)) (lf 1135011022429913244) (lf 15638012073) (lf 16644595832)) (node (node (lf 8043618171440365453450) (lf 120955809267726) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1925259) (lf 7852564565) (lf 1117015862219309152)) (node (node (lf 864779649745649816) (lf 130856782774366) (lf 864779649745649816) (lf 864779649745649816)) (lf 1794139) (lf 9445881518900173848766) (lf 15034024032)) (node (lf 434227) (lf 8657838173) (lf 3342663) (lf 9298167911833444024360)))) (node (node (node (node (lf 1204357) (lf 1117018065336205412) (lf 1204357) (lf 1204357)) (lf 1466535) (lf 9445746397716005126304) (lf 3408231)) (node (node (lf 86871016292486) (lf 1152999579328708622) (lf 86871016292486) (lf 86871016292486)) (lf 8657575969) (lf 13503516619794991923246) (lf 864783496760524840)) (node (node (lf 990895282853224588) (lf 108862389141536) (lf 990895282853224588) (lf 990895282853224588)) (lf 184724396580942) (lf 8658034793) (lf 86871887822876)) (node (lf 3154452519) (lf 12839366271999406669852) (lf 17248821441) (lf 138555109113976))) (node (node (node (lf 11074084997) (lf 12013748250) (lf 11074084997) (lf 11074084997)) (lf 12416622761) (lf 61029808365639) (lf 3391869)) (node (node (lf 10671562903) (lf 13288702022) (lf 10671562903) (lf 10671562903)) (lf 1630279) (lf 17248919785) (lf 1008905281906409524)) (node (node (lf 105014032031887) (lf 120958896865372) (lf 105014032031887) (lf 105014032031887)) (lf 761941) (lf 16846250171) (lf 136350046027806)) (node (lf 128104447402121) (lf 69825364418591) (lf 3326229) (lf 9150449837458353291292))) (node (node (node (lf 11208351879) (lf 693631317556019208) (lf 11208351879) (lf 11208351879)) (lf 1126003273486450842) (lf 66527500754985) (lf 13087752250)) (node (node (lf 101165808427158) (lf 999920072951316572) (lf 101165808427158) (lf 101165808427158)) (lf 127556839325832) (lf 2056403) (lf 116561655914580)) (node (node (lf 10625756967207516225560) (lf 17181409408) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8120885333) (lf 9445872513900345000124) (lf 123156980039726)) (node (lf 131403384938639) (lf 1144037465621446814) (lf 3522869) (lf 9150449844055423057960))) (node (node (node (lf 900812294652502150) (lf 11006967816) (lf 900812294652502150) (lf 900812294652502150)) (lf 8523358271) (lf 909419) (lf 878294296514854936)) (node (node (lf 51129505521691) (lf 8191345238716696985614) (lf 51129505521691) (lf 51129505521691)) (lf 14027432077) (lf 16712114357) (lf 1144037459983581280)) (node (node (lf 1008911880453079192) (lf 15973843054) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6376087579) (lf 70927023841377) (lf 17047289982)) (node (lf 1466531) (lf 70925010313249) (lf 3211601) (lf 9298275998224501112872)))) (node (node (node (node (lf 1204359) (lf 9150548947436481200212) (lf 1204359) (lf 1204359)) (lf 2023615) (lf 15772475619) (lf 3342703)) (node (node (lf 221203) (lf 936833394284298266) (lf 221203) (lf 221203)) (lf 106115557171361) (lf 17114718443) (lf 1008898684836642856)) (node (node (lf 34636831121423) (lf 127554087092256) (lf 34636831121423) (lf 34636831121423)) (lf 184724396580942) (lf 1153058410315284664) (lf 105563585773596)) (node (lf 11745435815) (lf 139103053766813) (lf 3178761) (lf 7896161310237346398232))) (node (node (node (lf 1006706695) (lf 1466532) (lf 1006706695) (lf 1006706695)) (lf 12953526425) (lf 131407277777095) (lf 3383707)) (node (node (lf 14429642899) (lf 15570403432) (lf 14429642899) (lf 14429642899)) (lf 127008023060679) (lf 130857723298000) (lf 954870336271843392)) (node (node (lf 122608365592719) (lf 14899511390) (lf 122608365592719) (lf 122608365592719)) (lf 16376365269) (lf 1711438235534573684) (lf 105564391079976)) (node (lf 128105521160329) (lf 105785658228184424395685918) (lf 3277083) (lf 9150593952646429409308))) (node (node (node (lf 1122313) (lf 990868892963012616) (lf 1122313) (lf 1122313)) (lf 139101174472891) (lf 128108608430249) (lf 1638595)) (node (node (lf 32437673631771) (lf 1044957168736731230) (lf 32437673631771) (lf 32437673631771)) (lf 876635) (lf 2007157) (lf 138551888470140)) (node (node (lf 123705863954589) (lf 120960238452816) (lf 123705863954589) (lf 123705863954589)) (lf 8120885273) (lf 115457138711701987074490430) (lf 136351925076026)) (node (lf 130853629116558) (lf 53332690051153) (lf 3522875) (lf 1117002670025932840))) (node (node (node (lf 1269899) (lf 12617580552) (lf 1269899) (lf 1269899)) (lf 12953575599) (lf 16846266603) (lf 1116999920173121560)) (node (node (lf 103914654638235) (lf 12617728026) (lf 103914654638235) (lf 103914654638235)) (lf 1062970472298815628) (lf 16443547861) (lf 1117019164512288870)) (node (node (lf 99517145063587) (lf 9445723872015111913552) (lf 99517145063587) (lf 99517145063587)) (lf 14832853147) (lf 70927023611969) (lf 138552693194836)) (node (lf 103916265447589) (lf 70925010214945) (lf 3342673) (lf 8265096203806836424750)))) (node (node (node (node (lf 1335435) (lf 9372063005305799114848) (lf 1335435) (lf 1335435)) (lf 9076653869361316282518) (lf 195720049893474) (lf 3408249)) (node (node (lf 945853788618670227) (lf 1153006176398475290) (lf 945853788618670227) (lf 945853788618670227)) (lf 1153027620231151800) (lf 17114718383) (lf 1135014319756378152)) (node (node (lf 88521357615247) (lf 8117504229121800667168) (lf 88521357615247) (lf 88521357615247)) (lf 6107619411) (lf 8389615675) (lf 123155772080156)) (node (lf 15503515811) (lf 9298167940976811344028) (lf 3162383) (lf 8265105198911463276568))) (node (node (node (lf 4764852231) (lf 15570722920) (lf 4764852231) (lf 4764852231)) (lf 16711622809) (lf 9076870068535266394310) (lf 10470121500)) (node (node (lf 1253401) (lf 936857583540109382) (lf 1253401) (lf 1253401)) (lf 1035937878814244998) (lf 1007733) (lf 1026927930309902400)) (node (node (lf 8191210140627843104910) (lf 17181212800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 103367511432038389123694614) (lf 139105067180253) (lf 123156577386536)) (node (lf 1044936279962452104) (lf 140202833862815) (lf 3326241) (lf 7822176178857304195102))) (node (node (node (lf 1188972293469052932) (lf 1152998479548645384) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 139100905971869) (lf 136904835899593) (lf 15033524320)) (node (node (lf 102815008792731) (lf 8560009904213916385294) (lf 102815008792731) (lf 102815008792731)) (lf 1679499) (lf 8121131061) (lf 1008923977362178134)) (node (node (lf 106113677893785) (lf 127558113624156) (lf 106113677893785) (lf 106113677893785)) (lf 8120967193) (lf 140203773386943) (lf 123158187999296)) (node (lf 532527) (lf 70925010329681) (lf 3162439) (lf 8265105207707556298792))) (node (node (node (lf 112160656171146) (lf 15838806024) (lf 112160656171146) (lf 112160656171146)) (lf 12819325087) (lf 16980484331) (lf 1008892087766876188)) (node (node (lf 121508719730843) (lf 140747824168986) (lf 121508719730843) (lf 121508719730843)) (lf 5436465167) (lf 991351) (lf 1135043458626453624)) (node (node (lf 125906229469349) (lf 9445732885811436437596) (lf 125906229469349) (lf 125906229469349)) (lf 14698569883) (lf 70926620958785) (lf 139652339056726)) (node (lf 1098979476296319140) (lf 141302345490641) (lf 3342685) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 548871) (lf 9372081002112122585152) (lf 548871) (lf 548871)) (lf 1515671) (lf 141302345474209) (lf 3375461)) (node (node (lf 1216014783430647814) (lf 990869992743075854) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1581121) (lf 1957999) (lf 783718703467708456)) (node (node (lf 846764701413228684) (lf 11007164448) (lf 846764701413228684) (lf 846764701413228684)) (lf 6375989263) (lf 2089207) (lf 95667712540696)) (node (lf 8412526037914533249156) (lf 53332555767837) (lf 17249050817) (lf 139653010145376))) (node (node (node (lf 7158066364012550996100) (lf 806232303759261710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8120705081) (lf 1099005867797004452) (lf 3187075)) (node (node (lf 10182981059645553180690) (lf 1343628) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1630403) (lf 16040960209) (lf 1116999921649516590)) (node (node (lf 105014166282383) (lf 9445723845626832846880) (lf 105014166282383) (lf 105014166282383)) (lf 14430134419) (lf 17114816747) (lf 116558836432926)) (node (lf 7046766601) (lf 69825498701911) (lf 3326223) (lf 9150368772665060474908))) (node (node (node (lf 11208302727) (lf 2023660) (lf 11208302727) (lf 11208302727)) (lf 138001528627387) (lf 1908841) (lf 13087653934)) (node (node (lf 88520954929289) (lf 129756331868240) (lf 88520954929289) (lf 88520954929289)) (lf 127557309112518) (lf 2056439) (lf 1135014321366990912)) (node (node (lf 10625612834976808796184) (lf 15570796648) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1108003719927611542) (lf 139104664527037) (lf 139649252048936)) (node (lf 909359) (lf 1144037465621479638) (lf 3309873) (lf 8264979106917989695528))) (node (node (node (lf 900803497552822404) (lf 8560009900915381501960) (lf 900803497552822404) (lf 900803497552822404)) (lf 1135012671898681500) (lf 136904835670185) (lf 16912572540)) (node (node (lf 8043618172539877081226) (lf 127552879132686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1053962173263921290) (lf 16980582645) (lf 1117015865977405536)) (node (node (lf 1008894837821505688) (lf 15839592552) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6376104027) (lf 9408965512754617893054) (lf 15302459492)) (node (lf 483379) (lf 6510321697) (lf 3162443) (lf 9371954888128416448552)))) (node (node (node (node (lf 1335429) (lf 1117019164847833190) (lf 1335429) (lf 1335429)) (lf 1466519) (lf 1153045214430625952) (lf 3162479)) (node (node (lf 95667109314694) (lf 720660612170121242) (lf 95667109314694) (lf 95667109314694)) (lf 11806492703664705568800) (lf 13503584176538449985582) (lf 878307491728326696)) (node (node (lf 1302559) (lf 114359947362336) (lf 1302559) (lf 1302559)) (lf 184724396580942) (lf 113643749955258445950943288) (lf 92369446043676)) (node (lf 6912548903) (lf 12839492374438441861148) (lf 9482770506747171569856) (lf 139654620758136))) (node (node (node (lf 11074117765) (lf 1112511164086730778) (lf 11074117765) (lf 11074117765)) (lf 12416622745) (lf 61029808136231) (lf 3416479)) (node (node (lf 10268893319) (lf 13959790672) (lf 10268893319) (lf 10268893319)) (lf 12027736550504854511682) (lf 15906709713) (lf 1008913530995081268)) (node (node (lf 122606218076303) (lf 13288898630) (lf 122606218076303) (lf 122606218076303)) (lf 134155184283858) (lf 16846119099) (lf 138549069316126)) (node (lf 101716168319113) (lf 105785658228184424664186958) (lf 3162395) (lf 9371810766343270563868))) (node (node (node (lf 13355835527) (lf 103363489366024) (lf 13355835527) (lf 13355835527)) (lf 1126004372998078618) (lf 66527500738601) (lf 12886040640)) (node (node (lf 101165338640520) (lf 129757137174620) (lf 101165338640520) (lf 101165338640520)) (lf 127557309112456) (lf 2056371) (lf 117661167542358)) (node (node (lf 10625756967207516209176) (lf 120959567364166) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 5839167513) (lf 2089087) (lf 126455917625396)) (node (lf 131404458745999) (lf 1144036915530088606) (lf 3359031) (lf 9371810772940340330536))) (node (node (node (lf 900812294652502148) (lf 936838891574001672) (lf 900812294652502148) (lf 900812294652502148)) (lf 4228341791) (lf 1007723) (lf 954870333587488792)) (node (node (lf 6241361947) (lf 8560280120191559106574) (lf 6241361947) (lf 6241361947)) (lf 15906611405) (lf 16980549861) (lf 1144037463741677664)) (node (node (lf 1008911880453062808) (lf 17181802624) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14967087323) (lf 70927023841345) (lf 117661971955796)) (node (lf 1466515) (lf 8657838161) (lf 3244369) (lf 9372062974519473537064)))) (node (node (node (node (lf 1335431) (lf 9150593983432754987092) (lf 1335431) (lf 1335431)) (lf 1368215) (lf 15504007331) (lf 3482023)) (node (node (lf 10403111059) (lf 990876589812842522) (lf 10403111059) (lf 10403111059)) (lf 141300197728417) (lf 16040943791) (lf 1008913530189774888)) (node (node (lf 52229017165839) (lf 15839002656) (lf 52229017165839) (lf 52229017165839)) (lf 22549364817) (lf 1121531563521933496) (lf 13423050780)) (node (lf 11342766215) (lf 123709890928845) (lf 3227913) (lf 8265096191712208519192))) (node (node (node (lf 4764803079) (lf 2023588) (lf 4764803079) (lf 4764803079)) (lf 16711688377) (lf 128108608413863) (lf 3408255)) (node (node (lf 14429708439) (lf 1933452) (lf 14429708439) (lf 14429708439)) (lf 127008023044231) (lf 140753462198480) (lf 963877535526600768)) (node (node (lf 7010483411371519295630) (lf 15570600040) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1761367) (lf 14020102025499227619420) (lf 13423149096)) (node (lf 1044936279962468516) (lf 123710025195679) (lf 3178785) (lf 9298167905236374257692))) (node (node (node (lf 9740061028098481635332) (lf 999876092217769992) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103916399665309) (lf 16712016101) (lf 14228217940)) (node (node (lf 10404368998033204142098) (lf 1071978766501003358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1486246157188972610) (lf 8389599349) (lf 139651400097918)) (node (node (lf 106113677910169) (lf 127557308317776) (lf 106113677910169) (lf 106113677910169)) (lf 8120967253) (lf 141304358887647) (lf 138550948364346)) (node (lf 130854635823246) (lf 70925010329693) (lf 3350935) (lf 7896161319033439420456))) (node (node (node (lf 85771370446980) (lf 990895281242079240) (lf 85771370446980) (lf 85771370446980)) (lf 12953575583) (lf 16846282987) (lf 756690508633669660)) (node (node (lf 121506840682651) (lf 114359544709146) (lf 121506840682651) (lf 121506840682651)) (lf 5436465223) (lf 16443547829) (lf 1135033563021803622)) (node (node (lf 125905424130211) (lf 9445732879214366670928) (lf 125905424130211) (lf 125905424130211)) (lf 14967070931) (lf 70926889590881) (lf 123159664394326)) (node (lf 134702859460773) (lf 123710025212113) (lf 3539287) (lf 9150539925943575281722)))) (node (node (node (node (lf 1597579) (lf 9372081019704308629600) (lf 1597579) (lf 1597579)) (lf 1515577) (lf 195720855224421) (lf 3424633)) (node (node (lf 5704687641) (lf 103364831576096) (lf 5704687641) (lf 5704687641)) (lf 1153027620231151776) (lf 131407411994799) (lf 1144021519011135528)) (node (node (lf 105014166282395) (lf 8191291205416773091360) (lf 105014166282395) (lf 105014166282395)) (lf 14430150867) (lf 17114833147) (lf 125354795368476)) (node (lf 15503581351) (lf 9298167940976811278492) (lf 3211535) (lf 9150548914451132366872))) (node (node (node (lf 4764917767) (lf 16577790056) (lf 4764917767) (lf 4764917767)) (lf 9150449853405299277976) (lf 9076870068535266394278) (lf 10604339230)) (node (node (lf 2214797321) (lf 1153030365654286406) (lf 2214797321) (lf 2214797321)) (lf 1035945575395639430) (lf 1007715) (lf 1035935129564659776)) (node (node (lf 8191210140627843072142) (lf 13289095238) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 122609976631495) (lf 139105067180221) (lf 125355600674856)) (node (lf 483375) (lf 140202699612375) (lf 3408169) (lf 8264898036627138740254))) (node (node (node (lf 110511187370119) (lf 738678308946051080) (lf 110511187370119) (lf 110511187370119)) (lf 864795044787683484) (lf 136904835899561) (lf 15033983072)) (node (node (lf 6862900449933387776138) (lf 11007016974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1794243) (lf 8389566565) (lf 1117010368419266646)) (node (node (lf 123705863938201) (lf 15839494236) (lf 123705863938201) (lf 123705863938201)) (lf 1549291054145634328) (lf 9445881521099734106334) (lf 136352327729216)) (node (lf 4362461225) (lf 53332689952801) (lf 3227975) (lf 9150548923247225389096))) (node (node (node (lf 918820095354028164) (lf 8560280116893024223240) (lf 918820095354028164) (lf 918820095354028164)) (lf 17114325179) (lf 16980484325) (lf 1116978478823964700)) (node (node (lf 103914654638221) (lf 8560280126788628873242) (lf 103914654638221) (lf 103914654638221)) (lf 6375989319) (lf 1040503) (lf 1144050654123114616)) (node (node (lf 125906229436549) (lf 1062977070173061212) (lf 125906229436549) (lf 125906229436549)) (lf 16846119067) (lf 17249067261) (lf 125359358771296)) (node (lf 93696104730989123072213014) (lf 123710025113761) (lf 3162463) (lf 9298167925027583557696))))))
set_option maxRecDepth 524288 in
private def p16256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7628289a88c2714144d646118a0a1e720dec5090379038e03a80e281bf01d406f40e580ea0392073c07501cd0afe15382be85730a9c15c409380e6024a2afc5070abd093e0f5824e849b07ac12645678a0e159a2b0c5070ac1038603a80e086570aa4195407d80e201f203bc07100ed145e28285168a27141428945118a0a14422b2c5070ac902760f7809c83f707a40fd44418a1211022e6c509102511162848444887b142421e443f8a1210fa221c50908850aee15382ba88330aac20c44558a161152046c073011901ee038807a80f301c403c445f8a1626121a1c50b06850d1628583448693142c1a4426b84d61732151c45f0545180630886008b770dcc2dd46058c0a184a521c551091d25d61b783fb12e928560228047043901be014806e8ba301c417881011429166e06185f500b207362eb859a80df030c02c406d80da0024037418b806e28c20c1c18b001e060a047c073009a073404745bb86e2134a0dac1b5043907fe0ff85db0ba116c631485b08b3316642dd4a41805a06cc0c54a3f851a1d6251ec2a905cd28ee01b8a39805228c251bc28d129928d629485628fdb1fb43f285710fe128ce10181d29463031402c4a2f8ec61d742b8875e945b08140e9416b82d6059c11a829c945300245144a2b802e0612514c017030116663088598871b0cb41c64a27871a28962fd85ec94470a6c10980ce8b5318a42d449fd818202922d5c6190b55036604a80d893b306540e9405d805201721a3c07313fa0f24046831f068d092e0f5824a828f02fc4ec81470b5f16bc31385b693d70dbc4f54a21808600ac03445bd8bae16f2048c0730121287e048849d0795287617484050635286e2ae83ca943300b406481af00dd1496292824a942f0aac2694a15805601e24ecc2d113b1284e02189aa8bf718a42fd434780960d1a508c377141f142c1a349ff80e627fc004808c941b0fc418b4a0b86de0f2a503c36f0aae281a504c36f140f0fe41e54a0587ea0c5a500c0711401280e0398a01808602324ffc2f100e6040403c49fd8a16141c1e749fb85b6142c28383c68b6b18442da49f987e222824fbc3f1122127d60e884a085330a4c14c821c93e70b6416e81ef03da009a4f8c0c900cd171e30285c692eb04a41e445fd8bea17f418782d107190f4e4f883d307b20f8c4be43d393e225d41e9897693e30f6c1f783e512e501fe00d800d05e601fa4f7c987057908e60348067047203324dcc123024e0872381c3eb062d1bee17183c8892b125417346c9816a0d122e7c50704fe173a2b1c5070ac51b160f4822f03f509260f582488d831bec36086c50ad61b22360c5730af21c0a2cec59d0c4e165209ec6c1027a26e43724141840e080c0a049ed939a198a4f5c3fb073d092613e82488a2b141428a45978c32165a4f4c6630aee197228cc505046e118428c49e78a0a14624cbc505132d279611e899693c709e42c282a0848702b406641e783ce0354121468583ce090a341c207040604da2e6c26904da1a0c2e6868493c3080c06646c1827a1b024efc5050476144a4eec36d0232035a4edc213054105860b0829e93b3025406b49d789d626da31ac5df0c3216822ecc5d90bb618ca2e9c6350ba5275614081d093a7077432249d18c9e198c2b9866a8333066422046b18a0a117c289454b8a0a1ac2277c4ef08fe152a4e5c27705412726266854c8fbb08cc13c829c8c431f744e486208b9b09fc4e545918b2217324e7c1e904b608ac27981fa939b199c2bc864e8b83185c2e049cb80ea07ac295824e8c431b242be86ec8c3f188430f49c98ae215cc35c49c380ea07ac4e149c783d208ac0fd45c98b92187209ec13d0dd215e435c413d8aee15f436241398272084c09e488f81de223a4e2c4f30a99270e13982489383141427682310a25172631785c88b9f14ac2b145938b26173c0ff49bf833e126c22146b189ce144a355c6ab037e1ac24dec4cf043926ee27b81fc8dff07ac283852b09a507f60f481fc8df71bec37f856f0d8126e62bd86fa83af147c2b041d583aa08440eb49b7863e0cca3ecc37501c1105e08f811b01ca07ac12584c7043907e60f481f885471414274879c833b14143ec40d38a12067420b843e8197034c10380ca853f0a8c101829e8f9b1f3c3e585710f9926d60178988936701c4179802f00f526c611981bb135f084414e49ad846e146215ec2a705791f7e282823b0a311f7637f86e50aea1b023d0c233047205b219ac50b092a0b9c19283bf0a520d14109856286630cc426283348f3f130c266832e837b066422141b9837208140de479d8476145a3cdc79d0f361e7c1a587a08fb708f428c47d9847a145a3ebc7d70fbe1f8c1a587da8faf1f5c3ee834d0fb11f5e1a883570fad1e763ca879d069a1e5a3cac35106ae1e524d5c073011d26a62748510934f02dc1e28285068a13342b149a580e60234047806900ce02dc1408239130d26260388988934711c417349a186ee134a4cfc03d133b0724043499b86f60b9a4ccc03700b5265e27385148bbb189c2ee4995817e05224c9c03d010d1606142851f0b012646313859c931f031c10e498d8c4e16ba4c5c5b10c52167a4c4c2ed00f5160628383bd0b02158a4c3c50903320872409c19f08891e661ab835d06a21e6222ac19908aa0ad422047998f32204c4c2c0b10689) (ReplayFast.packedGroup 6 0x16c281448b825227fa0fcc22f03f111360748994814315fc2ed8281021e013c421884709160b0c160896712b212d4047849b057e0cdc05b821d0a1e24e40168065017a263c117891707e20c5c2f785f50bf216f41b0835f02920284399844d0e9d143e0d789388917210c287802b116d0ece02785f30766181416a848a8b4b16940434b19809201a2527c32d0e952896512838e8fb303a407580f111f6257c3ec82f1149d1b1627686c49457002451545a58b4a18142474b17802e034c15e4a9d8582295602482bc8827104c21e4a3185fa00d4188805b9566016a4ceca310bdd266607c88fb02220254585476988560b1c3b445b9805626222dbc99113390b4601b899914aa07ca0a5c2f11539035e088814b0b7216dc2d889910112020c168800501ad046e04b811b01c12c5607f8076962706ac0b881809597109421084d2892300d417e81c515960c4a1d9c5f30bd618142f483b3075e043c19b8093057e070c2148490962310a42a78490862b0f5418a4b0f852e12e24b2c2fb05f22592586c22f019d01f6179807c96170dac07680d696130bbc171847d07412c1e1fb831a95f70a3457d4b05816e0d1211cc067057602c411c405d87e2031402e8316960704a42ed4b0185da29f2541c05115052bfe05683c8883f16fc20f4afd956e0c4a57dc3f3029d2be615382e680bb2acc02e4af7809e0aea57ac0b1141d1c6e3908719069a1c6a579c72106ae1c72578c2f707e20c3a577c021030d2bb61ef830e95d711940dc4617866e0c0c30b4ae985fa0c3a404c33910112b9e1de82850ac92b96178810500f12b8e1a28500815f040c13140ab815e02ac0134ae185fa021a56fc5eb06212b762da85f095b700f45664ad9816a009a56bc5090a0e128256ac4f903f92a8628d82b30a6e183c31b408b807a0c0c045481987b20c5617c8314902f137455048158b2218ca408c5d30c551e6e01a805a8a031e6c280881106a60d3c40b4811902a0d6440c450186b614041aa88108747043c19b83b4873b0e7416d83a295a70a040e94ad185da01e2567c3e3061d293e0068078901f0dac527480d823a0232405c11d140518460c0818508ae2702233c4670c211f560cf843e8a470dec07145218a42148c17347d38012005c0c441cf839e049c04844358586012421a457f809e26aa159c51b0565075e2bf8283093a075a136c56f04da0a3a24ac4950ac11f4640587d50fa611243e8480b901a113c226880a901b203c225880c959b0bf41888acb956e021a28fc51f0ac52b261b782e6958f0bec1884ac583e62ac42814ac3850a159a37dc3e90619182637d83c7050a15822e5c5c10b9516fe30485be958300a417b83f103162acc1874abf8b2e01ba55ec9cf03052aee094808c9573070c048459b8052166a55bc5a70be92ad61f5830e956707342fa4ab18bbe17ba1c8ca2507212abe1b582d6946300a45184aad93221712532c22f019904fe1bd813e86030c04532413382660232042c03d06060212555ca010502284a554c13514012a9e0e480888a1f01242874a9d80562a72552c30913392a8e1788a9c9543089427e4a9f842e074a096c12d0fb10166052800500b12a2604a8a88953b03ec03c4a9b825e280254cc60f0a692a5e029843f05712a5604a8a4c8a1f0aec28782bc836b02dc1a441ad835a06d2549c3050bcd2a461938a0e825b04b417380e50a5a092a547c33f06552a3605e8148951705e40134a8982260db406b41f3860207ca543c36b0222035c2d78148949b0dac0888a4d01ad27f619689fc950b0a9c4d14a8380a60872183c307022e0212540c471133701d44cd4a7f845e0342518c597146129f6015807894f70bcc53cc02f00f116ae2d585b294c713b45314a53805a294a53bc4ed03f529b619c8a6c94eb0c1c08c808894e704a45014a71811e26e45014a6f880e0e7a536c30108560aba535c47508e6134a534c3390561299e2dd84d308ea0b9a532c46d05ad298e118851494c300840c24a5f846207ea51ec37d09a518363068609083514ae2a2853d0b7628f4269427f84fe14ac2b34a5d811a012c10e4a5b863e0d1252cc02b00f518be184862e94af13e4362498f8192263a2a6c341017513c6278854c94ab17742ca4a5383660192528c3230139293e04a80ef01ad29362da85a30109292e08082f100f929260248026948f13345074a45838a020a4f2c171004d26fe1b580d883e710ac0f949a5806a01623cac3390c2d18be01a899c8c5b013c04946298a5609fc12546278392264a30cc005010910d621a82bc8c2f00f415845db809e02322ebc9910aab07144c94553838a021a20bc075082d143e02189a4828f03ac0a3450385ee0c42280c35d0f2910c62808430867b140c19e44fd89fa143a27fc4ff0aa90ace27f8552855f0a9415741f3854a0aca0f2c1e503e50ac615282b08a4b07ac29245d58bb617522e1c5db0b8516b62eb85ac8b4f175c2d342d78c520b5a305c6170c15183e317862c8c1318bc30445f98c3217e22efc6190bbd179e31385e68bff189c30745e98c4e17fa16bc5e905ad179e2f382d6935b01d40398138935303cc03c82db01c1264e1818992934f14144f245198b1614620ccc50903311b2619386c883af141c0eb46b184761ac24c2c509137d1f762c287dc8fb301d43ec48138a0e269a3edc5050fb5)) (q (ReplayFast.packedGroup 6 0xdb41d84a8786ea038a534c5db15a615fa533c1c7091929860bf8a8a94bb00345304a4d83d207b40c44133809604ca522c2a705961952521c5090a16013c15f4a3d85de2c24242492987aa0fa44944a238a120afa510c2c700d1287e1778a66943b0d9c2368a92942f07a40f58264941307bc0f580e492fb0f7c1fa897c940f04bc04649ff835e01924f5c37f1479279616d89dd85c612124dfc50d06c526e627981fa93530b3c15e499f825202424ccc1f50305264e26184cb084d262e4dc8a5c92c7142c05b821c81bb098406e8266908b0bbc2a4810313d517fe2ff85ea90830c14521426d8ade09b240bc0ed14991e560768a86868f176c1a3455789be14d2147c579051d0896112855689231e7424840a188020282181c3030f291536028854c8fb30bcc03d44db844a136a3d8c02d16251e4607789be85130bc4144478b845e2b52364c50b0d911ac627486b08ec71e3c3b185790f211e2613a81d88e9f0fc457442458a92091239ac1b300d9197e1608a1c848b0dd407e83a0823f03d4122811f01bd18e6090837b01ea0382045c03d0606022c4cf463594062b4c509461b8846061208dc11b0439181e2eb8add0b6908e60158049058208e22ecc40d0ec9175e17c8aec8b930b9c2e2c2a9142d170654f813a825b03ec1ba82ed00e22b440068011025916d60758a8880b317f40e685ad00b116ce38583550eed13ae27585108b5f0d5c39e45a5806e0bfa2d1c2fd1569020e01a80831549167e18f83428b270d9c5494077839201da1cbc3970661155e26d85c9102d150e179807889ff0a9c02989e485ff0bfc534426d8a3613fc13645378a3a14da28bc4d9089e13f611484fc88cf13ac233428f844e135c28e828f09ff176429a44dd88c61f7a26dc4dd03c912de13d824e892300740058a630fbe061a226c3090b4910d6141851e885f150c1cf441f89f226da20ec22d09ee05f40fe438f89da08c428b42b1854e0aa457a428b8cbe197401341ff846a057451141f3802a02320f8c75d0a321e0a02bc03b00ae21f42dc88b6822b13ac0ce40a18ab204ac1e5408b8c6a07ca03bc11913ba262c045403f8bae17aa01dc95900ae21f401d88e90142254c17b88b70056280403d8077021e252419d80f9122e23ec0f8880f15ba2ad201dc1c512b20bf401f805710fa22dc01d85c50b8e26442f989930112254c0878435159e12ec4af85d1140e245c08b8962807722dc4ac82fd03fe257c56785eb1322021c01c803b022907fe02b828b10f9069601681f5035e060208ac05710fa045448b833b1291045602b887d005606944ac82fd007e121c422884112922b944af82b1156a12ec2f685eb0ad216c44c889990112043c08b811512c607fc3ec85570c720cc427f832d0f61069602b887d034a257c145c8b700562b944a441a580ae21f41588967034a078c1458917129222dc19dc02b16290ac64ac82fd007e015c43e84350952254c4b7899307d22bf201fc95900ae21f44b684b5096e0bec01f804901420b0c47481c90562257c56785f30c0a0af4214831388da1232158c05710fa0b0c15889170ba222da158c05710fa028447481c900920bec1f883130be617ac30289910112043c08b896314122c4415e4289820a29e201fc95912da12d44a984b7007e23a40b4c2fb007a07240438149932217ac281403f80ae21f40218953116e00ac0b4803f122e29cc2e880c712c6257c198834906720cb43b7403f80ae21f4021802b02d202f422382fb108a210449c81b314421164230845102920fc418b85eb0bde17742fc844d085e10b401f83610f061e2419d858d083a1d7c30382890516164a01fc56909b60d34158803f083e16342488229071d124627e861b0c46164c2e0828903521cd220fc73d0efe08a420f81a8889b1e2c1a682ae871f089c39a414980ae21f4021802b02d202f41f883170bde17d42fc85bd06be0ce44b18a9b11f60234087814901d203b403c81f185e2257a0b4c06708ca019202bc057116d051e094809281af0ddc1e340a3809e009a02bc38f11d200d4051805711f60bb449c802f0b5e01e2051c95905fa154c1c788e912b20bf44c88ade80af015c4a44083957e168202bc05712be0bc40828a791271015e1c788e9089a020c01a855301ae245c2268297071e23a402b81470146043c08c80bd12c610040b440a381de0254014859f0b5216c405189bf03e2090412f444d81de25bc06b8917071e23a402b844d0232258c1f285a3092225622d1c3ff0e3911361c788e9028e00d452241478b3e16c440740d7871e23a4076814712de0fb414681c501ad051e076838f11d200d454a808386120bf44b684ab12b1015e01a80e901fe245c0888999005202fc04a85b30b6a29342cb85a3028e015c0ef8082871f11341e889a913fe245c50f88fb0e9e0bb41c78948943f26a42d7c0f912910e3e074810512be0dac2d78029017e02542f685f50bf616a42d885bd071e028c4df814f0a6607c4120828704c127fe4d480ff129126a649c802f00ed265608e808d002a26a2381c2e1094116be3818958889b1d3c17682db127200bc0388077129203fc07c891711f611340878113132a258a226c2f112be0bb44ac83eb089a16bc4074995943e0f2c0468091096e1564423c04d03a51d3e49c8733805e01ea02dc03700b5143e1ff831a80b7) (ReplayFast.packedGroup 6 0x1e642c280788f7b15a41c484d709fa187430785370ea114e63de87c504de035428e85390a6d1b163628119045e084414d815d02c6295c386c70d0e391c6638e83570e311c3638687188533076c387418d845206340d441198232295c14c829f02c6057438c8a6315e51c361ab8720898315dc2b687ba853308bc0f484c1042a0a6406644f382c62b4a1d5c71d0e1a0eac39242938f6a1ecc22787a2823308bc56d811914c901e607484f30a460ea403c8838823303a4260827716222a9c1258a57045e0a4c0fd89cf098a18dc08c852308be1cc61d38944823303a427981f9107229ec548802f00f2024408c463781d218dc0cb41199282238c48083a905b625344a2811907ba1caa394c8ff0a1a240a27fc3570f190ea616d83ca874f13fc1d48731074e1ca23bec94d128a0f744a043a987520eac3be44c1845e1302588c22f04ea13062608b1a960f02340e8467f845e2b6a33dc67b0cfd1836029860c8cf719ec1ab867c95b7058c0664acd82e206122c5c58b138113fe3c38777075a1caa21fc4ff087d2a9e28382791635130626081fa953315ac3f3463787160e243b84387809a02321c2c34b0cb5092e117827303f6130c12542b3832e1c741c28718832f1c8c3ba83870f09064e0cb819284e3147413882b3153218da052c029065a0292548c02f15a111de23b82e6951312c44a44a7d822e27ca0c9c193004d29be293855e934701cc4d1439187d60e4455a43498bb60234025834894a324a44384a41854e0b32518c3bb03690ade3648027056e02e41a441eb85fa07aa2e5c085156e2cc22e4c53d08fa15142e4453b87fe04a409980910a76172c507481184ee0a7202cc0f100b1143e176850e8b9713341bb85cb079514ee1e483cd06f2172a29cc8110d0912f629c84bd0a75175e0f4822d04390346102821701a10c1e1838ab70bad21ae4358929834e24da24fc573093d22461778890851f0fac494426984d20a3a180c2a506011066210841888af08dc22b4a1785d22c1a504c12b1621263605b898c816b02d454849ef950627ba1d9c3050765262e29382e688a712641e3438d953a00ac2298b1886c703041b141cf87c60e32047c08f039e262a08cc10f02320f2c4a249f1808627c4538443988562a24281405d834e017220cc17308721062503c1c91599016601483e3018601624f9c309154d26361dd8a5a8b97127414185608447088c2e54017801a0054034400f802e003c03447ff905a074a2f2c32d11610a0613a828102d916962b687fc893f15ac2b887fe839b08cc56f414182821e82037c0370b4a17940e6806e882b127c0cf8414912315045374059865a01620f9ca07025e07cc0268a6701212126021809288af162c22b8512844b15e411245cb83ca172c0d4484388ae1e7241dc32d128520e645580ef112120d61e987770f060d343b847618ad61d82419cb250f0d10662398418816702cc06d8a5090632a9455b8316905b26ac140808c905700b40c2822d1526285404b4829864e02d404e4827809e0af2410c843104226cc41a4817834e28c2317cab70c4d168e5638ab70c5d07b607f807c814701cc0f681ef054e028a2aac47105de2b22079c0f314f904fe09f8820841b108c520413f841a168c4c6813f10621d3c413413f841a26342d18555105604fc50b8839105220b441d82f7007a205a415c555136620ca2aac20d131a168c424855510552636015804313e601ea30cc02b0fb1155630c8554841b20d401781e903da06040c4820d0402116c0dd413f81f204fa02dc029034e016a3a7c1c515b5168e038874e83d707ac2f585a28e9f00ac5244619932217ac3a741eb9322263430c413f8416083c0f581ef01be04fc5044b4585de2a12524c1ed03de0a9c524499d85ee00dc4ce8ab483e70dec0f940bf817e1c2a40bc095102d285e0828549142d2d0e52d83a0882b105421f4b4181e222c259fca5d01c1104e27a89b6837b06f420980d3030913ce11784f296170bbc5854b3d8a4e11e259dc9b300ad2bf657e8a6c96730194102824295fb177c57e4b3781620d224e4c4c513912cd619c82ae963b039c07080f504952c2e2a48b1c92fb0fac4be497387da25ca4dec4c7137926fe1f789be8c33044430c8b0a9667012416082ba96630bdc1874417882e0382597c377079d2cb62a482ef09092cae264832e947b152451e418794c614542748186965307a40f6818096330b0458c4b2794c6060a58dc1e916352c962a78a2f0ae615d43c14b2395060d0415f4b2193d6039a181c5a10bbe0c0a58fc2c316312c761ba80fd073d2a1e02189ff14e1149607b8a8684ab09cc12a852485a3069c1684b1b8456087258ac02f16292c4e02782bd161315fc0cf8a68932b2c244ca40a5818603bc0524b1187f60dbc50d4b098012203217fc81915620bfa0d6c50b0a0e0f32091c2bd0bb610dc0938123035a263c0364afd8bde2062279ca5703f613cc1ce4aed8d920afa4ffc02d019227fa574c195036d2b7e13a829c95ab09d40e94ad38b1a0a7a2b2c2790ac9183621d82be8863156c2984411882218342184acf819a019254fc213153d025e04b8026829b0a341fa814c957f085c10280cc952b10ac1d84a93835e06ac10e4a8b958e10a4544c5f30c0a0ec2533c27b03a50ec62368a6683e704bc0f980e686db071c24741138226))) (q (q (ReplayFast.packedGroup 6 0x1a742b5869e8667111c15582a70666110410289e68d531a742b7869e8667188c330422184420cca351c2e10aae08cc23484a08d0b13fc495467f80f622a2311c4470c46129c30ec2a70c39195e36986d50ad61b5a311c6230cad16762ce86a28c6b18d434e4657854e22b431dc42b117118de15580250022184427484268c6b1a3c2bc869a8c671acc36985790da9189631288ba8c6308cc234462b85520a9c332835d06a218ec57a865a8c4b25bc311c0110fb1187e28482150432141c4fa461d858e1952164c2a705921952307c0ff15a111de039837908ed182e10389da81df225407788c086d701d41ba8b44839f0dac07781ce8bef0cb406183e306bd17c6198832a8bab1ac430845d3884622d22e2c3771595170e1bc8aca8b0f071447545578466278a28bc25b0b0e08ac56f44bf89be113c28b86230c3a182c307841b097e155a2cec6a90af21a9a2c8c5790ae61fc204bc89f01e222aa022c075008a025a25ec27704ea02420f2c4bd102a07922c5c5910bed115e27484568b0b2a0c15f4495931612522bac8a101d6224a22cc31908b20b1a04aca13032a18d203bc09500ed10be203842e8a731e1429bc7830af21d72221c2e9080a0b1418d41a1888626140d089aa8573142c28482b88a4b14341ed83608a47207440f85791001147627f829a8a33071c35144ff8a7e151c2e244fd8422080c0dd44f787822c120a4c049058601aa042c149010913b61bb82e6887710ec3d687af0ae21eaa21dc43b0f7615d43da443b8ae615f43dc413b905a04ea029c05308760af2186ca270619122601681b3163d107601a879b0b3a2a92055c0ab01990efe3028840873b055c1214237846e144a1abc27914690cce27181e486470de41e3423189da297a0fec4ed046207f205cc0b915b10b4e082807c852f0ce416a82d307b20a5c30083af0912206416ecab1055d0a5e2f88818849702543ca40a5812a02920cbc15b0119064e02789a8831b0fec0948a0a82c7013c57b8451057d03563e687ed0ade15e42bd881c80f3135c0c6856b0b86189427e40618e861d04224873e80bf0efc51a40478f061e142b58786802f2c3433f806100f20964128825b045e29940ab8291052e26ec20e817f008e035402f801681ab0e7427b833305520dc4191839f05ba2982023c33100f201840b1867f14ca0a5c11789bb02f205fc125841d0522055c12c825104b6064c00b80d50e19005e0f48069002e011c50a80df154e065a06ac05f06ae1c9c32c87730ee21d4406a8459004e0d4439484ff0edd0d5e1ab878305161d4c395834d08b203543bb84ff0e510d5e1a583570cca1dec013882909ff0c9c291845e8497006c009833104950a6614c871089c315ac3a3446984ea0a8221bc2790ac50e9e5a088a085cb0b9444b80eb11490e2629489a083cf224c07788b080c32c3403c80610f1613e40f3822f03d207e406682911656263a0fcc02d03f10b96078888e82c713b403c822f05ca1452030c22f019e01e4532833b02c6079c030825904b6064c46742e5852e0332159c02b15c9079e33f8b0d00f2096412d839d0f1600b40f381f983562b320f3c07904b2096c12881e9154e29940ab8291131e0a5c2928197835a065a030c1e9045e01e412d825104b2018455381e7019a27940b181570522263c14b80e304de065a0f3c061154e01e412d89e504b2094453f816302ae0a4414b80e304de2c6c0cbc5050a160e9c417884b07120b920c9c63705650186586819300c21e2c0b8802d0309018603c825b00c2162c12c807d045e08440fc8251147a079c2528471054212140ab82db01c6065a1c5c0ef11a5065e0cb82e507121c6431b88d287130e241c580d50e3a15dc391438b8eae15dc3a943898e5615dc39742e58e421d5406a872c832f23f447c8637032e1c742bb872083cf01e412d822f042209640fc80610b16033451e82110536055c14b8b0f070e0bac242831b05ca0b8c23a82c1092a0f2c0f38b370e3618dc476897912e2022c4bd429b85b20b84242406180f20964117825b042207e40c9821903d212b425784a30542055c0308acd0f1628f45868a1500d20b0c28c81fd098a130c57a8561106a09be1d489dd079501861178061005a033a030c079045e084425682a102ae128c257825903f2064c3c581fd147a131426184ed0ac2033c0308469086e2bd41e68834832708bc0c9826f0f15064e03c8259147a064c58681ab1265064e03c8259045e096c10881f903260aca0fcc1630b1a0a820c9c07904b6084411781930542163431b419380f2096c0b1863682330b7416c819280f308bc08c807903f209be0d580ce84970a2c33183570cad01e64e7807883cf0e9459b83a680f308bc53b807903ce092c3aa822f0232084414d816304960d5c3a941e780f208bc08c82110536058c362829d0ad2055c1c4838b09c2147429b86310c56187c2e981fb09ee079c13783570f7e145c3e1426f845e0464108829b02ae1cb20f3c26f03cd0e26117811904220a6c0b1878509fe01e652b8775045e0464108829b02ba058c52b839d0ee21b14117811904220a742b4829b02ae092c52b838900f21f043fb826f01aa147434285d50c6607ec26a853680f31b141c4822f0232084414e85690536055c0b182190496295c26b85390f7a113c0d3892d10ee00b40fd84c509ee) (ReplayFast.packedGroup 6 0x259a1cec2f312bd05a60b4888286a3229c01bc351006e24e21c7c14b071e00ac0388aa90086284c0e989d9040a066c0558064806f24dc2568036871f28045098aab0b8100de01b821a87130bc403882b084370bc452c886c806f00dc1108389127906b610d8215026e06b21c4ca39156628121a8c35100ad0e161f5832d018217f42d6800286bb267443e42d788de0b5a1acc2f70c5e2ad21aac62f15e10d4e251895c86a324cc4538619008b088417b8ab5044217bc2cb8a3b10d900460088044869f004423b434d8022125205cc011017102ae00880aa869700444d142b780220ada19ac0111501075e00881d6864f00442aa42e78022298216fc011143d0b2600885208563004456442ab8022266a154c01106690a9e00882e6804f00440134287851e249a110c2211141073e2f685fb039d0886110802b0fb2245a110c22110c50936297824c84470ca45654221921a063e01b859b0a0502a61928327150a10fa053c56f0ae61e32001c0a90006029a08acab714f901a60088a351316158a012c07303a9008e50e88b0803f138c11088150a69006607c85428023007c143801100320b24032806900aa0ac401280230b120aa4230838f033a135408a83850d2e1b84357818f0896088a08ac28700220064164806500d2008c23081150cb1008e0118664804b0a1c0088019059201a400f866105560a9c228843d09560b1a011c2df050e0b24012802300220064145806505620d4432d42df803e163416f81e10ca10b2600f82c90966290432a42df850e190a154c4e900220064034806508ba0672143c2a70552007c21782870632100c1fe8343003e162433286cf069a0cc436642d9840e085c0dd4287803e10bc16c831b050e0d2c1ce82de86970d3c23383530ce20d2c337435386aa0d2c1a986da86ab1b741ac86d8869f0d541a786dd06ba1b7a1aac6730cea0d4433842df85be0aa41538343141e02dc1e5428785b210bc18d828707110d3e1aa83530dcd0d2e1a7834b0ce510be143861c873b160c01280110032008c315828a8713018c520420f85c618220e2c20f03890cce081842e865f0aa427642e18a0e0e2214dc2f3090908ee2b481b6840308d41ce41e9864a13da0ebc1e9105507161038b22836f0c2c1e9419981e227f20cbc2730456094414e409f877a173a00fc057013e129c0cb801f0346004400c82a71442291204fc197066625a404f819911ce07243234199803226ac04fc333032e027c13a81d3040a1b5415081ed1169065e0cb84a3036d065e0cc81c50946027c0cb850904ea28b423441978c4a075c0cb820104761bbc2b586ea847715c42bb870484031bf4380856d0dcd065e00c819683af006455d85648333208400f81a3033220dc34241c588c219520dbc1d50882191a0ccc0250022186a04fc65103c2007e0e2819909ce141417082d905560aa400f899714c6269c100823b0cda14ac345832f013d06660e2829b03ae18940cc81b7089e1a6c23286d2889f15cc34f84650dad06de0db81990d1e119435941c5836e066431281c5036e0664312863508c21a4214dc1b70332189400c829b0d1e1a2422d869d0d5215ec34b84a315ce113a22dc625033206dc14d845b0a0a009400888210c221a1222dc6890d1e006431a869b0afa15cc34b869f0b02128c227c0930883071c2c3429b83320a1e2328654838b11942318632836f066432181b708b60a6a0dbc6430466009400881b7053a096c410847f09fe062441b41b784ea09cc32381bf0c990666199883d107e0714143829b03321ac431b41998c4a0ccc0cc866905360aac1548635045a1104361856b0aee1b2c35d894704c2173c37f83b909ea06da220c5790cc9027e04f8692850f0664119864283330ccc41e883f0332071627f8946836f1ad41a686b683330664199883d107e190c0db84a712ae113c35181c5093a2ba40ca81bb14e211020e2c287054e254417b850911ce00f40e28553155a078a227c643036e113c24e83330c4a142447381c50b3a1ac414d4509803226aa227c3330c8606dc0cc883d107e18943818ae9032a06ec2208a87122a0a343284441907a20fc17082df05520a6c5658531128e091c0e841b78666004425c8441036e14244a341b7866620f441f862505c20b7c1548915051a113c14f82a1042209cc0db853115961472227c6250d961b1c2b589e70d85110619989690c4a113c22089150aae0a3428c4441889e0ccc4b4844109720ccc00887dd0a13183c45a444f85062762220c0190882072422744418c4a279c2ce419985560a9c0cc8441033e1a241998019038a113e4d588e686670aac15384470c460ccc32b85170d7a142422786d103321a4228bc2ab054e1bd421e819909361a6c0ed86a68a13195c4108623088e1af422785090a0e13fc16c80110cfd142623f88210c4a1b142b985710d7e142434c86e30a2e0c6438184b88a2f08cc01280110a2e0624574450985560a9c284844109fe1b5610289ae8d8b0aac15386f903321a7a35fc2ab054e1afc0cc868e8d7b11fc410862505560a9c3788509087a110424c84ff040a0844379829d0ae61af232bc2a7088e0aac31183330d8a1b5421e84a70932189416386568dab189415386f50dee113c2bb86f10da2116437146c58666188c22386250cc20aac153843d05560a9c0cc84990d36)) (q (ReplayFast.packedGroup 6 0xde4218435f87a6011a02fc49900be0afa136c49904d90d7639184c10e390d6e291849f103615bc3fe43598a16288a1aac35112990d4e521861e86a32c943b1434f8eba07743a640a381462a1a1a1c945129a0f744194329843a0c561678052835323040d488c2862727ac070430f92c60c1e54182ba850f25f41434107820e24c2180c54709090b862b58270820f041c49782e1043621b2170c4a305c224dc46f8029102d0bfe2a384d285ef15ec4a642af855e1f2a178c56b12990b8610d84a30afe0b7624d819285970a1428f42c793d62a12157c7e50ade1f9a156c327054b0b3c329429787721032136c3c5057d091619b83ae827704ec046422981820d7a112ca370e290886015801884371864453420d86b61dc2100c1071159078e08588390c79077e1e9865c838f137c13641c1859227120dec12b143506a61eb88ca8347078440185a51009063e2d5880e82e70ca404e4169925221e20a3c34b069e1712083c107028e129c49c4147806624c2083c107136a129c45b4107806622bc4d9895881f7231c25288ca81ef0b841e6408594d60a9a02dc7ff135500fe39e803783c21d72019c03f010a00cc01b88b7117222cc02d8297141a17cc30281c7108203b625688ba80b700dc04288b900660f7c17b88b500b60c5a06cc2ef048900fe06c8447007e0dbc042803302860bc401b88b70ba622e44fc81c7062e17cc2fa85c70b7a12b445d80c1051a05340f1814f021e068c0748b3f0ae9036606c80ed0bfe140a076c085006e0bdc54a88b881b300dc45a40bd8e92077c3ac4085840200fc0198143010a00dc17880bd0ba611c459684a5146e0a7c3278327007a128c18388d4817b00cc042803d060e00dc459830b088e00fc1568327058e194a042c03f006e021406c80bd007e00dc01980ed07be05cc177834b06ea128c44d40ed8946235206cc2ef06de0d2c05ec4a31115021617b8311055a00dc019803f010a0bbc15280bd041a0d2c1ba860705ee0c442f785f9006600dc252889d01820ce429240bd8bda16c42f582ef11120d2c1b283750bce226407581c101b1021623882ef02860dbc19383350696006c009800b003a220407586530c7a1294083888d0a920fd424284590515016e2f98605152900fe01b88b100660ab40a1803f05ee2ad42fa85bd0bde17e42f683eb006e0a941d385e5044a03041c28391137e007c0a740338e9e00dc45b805b094600ca02dc30b10420ab41638085006e016c45a4085806e00cc156822105e221444418823005a27c2019c201059600cc01b816880bb00345774033831e00ca020c47501d900ce04082ad04420bc401b80330ba60214539804300ba06cc52980bd166e086c01b88b910320bdc2f585ef0bba17e419c82ff07b20d7c1b0873b0ef20abc02084e5045210b420d85bf035102d6236836c80bb0214539805d05de00dc18582ad01ee2352042c05d006e216c0428857108a213a042c03710b2071c1ec8297062e12b42f983bf10b90176040803700ba086c02e803705ee0a94156885b10aa215c0948ac70bda17cc302846d038e0c04557848f06ca21342a783cf016a18e4427405d806e021402e88b8810b00dc07d88d080670ab411082f1006e0c2c2238033010a051c53981bd0ed2235a0a3c03705ee216c42b842b12ea2b1c19b82dc810b00cc22382ad04420c2c25c83a505de0ab40424033855a088401b82f7061e00cc539843911ad00ce01b82f710b6215c2158ac7158a17cc0198605028e070c189430f806e0c3c57e88d0861f0c542f585dd006e18ec17b8b34837b00b40de42f1806e229a16bc32506850b2e01b88b8847b0cb41b1422586d20b5a10dc88314e622ca106c0371105080601b88b6810b0f6419c808481f700dc02e88b081ef0ce41ec84b9010b101c2a087770b3e0d0c1b8839a80bb0a5c17b83e3061e17ac1528592808b0dd407b8890806f011401b814b008a00dc07d82f114f200dc18582ad010a265402e8350810b237c022803701f60dd4042810f01c200345514045967601120e7c36707aa289418a412f8c52038a022c9330e9e011403dc6191271011601b82ad11be2654022405d888e04ba01bc07b006e0a244d98948806f0ab410081cf006e0ab402e8220840301ec59d821a82e705cc2da41cf949601ea0b9cadd062d01ee0b981cf00560e7403d41cf82e6063c43d4173839e05cc4d988fa839f23cc0b9c2f7027f073c188412f859606e439b81a710d903c616d855d02560f3a076c379054d00fe110813f06a203b401f88b506160fac19884a9081e17943b8403f844203c409782f7007e2ad2097c12f12fe0bcc01e830712f20cd425288ff130604441fa85ca825f128c4af40f181e2239c25188e881e3088409783fd05ee128c1ae8a010086294c1218201066208f4078832d070a1dcc1c882250eb504be1a9895e81db0d440768b3b044204bc4418359117104be11088d106aa221a076c221027e0d440768b3b117222cc1b383eb025e0c5a09fc351167622c2097c3010bd903b6110835101da22c41f582f7054a04fc4ce88b9116e22d441188510ba600b40d9831708da17b45578893025e22a4424820d030a07e452e81f702e6299c59040ed87fa08841f882f708061ccc179839d061e21f42fa8a9b1402010c2de88fb021e294c0768a8c88072b0411043fd9366) (ReplayFast.packedGroup 6 0x20842528481013e07d408583530232126413c843702b2161426682d9068904662388107001a027c085825104b212944e081f50902208417982db01f629740728409090e0d7c0ab87230e4a1c7c38984df04e1042e252809f001a041c0fa848110420bcc0858507093a12642e7826302b205ec27e81bb0b0a046441480f502de0a5c0b5416f80ba08ec0d4416b8e9a059e0df875282b328ac4d4410b894a1024085411b823e046a085c4a5013e2704179810a82af0e2c44e41418ff607843f0412f8f661e8c3da84bf0f6d04861ad80d50346078424f8577100d042e1a888ba81b71cf43c284bf0f05027e24081070306027c11983150375027e0838481001a060c252826704c209042e7809f01b6103204fc4711042041c240800d0306129413085cf01f6081413387df09fa1f4c179809f02120d4406e8b0700ba0d3a07dc4fd05b206ec4c381950941036e00680f5094a1f7c17983d1014e03ec04ec317013a17b204fc00d020e099c07a848103061f4c16e8140813b16c446987911139003608389b300190176143895a801b041c20c800d084a0174016804902421294240847f0022042c41c809f13fe027414e827905e1027608384250092027c4ff81fb005a10642408011021611fc252882106b211c404e80db072205941248408813f120423f84a5013d036e03180db14a90276083802d0302007404e409f853e103c04f4121833a01241518064821b0cc433d40e380920d640168a49004e088c54240df85ce05cc54240db89320fba04ec4a50139027e4a6813d00be0d8a04ec05f07dd0046024835900ea2924008405d820e0034212841908e22084252848108fe0d4c008810b1072017422b89b1129a0a643918721093a055a02ec839001a11fc24084a502de2a14126894d0e2a0a340f082690d621c3a01fc64103b61912008c075058d0036006804906b2041c01684a502de0174118803f137207ec26284f9013a0434085809f02ea009c00881d701b6037c1f7815d02c209bc57140df89321574576409f820e003401684a500ba02740868049007e26e4118806502ba05440af83be813b012401f81fb098a26e4118816f005a027c0ba802701be02744148213057e253414e8499014d037e0ba8049007e26e44f2823102de0d640eb80df07de065c13b80e281bf0a4c097409f809200fc4dc89e503f208c4016806514ba027c41c83d507f9027e20b824301c101760068107094a11c40c187df013e03a4086810b0662037c299848300b9037e083802d031200840c181af009213ec06f83ef02ba0a740b0828100cd037e410804906b2106414986291641027e083802d031200840c181af02de11c409084830592017c278809f039a0a7412a84a104ee037c41c8717056a1c6a04fc94d02b20cd404f415988120f4c4194121820e00b40c4802103f2060c4f28107035e048414f87dd082e078a0abc56b0e4904864a683ef093a0a4c31480df10720eb438a405f8092126415482be807f00b40d7822f00c9003600684830a6611c401f80e90216017615581ce807f00fc27e816f001a120c54284a5020e0b244e287d300be1f7c4d8894d00ba027e41c80978e2a1c842b9872480bb129401f89b1001a05bc24182c9138a13f454281070fa6017c3ef8471055625042048342801b129401f87df13620f7c02e810b021a129401f87df09fa26c416c810708e20d4c4f2809701ce00340108189062a175a04bc0e902aa04844a6877d0a6e073a02ec4a5007e1f7c4d88821129a029c314805d10720894134405d80ba2794071405d89fa041c238835313ca03940068021031208b4187403f82de12940838097013e1f6c0e0803f03fe055c279816b042609e4139801703c6017406f403f820e129404f87db012e00fc085815113ca29741ef80e6807f027c08384a5012e27940c18a5d04620ff441c80e102b200fa04fc107013e2af404f8107094a025c0b3810b02a627940c18a5d032e039a0b3c09f020e129404b841b02ce0dec0c183d5846208ac14e827903c50dee1ea837b0811106e08384a504ee0a741158182880725343be804683c720e4178409f820e129404f810b00ea07040f189e503062974073823107bf18a41f741e3894a042c04b8155007f04843be803e813f041c252809f038205be03a81e2813f041c252809702de05941ef823113ca29741fe883901ca027c1f743fd8e2a1c3c38f87230e4215e425f43ef814e25321efc183020d025e14f8097021a1c543878a3707bd070624181c103050f7e43081a712150f5607080e3032e0172187c2cf00a60c3a0e7c941128a073c4a143cf801600740c243bf8216129408389e514ba039c314826f07a60d6c4a643b99052009a1d6c1dd0f4e15e43d4439d936227444a640a78ec6029c3b0875e8723059c408816e870b0d64410816506aa065c1b084d286db1e3c39683ad0ef50da63a284e10e850bc6390872305e21c92134c7130e421c8c134871486cf1f1c3e587e304d21f9216ec2dd13550d963f68a990fc50a4e024836484930924095812506c20874269833f0c1901e63d187b70f6a1ee414980790f490d9624c8813057d0a16142806886ab0cfc1bb82bf09320f3a140c281094a041c20c847106aa1f740a984a104de1154398435582da0a141aa401f8d5a007c3744363928225341f7835a86c3)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc150827304f211fc023406b820e129400f842500a608dc01f802d08e20274109820304f209d425080490662033403582b50155017602e815902de25cc48f409d820e003401f802d16521204252842500a608dc00f840d00920d6430582a1034a08d400e8a85013a2b2c19283210a010276266879f15c5014e083800d0902129400f840d007e0124016805302fa05dc358809d0152038c00d89ad051618fc3278663028a15f41438920815314fc1238260813b129420683d308fe041c0bb81ab02fa0984063807301de1ae2029c47f020e003401f8481003e129420c8425005a00443ce809d0426014c1e9840d0092046405480df04c102a6083800d09021294542803f00be084c3ce802d1652007c0248359083211c413d824709422b2c0548321015710340668500813b11fc0838419084a00b40088053094a0f4c206804901e204640bc80df01720cc4055850080a700b410181f501e214fc127825f1366042200fc107007e1094240800d094a0374289801f00a60a4404e882100920d642388017026e2a4c57c81250036153204ec2910139014e083833b08321094016801100920d640b58175104211fc238804906b204dc57c801b02fa099c130815f02aa15341aa8052833b091c5654175894a11c4594813715f2006c00e818106622a3c565853f06c2156c12b86c102ae19dc0f0867882d7041c19d8419084a00b4008804906b211c409e817d0356208423f8013026e098456581bd0dfe0c8c1a089bc827b12942388b29026e2be400e8181066211fc009813d1596055c1b082570cf5007e083800d09021294212803f01ba144c00f8409020e00b402484a502d605dc1e9817500be006c1454175820e12941e9817708fe0cec2438047083210940168011094a094c06386e90dca1bb433e856b02ad05ae1488107013b00b402483591652005c032401f894a1024083800d0902129401f83d3084a0374289847f013a05f40bb82610b9e0d6c06386b90dd21bb428d801e818f2a1429780e2813b11fc083800d0902129401f83d3084a0374289833b083200b400880490232017c1ad80c70426037c1e98261048202744ad40c7805a012420c8425002203c419882e701be1b24063850082331ae40f0869481e30604130801d049e14bc54240dd8f3a03260d781f5052a032411f408f868202642f840539596091c549405186822bfa00bc0c7002e1ec44c7403f820e003420c847100a200fc06e84a5013e014c24288210a8e14fc07880fb011d03c6078833f06ee183457c81bb079d023e2388107090a14fc2a38821066a106410481f509a61f4c1bb835515f205d41de89d080a7041c00680dd094a00fc04780fb00a5023e252803f02d6014e20781070832003406e882100a200fc08c8483094a11c41678053057206ec047818314560d041dd81f7019e0e14269819784ae0d8208cc33f0c1a06ec08c416b820e00340fa80dd0fa60b3c15e849b0eb207743a440dd80a212044108107059e0ae43298137150900fe0288107001a106423880dd007e121441085470a7e004c078c35309a5004e19f837707922be41e3801304d900fe083800d01ba1294028882101e200fc0b582a1042a09dc09b8a1a82d7041c006805101ba2084078803f08e2065a01fc147066a11c4104829504661a0c09b83cb15f2127401f40f1833a014406e8335020e20840b58147035a041c0a38471026e2be4078864f0422286c4ea89d2833b03740288471104205ac0cbc353020e04dc0de80f0828f290c0a3416b820e11c410482050406051c098813786ee170a098caf90c9e03be0e889d281bb0144006810705b6120425280ef01ba03ec1508277143503ee119899881bb03bc2408107001a0bcc410805113f60b6c24180dd01e2286c098827d0212098a06ec207040607d43e989a9093612642bf83a901ba04da077c00d0902208402889fb05b6120c0de80f1052a03ba078ca8301e20f2413683c681e30d0419440ef8286041c10f899903ea1e843e9826d059e1db43b58767038e1d6204fc9c10fbe060a047c0f1059e0c1a028c4a50812041c4d98051020e003404f84a508e2208404784850a7e096c21b80fb0305023e23f800d1042027c0b58051094a03bc027808f0c1604ea047ca43052a023a077c107013e12940288425046e05ac0cb8139033a03bc542835703460b940d440fb846603ea0d4c35d07560a1c4bb41a385ca1c720cec107001a027c2528051084a08dc243825303be2a141ab83d3008f1e1c3c187530f0a011c26b827081df1974077863c832f014400682950522041c04f84a5084a08dc41084711176065c034804701f606dc1b488c5034e21e20cbc9e90ccd0146252840900a105d62388107090a129457c800b003a01c40c4815704ba18f2028c1071366027c0b58051094a22ea0b5c107001a10642388075150a0d4c1be837f104227ac565830080a3041c006809f094a11c40b584851042151c29f810b02ea2a141c084c9064a0b3c028417b945e2c94419857d0f1d014615d87d300a228ac0fa84fd13dd05d6005801d0c42061427e851e82d711fc0b5416f87c20f5c48e416b859e1dac3b2857b0eb104f6005801d0baa04f20acc3f5051e0f74491409f8906027a08cc2db14ba0e5c195410b9382277c0c140ef81de055c1f483dd1199027e083800d08e2) (ReplayFast.packedGroup 6 0x19c410806b0afe018c2ed880b00da002c4b2813f112501b6021807305ea12d424d8497057e07a457c406b80ba019a003c8b100ce00cc44188ad05fa01ac45c88b7000e12b416188bb0df617cc3028a5508520ec2003c067110601ac45b88b90392011400383e31166100419885e503aa1fd2035c00b116d019e457802b0fb22562022c4bb001612e2011c2bb162e0ee2003c3d911060c5c0e488310bd6001c4c88a7511260114011406380860b0c521812280bf06cc0a4405d806622b2029c1b50691011e0c780a4807f29bc2af8529054d0086027855105f20f742f58021076617a40e184290c5a0e8c15f4021809e0f7418285510be617ac1d986050bd210a442082bf05aa0912008c4e70022042a00fc3e70479007641085c8802f2c0c29d401382be01b2008ca63132e06c40c1400d85060242005c107136608042518821001a005c193800b020e004429e854500360dbc024835905de106423884d3151e0e640094011904212940068017064e041c008866708e20084248864f0cc615e426b8227003a28dc48c401d87062cb40f2864903c205f43204011801a041c00b800b009227fc2528a09108a0a7400840179042002c0248359020e00b400682ef083211c400f80170a8a1524295801d08fe271c0c44017803e005c2528021801601241ac8107001a10642388487053e2cb421288430b762d1400e81a50cce198c15089e309ae09cc33582e10c95005e2528107001601241ac800d003e0bbc2388021168a006c00b89c313fe184c14e8adf042609e413b803f02c22d0c3558945129a0db42b58666807f01244ff829d04f2184c2014017805a0bbc596810305220e841cf801702b6019420980bb15250086005804906b2041c00682ef08e2008200fc00b008e041c01f801d003e00b423f8189030a08b44dc4047894a00341778471008e1212028c41f0735011e01f801f020e109428889ed129900fe005804906b2041c00682ef083211c42958af900430dcc1b88acb0909007e005804906b2041c006836b05de0e0c20c8471090e2cb42a484a5084a210c2dd8b450696007c09c864f0cc6199c13589cd09ae2a844e9849d0cd5007e024810304ce0e840be89b7057e126c00f81e103ba1a1a00fc68d03b61a82005c00d055a002a008c327108a0fec32e864f0cce129417b400b803e041c0068471165a004417784a50832121404f88210a56002c00e818509fa147c1ce4011842a004200fc107084a003420c801f042a082c2dd82a51689007e0838425001a1064008801f104216ea00fc2cf001a194c5a2401188e2086452181d115ad00360838419001a00fc016804906b2007c2528a4d00220084207804701f60a8413c8277013209bc1aa82fe808f041c252840f005a293402483590832011c2ae809900a2134c19f80d680a307dc2a3826104fa09ba023c107094a103c02381af005a29340fc804906b2106410e8341038a01442a3853f09a60ddc047405193ca114a023c107005a293402484191332060c0fb8065019a090c1a080f700a100860088107001a007c252803f00aa103402e802101f6011c31882a10e9a09cc0b3404781f6129423480fb094a11c40c18a5d1382273c12882590536279407289e305ca01e2010c4a500220174206803f0042011c109805f0f06019c03185b3068a0c7c0294067894a004402e85d880bf011c1018213002200fc0248107005a2b3a023c021020e007c252801100ba103401f802d149a07e40248359090e011c549805f057e126c1a7405f809200b405880b700ce0ad458387810f061dfc3a681910892136420840478042041c006801f094a004402e840d007e00b452681f900920d6420c89990306297410e81f70c32019405680b1057e011c12e83130345011e02f80db02810086083801f094a027a008c107007e00b4006801f149a07e4252804906b2106423880110662027c0648047013a263c10e806b024a15340108189139e09641c2409d8aba04ac04c84d3067e2cba04cc4710a7e091c1b0406b805a29340fc804906b21064238898f043a04942a680210132062426981650a7e065a008c011007e007c0068291094a184c0248359020e07e40168a4d131e0cc41e9840900a71e0c106870a802312942048010808f07dc2a384fa802312941e98107003e129401f8053002200b40248359014607e4238833100d6018c52a849b008d01ae024816d00ce275428082b51026128202fc49906b5014e00884a50fbd011e3fc81dd0fe50046083803f005a01241ac800d003e29340fc80110522014a008c107007e007c006802d094a10240c2801d030627040fb804906b20cec526841908e2011c2428011150a017c29f825d09a60c9415f849b02f6055c14c4047820e007c0068a5d133200fc0168a4d03f201241ac82db008e03d408d40478906041c01f801f001a12941e98409030627040a18487008e173c1b387830f0a1dfc29c84be808f0f4c20489c1067604840ab812f04ae011a029c98f00c9007e01f804906b2041c016800d0832109424084a50022007c029879d081e01ac0be81af03560274150820b04f209dc09b83ca813b041c024835908e220840a3813708fe004c130819d026101ae2388b29026e2be400e807103020b9409e82590219014e00f8107007e10942528487081a014c11b805d00d6)) (q (ReplayFast.packedGroup 6 0x20403f8012804b072400780390106009404085b90182121c01a887a801f02040078025090e02040e480c1006900e60418045000600ac01c800515ca000201cc00300760304041804507ce092c01c8221000100d61c1832d06621d2c3848abf03b2084c4f0402d8392293a012c487010200b41c18024805f12bc02b402d828602040034025866207542208a4e8017129c005401d8906007200cc3e506b5004e003800f00f6050c06580c1090e07540e48706801f22c40038003114e220c0078019006a0c242db80128033003c42840138b2a28e4428400f9106003c257800f004a2a74219802d00be2ccc16282e90286121c0e4801908be13341b881d508f20a9c03a89ad00250066219842905d20fdc00c81c90612121c158846b091a18542d389f3021e2cf45054025801e0b1401288ad013222ca012c01903920ba40a1848706de0fdc15384b308d600f445f828d07e61fe405187f2801f220c0168143090e003c5998a9d01a6075401282b700ea26b40e480138d02045c00940258582285a00cc487004a0724352400f801e22b2009c1111131003e04588b4800f00644888007003201dc00288e5090e023c0ea809d005e2a44259838d058a06cc50c87350a1e003c009815d166e061c19880bd0fad0276041887a811f023c0418870811f2c0407f892c80ef22c400cc0070032228403b88d9003e0e3404782891211023e041885e80ef228446c808f003e027450b8b01029603a4478890d00ee244a04ec2c5011f020c43140199496001c047801881330c0c313403d807a189c22685a10a9e177c30b83c6811f12bc45b400180022502044c0011191021e00088a280d7000444a40598002232a024c0011185011600088788073000447b4033800222f2011c0011261008600088248033000444280070032020c42940198886000403540078032008400388a511b6008c432892500b2236a011c925011608e448d40078042121c003802311de21fc18480c3005200d44d2859513220264043402391ca016443d40078042257400c8023160203fc24380070042253c010808b11c5008e458802180320084011803311ba020c43340338046236402c8862804724544508239121a022c46c402194960084011888b01062162011c88300b22142010c8b50032220c32f808b115900660028019003f000448740198006040424380190002238400085d102d202c400085d110dd006653d84b4800f0bb4038802b00920b040798022800b00044aa4003915e0006000830b00ae002c45c8b3b1275000600c8b3b0006001401980390616008400382fb000222c4441809d115a010c2f985ef0c0a17e41d88429014a0afa00cc0210436015a002c30b0042001c02b86191141000e0548b3b0152000c019805705de0c2c010800705f60004441882313f2027445680430be617ac30285e911520ec421482bf066e001445986c9003e044c449837501b22c2c4c680e0800b015c039802110420c2c0058041067e2b2c0fc8a6880070c2c01080070002015c00588d9071e2282000c01900ae26cc1858057001622e402b80191366008400c808f008a02ec00280010005001601c83168003020418580570016110405d82fd004217b42f585a913222b840448001000a04440568221033223e2056c5ed0b5206644a1403982860fac4fb4003817600cc0a182fd015a02741d285ed0bde281c2d485f90072000a022c0af061602e402240af8176008400c802d05662a8c1f88317015e044447a40b98176050c04080ad13f202e205dc30b0042001c00c80571366228205cc30b00ae002c1fc81d508821d32051c469040a1e2200cc0a90146015c01088a7126600ac0f588f3003224aa057c5eb132227ca056c143013a045445940a9914e00840158ae51255028e0548906803f03f43038892800722c41f188a10bca0e9c060801f0146000c18684db063a162c19e40a980420c2c00340a5866e028e196822880bb010c04681351356276459c81d2804300cc0108953014626cc02e40a3804200cc497405d80420172033c415054d0086010887d00ce00844d9886c80ff0a2443a40678042214202cc1a70161008602b8059136622dc010830b001622e42d188828043015c185800b11720bec010830b1516064a010c30b001622e403388b307b20c5c01080ec80cf0c2c005804f00ce02345848a69057e03441dd88a113f202fa033c2fb009e0c2c0548311116217cc2f786050bf2019c1d8405980b224e4185800b015d016602c80570616002c18580a280b3229c02b80590616002c49d893507b20c5c01084ad127901661858b03120e031402c83f1141a24cc2fa836f015a16f449e80a5029a0a34087814f00fe038407588f2816300a420e40af91be168c49d40ad801612b405140a981520632055ca9f027502a617780730082002c2bf82830ac2074c0cf84ad032502960748105146e053a051c2cf1625027e256840e813b27e418b409983962602036cb09057d018e296806280cf10a415f83370bed018e29782a6800f018c00385d100ce01b4047c033091222b2033c0070ba2018c0228079096a019c45440798016015a036c00700d71744457406780160bbc2a08407104221145878333015e09fc1b9837113ca163c2828aca80c7001c2e888a6800f001c01587d900ad001e458800714e6) (ReplayFast.packedGroup 6 0x16400580c3001e001402f808700ca00ea007c00f0065007600b801d07a2023c19b84af095a0164005808900c2043c1dd80490aa20c141da80410c05007600b808f095e0084027808b00c201fc00582ef03d201ec00e805108f6020c4ec839f0736060c0cd80b30062009a00bc8b5000612c445d808505de019c2868319006a228414683f3002d00d601a80858052002c45a88ad05a222e2016c04d007e1f4c515822d005901d604882a080db01ac016406393b2060a023c8f3008e24ca01bc063006d01561028a32808b01140334035800a1014005806d0069010e02a80ce80630154018402d80aa06ea015c02b005900fe021802c800f0f6c003400d801a00fa01cc2e9007101b603a8060806b002c042802500da007c52d400d806a003203ac1e900d900661b782d6800f0064003406d80da001a031c07500c50036006800680b7016c0034037806e001a01ec03d000d00960128006806b01d401a403f80ea00fa049c0750699024625e8006811f058c003408d901a001a00ec0750039022e4168006810b290c003408394d2001a040c995000d01fe2bf800680fb01d4164404d809a001a025c04b000d01ee03a82a68087010c003402780ea009a03cc091000d01de046800680e726ac0034071823a001a02ec127000d013e027800680a7001c02e805280df001c5668a2b00b5007e00f800680d7001c0268195135501a610282110541004e03a8007050a004c0484067800e01d457b88270afe176c0f48066807301d41fb836f007101862ed800680bf07cc003405d8266283a022c2c1005900ee0378afa800f00ec0358006802f07c418d4005800a005c035803a802f001c002c005008a005a020c60501690016581800500ba25d402280410266291c006405d831a0012022c045160604cc50880a1133e04a41c3804103a5011655d840102520f342ac8041108e267a020c0790956005a01ec2e3101a047400a809101ce09ec58e402580e6007401240198aa20062016c04510a226d4436401f842e012c02d4019860a0ce42158a6d0bc617843028601075e0ed416a810f1572124a006c561026a0032009c28300d1000603582f300e2006426184cb08ea00b4020805d000225144d982c9054e14a401e8013001612bc4a68619037221ac49b894b0aa21fa402f801f0daa08dc2bf84450fde11243f5405f8f9e164428887ee807b0064016803c80bb11d4179853f090a00f600289b3095e264a016c0190996130c26784cd098e01c416f4019803200b41698000806f12dc127827d012500b6035801905a604b4016802b0086002c2e8805d00bd00b600c8a4b095e002c03589b300320b4c43581b909620a7c0168945129a04b41798071006e00f4153805f00122b441ca8393055e0f84482405f815626aa01ec86b0372253414f803d0632241451b87c8807b0b8c23e80d509d60e6a016c06b05a626cc1798071064e0e2424583f706de285c25884af08fa2bac1cd8039129a0a7c43589d7068e0f1406a401980d6001400c8061005a16e401e84b1002d00f64d98909125a26cc43581b90e6e12c418c894d053e0202016c061003201ac002802d08e200dc2388473007a01ac4d9805f009e15fc2ed87d5104e0afc05b8345098a29a40dc886b0962081436a894d1392145418c80d480bf00f44a2806b00a601da01ec06b00be00f203bc2cd066224fc41d880880c312bc0024037958600342b3401980d600b423881ed00fa1f6407c8009135602ac016806b000a1f64004808d135620b430c81ed136611cc2388061095e1f5419882bf07760f1453489d9096211f410289cb13ce00dc00c80d5123100665288929003221a201bc07714a20f9c01b40778e7216bc3a14061800a01ac3ec8009135600b403e80f9096e01ac3ec8009135611cc23885cd105a18640f689b305c60bcc038805b13b2081423d84b1095e11f41a6846904c207f4053896b10e624a4030402d800a0bcc03882a700ee0cbc1be807b005a250a036c04f00d900b64a2832509a2131403589b30962002c25789c9129a18642af81b910d6109c1eb893700fe0c6401681a10a221f4203fc365046e0aba03dc06b03da1f64004813b042e002c02d407785e601c4153800b00ee01ec4d9892c80f712bc30c82f300e20a9c0058077136606e4435807b0962253403f829f1212020651b83ed0f9501fe0358995002e0e0203dc06b05e601c4153807b132a0ffc1c0407b85e601c403582a70962102c1db808d0012262203bc06b05e6186403e87d901f200241c0808d076e0f0418d84af059a01b4035407580e201cc01d406b936601aa037c5990315001e00388e880d7001c46f403b800e220a011c003004626cc01d4065810e03ac035403d808620b4509802b012a00f202fca0300862c040158151012a019201ec065157e074a01cc2a7041e0f1c01ac3790a4e0a9a00dc1ef0036026c4f58084805b2a5c15d402585d20e6a00fc6d515a9004e5448000800b0014009803b003e009430c8002804b0cb419883e7019603043cb809f059e1e4a009c00100062c54011400f80de0122003c013001e0094003896111720b4c4a5401387060cc401280070102004c0ea84410e95003e00780258016015a009c32d12c1003e4b68007801e020400383830662121c04081d50059003e00780390b72020c00780250706))) (q (q (ReplayFast.packedGroup 4 0x1a00ac5690a26005200bc5690046015c175800d000a002c03589df00b600fc0368233014d0046001802300ae002c21182eb136a15a4008805b1452270400b809104562b5414e807500f2096403881e70531005e2b4800d002b001405340118046015c005801f05d61084212804d043205c4013801b02e611ec03d4005802215a400a82050a960014034802300ae0bac006800f136a05ec18c8a3f1141005600180110046015c175807d0ad2003c2778013801600b402d4011805e008a007c8a70002015a002c023002e229c0118017115200140468071002a013403c8057023e004a002c05708fe000c0118569002e22a402b801900e6022c00e8005001e002c00889d90306079c4e7843b06321c5a00ec25d001611fc03140198ad2008c00b88a900ae14fc002800f003a006412e847f0fa5007601f825b052a1f4c514842300d9006600181e70ad2006402e824f04be298c04b4019807e012c03c8165096e010c117825e802f000c4da8989010200240158077021e011a009c00b03a5003e21a82cb00f10036009800d0aba024c24e83c300f1001e01b82648007015c000800f007e002c1778017000612c40228077003200e445a88ad116622e400388ba8033142c518801900a60c7c0124017895e008a007c017095e00740198029095a) (ReplayFast.packedGroup 2 0x1cc00280230ad2015c175800b001a015403a80a68033001c0118057001612bc037806b0025005e003856909ba2c9a00ac00500460d4418c81550e2d00460018077000a02340ad815303ce0d72003c023000a15a402b82eb00161094211800d002e0044004817f00e601dc02d8055002a01a436a8153011a)) (q (ReplayFast.packedGroup 1 0x1625880228007003c0018005004615a44da80070012015c1758485095e003423a803d005a004c03b806b030627040f380110029002600b80190012) (ReplayFast.packedGroup 0 0xae000400280031175)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16256 : (runProg 6 (evenMask 217) (s16256,get4 s16256 0) p16256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5737,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1378 91),Z2471,Z3754⟩,⟨⟨Z300,(R Z6885 u6 6),Z300,Z300⟩,(R u91 Z1596 91),(R u120 Z2791 120),Z4198⟩,⟨⟨Z712,(R Z7385 u54 54),Z712,Z712⟩,(R u37 Z1970 37),(R u57 (R u27 Z3014 27) 57),Z4728⟩,⟨⟨(R Z930 u86 86),Z7838,(R Z930 u86 86),(R Z930 u86 86)⟩,Z2325,Z3293,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6062 u6 6) u34 34) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1395 27),Z2574,Z3861⟩,⟨⟨(R u10 Z478 10),(R (R (R Z6936 u6 6) u34 34) u98 98),(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1657 u88 88),(R Z2858 u103 103),Z4378⟩,⟨⟨Z754,Z7467,Z754,Z754⟩,(R u121 Z2096 121),(R u121 Z3136 121),(R (R Z4765 u8 8) u72 72)⟩,⟨(R u91 Z982 91),Z2380,Z3385,Z5039⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z6557 u34 34) u54 54) u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1447,Z2644,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z7010 u6 6),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1851,(R u121 Z2930 121),Z4542⟩,⟨⟨Z776,(R (R (R Z7689 u30 30) u34 34) u98 98),Z776,Z776⟩,Z2214,Z3198,(R (R Z4794 u8 8) u72 72)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z2421,Z3512,Z5282⟩⟩,⟨⟨⟨Z182,(R Z6782 u30 30),Z182,Z182⟩,(R Z1548 u86 86),(R u120 Z2690 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z666,(R Z7087 u18 18),Z666,Z666⟩,(R u101 Z1899 101),(R u57 Z2952 57),Z4652⟩,⟨⟨Z819,(R (R Z7757 u34 34) u98 98),Z819,Z819⟩,(R u44 (R Z2248 u36 36) 44),Z3259,(R (R Z4857 u8 8) u72 72)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z2445,Z3647,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5753 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1382 91),(R Z2482 u108 108),Z3776⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6896 u6 6),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u24 Z1614 24),Z2817,Z4260⟩,⟨⟨(R Z719 u74 74),(R (R (R Z7434 u30 30) u34 34) u98 98),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u37 Z1974 37),(R u121 (R u91 Z3040 91) 121),(R (R Z4742 u8 8) u72 72)⟩,⟨(R Z934 u86 86),Z2345,(R u120 Z3307 120),(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z6130 u34 34) u98 98),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u27 Z1403 27),Z2594,Z3868⟩,⟨⟨(R u10 Z485 10),(R (R (R (R Z6982 u6 6) u30 30) u34 34) u98 98),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u101 (R u65 Z1703 65) 101),(R u120 Z2890 120),Z4416⟩,⟨⟨Z759,Z7482,Z759,Z759⟩,(R u121 Z2109 121),(R u121 Z3143 121),(R (R Z4776 u8 8) u72 72)⟩,⟨(R Z1013 u18 18),Z2389,Z3413,Z5113⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6590 u54 54),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1494 u85 85),Z2649,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z608,(R Z7014 u6 6),Z608,Z608⟩,(R (R Z1866 u98 98) u108 108),(R u121 Z2937 121),Z4550⟩,⟨⟨(R Z799 u8 8),(R (R (R (R Z7694 u30 30) u34 34) u54 54) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z2221 u108 108),Z3204,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨(R u24 Z1158 24),(R Z2430 u103 103),Z3564,(R Z5363 u36 36)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6792,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u27 Z1554 27),Z2697,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z671,(R (R (R Z7134 u34 34) u54 54) u98 98),Z671,Z671⟩,(R u101 Z1933 101),(R u121 Z2974 121),Z4666⟩,⟨⟨Z826,(R (R Z7764 u34 34) u98 98),Z826,Z826⟩,(R u37 Z2284 37),Z3264,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2449,Z3663,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1387 91),(R u57 Z2490 57),Z3823⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z6921 u6 6) u30 30),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1635,(R Z2831 u56 56),(R Z4276 u36 36)⟩,⟨⟨Z726,(R (R Z7447 u34 34) u98 98),Z726,Z726⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z3099 u108 108),(R (R Z4754 u8 8) u72 72)⟩,⟨(R u27 Z954 27),(R Z2355 u38 38),Z3339,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z6314,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u91 Z1424 91),Z2616,Z3876⟩,⟨⟨(R u91 Z548 91),(R (R (R Z6995 u6 6) u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1787 u36 36),(R u120 Z2899 120),Z4510⟩,⟨⟨Z766,(R (R (R Z7523 u18 18) u34 34) u98 98),Z766,Z766⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3155,(R (R Z4783 u8 8) u72 72)⟩,⟨Z1030,Z2404,Z3443,Z5164⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6721 u6 6) u34 34) u98 98),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1527,(R u120 Z2679 120),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),(R Z7025 u6 6),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u37 Z1879 37),(R u121 Z2942 121),(R Z4572 u36 36)⟩,⟨⟨Z804,(R (R Z7737 u34 34) u98 98),Z804,Z804⟩,(R u44 Z2229 44),Z3219,(R (R Z4840 u8 8) u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z2435,Z3579,(R Z5376 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6800 u18 18),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1566 27),(R u101 Z2729 101),Z4092⟩,⟨⟨(R u10 Z684 10),(R (R Z7297 u34 34) u98 98),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u101 Z1940 101),(R u121 Z2978 121),Z4676⟩,⟨⟨(R u65 Z859 65),Z7782,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z2307 101),Z3270,(R (R Z4869 u8 8) u72 72)⟩,⟨Z1307,(R u44 Z2453 44),Z3692,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5820,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1391 91),Z2537,Z3854⟩,⟨⟨(R u65 Z447 65),(R Z6927 u6 6),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1651,(R u120 Z2837 120),Z4296⟩,⟨⟨Z739,(R (R Z7452 u34 34) u98 98),Z739,Z739⟩,(R u120 Z2054 120),(R Z3103 u108 108),(R (R Z4759 u8 8) u72 72)⟩,⟨(R u91 Z971 91),Z2367,Z3355,Z5023⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6534 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1428 91),Z2632,Z3886⟩,⟨⟨(R u91 Z558 91),(R (R (R Z6999 u6 6) u34 34) u98 98),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1812 u103 103),(R u120 (R Z2910 u88 88) 120),Z4526⟩,⟨⟨Z772,(R (R (R (R Z7528 u18 18) u34 34) u54 54) u98 98),Z772,Z772⟩,(R u44 Z2175 44),(R (R Z3182 u30 30) u54 54),(R (R Z4790 u8 8) u72 72)⟩,⟨(R Z1038 u88 88),Z2414,Z3470,Z5177⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6727 u6 6),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1538,(R u120 Z2685 120),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z643 u5 5),(R (R Z7072 u34 34) u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 Z1890 101),(R u57 Z2948 57),Z4592⟩,⟨⟨Z810,(R (R (R Z7745 u34 34) u54 54) u98 98),Z810,Z810⟩,(R u44 Z2236 44),Z3247,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨(R Z1199 u88 88),(R u44 Z2440 44),Z3619,Z5383⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z6840 u34 34) u98 98),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u91 Z1586 91),(R Z2748 u85 85),Z4146⟩,⟨⟨Z705,(R (R Z7356 u34 34) u98 98),Z705,Z705⟩,(R u37 Z1960 37),(R u121 Z2982 121),Z4708⟩,⟨⟨Z918,Z7833,Z918,Z918⟩,(R u101 Z2316 101),Z3277,(R (R Z4877 u8 8) u72 72)⟩,⟨(R Z1354 u74 74),Z2464,Z3727,(R Z5710 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5750,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1379 91),Z2475,Z3755⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z6891 u6 6) u34 34) u98 98),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1597 91),(R u120 Z2793 120),Z4206⟩,⟨⟨Z713,Z7387,Z713,Z713⟩,(R u37 Z1971 37),(R u57 (R u27 Z3015 27) 57),Z4730⟩,⟨⟨(R Z931 u86 86),Z7839,(R Z931 u86 86),(R Z931 u86 86)⟩,Z2329,(R u120 Z3295 120),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z6064 u6 6) u34 34) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1396 27),Z2580,Z3862⟩,⟨⟨(R u10 Z480 10),(R Z6938 u6 6),(R u10 Z480 10),(R u10 Z480 10)⟩,(R Z1658 u88 88),(R u120 Z2886 120),Z4380⟩,⟨⟨Z755,Z7474,Z755,Z755⟩,(R u121 Z2100 121),(R u121 Z3137 121),(R (R Z4766 u8 8) u72 72)⟩,⟨Z989,Z2381,Z3386,Z5081⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6558 u34 34) u54 54) u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1470 u30 30),Z2645,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z7011 u6 6),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1854,(R u121 Z2931 121),Z4544⟩,⟨⟨Z777,(R (R (R Z7691 u30 30) u34 34) u98 98),Z777,Z777⟩,(R Z2217 u108 108),Z3200,(R (R Z4796 u8 8) u72 72)⟩,⟨Z1148,Z2424,Z3515,Z5292⟩⟩,⟨⟨⟨Z187,(R (R Z6783 u34 34) u98 98),Z187,Z187⟩,(R Z1550 u86 86),(R u120 Z2691 120),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z668,(R Z7122 u30 30),Z668,Z668⟩,(R u101 Z1901 101),(R u57 Z2953 57),Z4656⟩,⟨⟨Z822,(R (R (R Z7760 u34 34) u54 54) u98 98),Z822,Z822⟩,(R u44 (R Z2249 u36 36) 44),Z3260,(R (R Z4858 u8 8) u72 72)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R u44 Z2446 44),Z3649,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5774 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1383 91),(R Z2484 u108 108),Z3780⟩,⟨⟨(R Z326 u5 5),(R Z6897 u6 6),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u24 Z1623 24),(R Z2827 u56 56),Z4264⟩,⟨⟨(R Z722 u74 74),(R Z7440 u30 30),(R Z722 u74 74),(R Z722 u74 74)⟩,Z2011,(R u121 (R u91 Z3041 91) 121),(R (R Z4744 u8 8) u72 72)⟩,⟨(R Z935 u86 86),Z2348,(R u120 Z3308 120),(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6158 u54 54),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1421 91),Z2600,Z3873⟩,⟨⟨(R u91 Z541 91),(R (R Z6986 u6 6) u30 30),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2893 120),Z4418⟩,⟨⟨Z760,(R (R (R (R Z7512 u18 18) u30 30) u34 34) u98 98),Z760,Z760⟩,Z2112,(R u121 Z3144 121),(R (R Z4777 u8 8) u72 72)⟩,⟨Z1018,Z2392,Z3415,Z5141⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6688,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1495 u85 85),Z2651,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z7015 u6 6),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R Z1867 u98 98),(R u121 Z2939 121),Z4552⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7695 u30 30) u34 34) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u44 Z2224 44),Z3205,(R (R Z4817 u8 8) u72 72)⟩,⟨(R u21 Z1164 21),(R Z2432 u103 103),Z3568,Z5366⟩⟩,⟨⟨⟨Z191,(R (R Z6795 u18 18) u30 30),Z191,Z191⟩,(R u27 Z1559 27),Z2700,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),(R (R Z7135 u34 34) u98 98),(R u10 Z672 10),(R u10 Z672 10)⟩,(R u101 Z1934 101),(R u121 Z2975 121),Z4668⟩,⟨⟨(R Z827 u72 72),(R (R Z7765 u34 34) u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z2285 37),Z3265,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2450,Z3689,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5790,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1388 91),(R u121 Z2516 121),Z3824⟩,⟨⟨(R Z352 u103 103),(R (R (R Z6922 u6 6) u34 34) u98 98),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1642,Z2832,Z4280⟩,⟨⟨Z728,(R (R Z7448 u34 34) u98 98),Z728,Z728⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3100,(R (R Z4756 u8 8) u72 72)⟩,⟨(R u91 Z964 91),Z2359,Z3341,(R Z5012 u36 36)⟩⟩,⟨⟨⟨Z88,(R (R Z6358 u18 18) u30 30),Z88,Z88⟩,(R u91 Z1425 91),Z2623,Z3879⟩,⟨⟨(R u91 Z550 91),(R (R (R Z6996 u6 6) u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1788 u36 36),(R u120 Z2902 120),(R Z4516 u36 36)⟩,⟨⟨Z768,(R (R (R Z7525 u18 18) u34 34) u98 98),Z768,Z768⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3158,(R (R Z4786 u8 8) u72 72)⟩,⟨Z1031,Z2406,Z3445,Z5172⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6723 u6 6),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1529,(R u120 Z2680 120),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z7026 u6 6),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u37 Z1880 37),(R u121 Z2945 121),(R Z4580 u36 36)⟩,⟨⟨Z806,(R (R (R Z7738 u34 34) u54 54) u98 98),Z806,Z806⟩,(R u44 Z2230 44),Z3233,(R (R Z4842 u8 8) u72 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R u44 Z2436 44),Z3589,(R Z5377 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6805 u18 18),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1580 91),(R u101 Z2732 101),Z4096⟩,⟨⟨Z699,(R (R (R Z7310 u18 18) u34 34) u98 98),Z699,Z699⟩,(R u101 Z1941 101),(R u121 Z2979 121),Z4692⟩,⟨⟨(R u65 Z866 65),Z7803,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z2310 101),Z3271,(R (R Z4873 u8 8) u72 72)⟩,⟨(R (R Z1329 u18 18) u30 30),(R u44 Z2454 44),Z3694,(R Z5544 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5850,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1392 91),(R (R Z2563 u18 18) u54 54),Z3858⟩,⟨⟨(R u65 Z450 65),(R Z6928 u6 6),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1653 u88 88),(R u120 Z2839 120),Z4304⟩,⟨⟨Z751,Z7455,Z751,Z751⟩,(R (R Z2059 u72 72) u103 103),(R u57 Z3106 57),(R (R Z4760 u8 8) u72 72)⟩,⟨(R u91 Z973 91),Z2376,Z3359,Z5026⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6546 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1429 91),Z2639,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z560,(R (R (R Z7000 u6 6) u34 34) u98 98),Z560,Z560⟩,(R Z1813 u103 103),(R u120 (R Z2911 u88 88) 120),Z4528⟩,⟨⟨Z773,(R (R (R Z7529 u18 18) u34 34) u98 98),Z773,Z773⟩,(R u44 Z2179 44),(R (R Z3184 u30 30) u54 54),(R (R Z4791 u8 8) u72 72)⟩,⟨(R Z1040 u88 88),Z2415,Z3472,Z5191⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6729 u6 6),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1539,(R u120 Z2686 120),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z645,Z7076,Z645,Z645⟩,(R u101 Z1891 101),(R u57 Z2949 57),Z4596⟩,⟨⟨Z813,(R (R Z7747 u34 34) u98 98),Z813,Z813⟩,(R u44 Z2239 44),Z3251,(R (R Z4850 u8 8) u72 72)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R u44 Z2441 44),Z3620,Z5387⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z6842 u34 34) u98 98),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R u91 Z1590 91),(R u120 Z2780 120),Z4154⟩,⟨⟨Z706,(R (R (R Z7359 u34 34) u54 54) u98 98),Z706,Z706⟩,(R u37 Z1961 37),Z2998,Z4722⟩,⟨⟨Z923,Z7835,Z923,Z923⟩,(R u101 Z2317 101),Z3280,(R (R Z4880 u8 8) u72 72)⟩,⟨(R Z1356 u74 74),Z2465,Z3743,Z5732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5751,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1380 91),Z2476,Z3756⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z6893 u6 6),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1598 91),(R Z2804 u86 86),Z4250⟩,⟨⟨Z717,(R (R Z7400 u18 18) u30 30),Z717,Z717⟩,(R u37 Z1972 37),(R u121 (R u91 Z3029 91) 121),Z4732⟩,⟨(R Z932 u86 86),Z2341,(R u120 Z3299 120),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6072 u6 6),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1398 27),Z2585,Z3864⟩,⟨⟨(R u10 Z481 10),(R Z6940 u6 6),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u37 (R u1 Z1672 1) 37),(R u120 Z2887 120),(R Z4382 u36 36)⟩,⟨⟨Z757,Z7475,Z757,Z757⟩,(R u121 Z2102 121),(R u121 Z3138 121),(R (R Z4767 u8 8) u72 72)⟩,⟨(R u24 Z1007 24),Z2382,Z3388,Z5108⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6559 u34 34) u54 54) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1476,Z2646,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R Z7012 u6 6),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1863,(R u121 Z2933 121),Z4546⟩,⟨⟨Z787,(R (R (R Z7692 u30 30) u34 34) u98 98),Z787,Z787⟩,(R Z2219 u108 108),Z3201,(R (R Z4797 u8 8) u72 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z2427,Z3545,Z5354⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6787,(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1551 u86 86),(R u120 Z2692 120),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z669,(R (R Z7131 u34 34) u98 98),Z669,Z669⟩,(R u101 Z1903 101),(R u57 Z2954 57),Z4662⟩,⟨⟨(R Z824 u72 72),(R (R Z7761 u34 34) u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,Z2276,Z3262,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u44 Z2447 44),Z3651,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5776 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1384 91),Z2485,Z3786⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z6900 u6 6),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u24 Z1626 24),(R Z2829 u56 56),Z4270⟩,⟨⟨(R Z723 u74 74),(R (R Z7444 u34 34) u98 98),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u44 Z3069 44),(R (R Z4751 u8 8) u72 72)⟩,⟨(R u27 Z941 27),(R Z2351 u38 38),(R u120 Z3310 120),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6254 u34 34) u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1422 91),Z2606,Z3874⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6992 u6 6) u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1765,(R u120 Z2896 120),Z4442⟩,⟨⟨Z764,(R (R Z7516 u18 18) u30 30),Z764,Z764⟩,(R u44 (R u10 Z2130 10) 44),(R u121 Z3149 121),(R (R Z4781 u8 8) u72 72)⟩,⟨Z1025,Z2401,Z3420,Z5145⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6715 u6 6),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1498 u85 85),Z2656,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z7022 u6 6),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z2940 121),(R Z4556 u36 36)⟩,⟨⟨(R Z802 u8 8),(R (R (R Z7696 u30 30) u34 34) u98 98),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u44 Z2226 44),Z3207,(R (R Z4819 u8 8) u72 72)⟩,⟨Z1193,(R Z2433 u103 103),Z3570,Z5370⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z6796 u18 18) u34 34) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u27 Z1560 27),(R u37 (R u21 Z2716 21) 37),Z4060⟩,⟨⟨Z675,Z7158,Z675,Z675⟩,(R u101 Z1935 101),(R u121 Z2976 121),Z4670⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7766 u34 34) u54 54) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z2291 37),Z3267,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2451,Z3690,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5793,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1389 91),(R u121 Z2525 121),Z3825⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z6924 u6 6),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1644,(R u120 Z2834 120),Z4286⟩,⟨⟨Z732,(R (R Z7449 u34 34) u98 98),Z732,Z732⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z3101 u108 108),(R (R Z4757 u8 8) u72 72)⟩,⟨(R u91 Z967 91),Z2365,Z3351,Z5021⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6362 u18 18) u34 34) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1426 91),Z2626,Z3881⟩,⟨⟨(R u91 Z554 91),(R (R (R Z6997 u6 6) u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1799,(R u120 (R Z2908 u88 88) 120),Z4520⟩,⟨⟨Z770,(R (R (R Z7526 u18 18) u34 34) u98 98),Z770,Z770⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z3180 u30 30) u54 54),(R (R Z4788 u8 8) u72 72)⟩,⟨Z1035,Z2407,Z3446,Z5175⟩⟩,⟨⟨⟨Z141,(R Z6725 u6 6),Z141,Z141⟩,Z1530,Z2683,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z621,(R Z7027 u6 6),Z621,Z621⟩,(R u37 Z1885 37),Z2946,(R Z4584 u36 36)⟩,⟨⟨Z807,(R (R Z7742 u34 34) u98 98),Z807,Z807⟩,(R u44 Z2233 44),Z3236,(R (R Z4846 u8 8) u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2437,Z3596,(R Z5379 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z6829 u30 30) u34 34) u98 98),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1584 91),(R u101 Z2734 101),Z4112⟩,⟨⟨Z700,(R (R (R Z7343 u30 30) u34 34) u98 98),Z700,Z700⟩,(R Z1957 u98 98),(R u121 Z2980 121),Z4700⟩,⟨⟨Z911,Z7807,Z911,Z911⟩,(R u101 Z2311 101),Z3274,(R (R Z4874 u8 8) u72 72)⟩,⟨Z1344,Z2455,Z3696,Z5552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5851,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1393 91),(R (R (R Z2564 u18 18) u34 34) u54 54),Z3859⟩,⟨⟨(R Z455 u74 74),(R Z6931 u6 6),(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1654 u88 88),(R u120 Z2841 120),Z4308⟩,⟨⟨Z752,Z7462,Z752,Z752⟩,(R u57 Z2076 57),(R u57 Z3112 57),(R (R Z4761 u8 8) u72 72)⟩,⟨(R u91 Z977 91),Z2378,Z3382,Z5029⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6554 u34 34) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1430 91),Z2641,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7001 u6 6),Z565,Z565⟩,(R Z1814 u103 103),(R u57 Z2915 57),Z4532⟩,⟨⟨Z774,(R (R (R Z7530 u18 18) u34 34) u98 98),Z774,Z774⟩,Z2196,Z3192,(R (R Z4792 u8 8) u72 72)⟩,⟨(R Z1041 u88 88),Z2418,Z3475,Z5199⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6730 u6 6),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1545,Z2687,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z647,Z7078,Z647,Z647⟩,(R u101 Z1893 101),(R u57 Z2950 57),Z4624⟩,⟨⟨Z815,(R (R Z7755 u34 34) u98 98),Z815,Z815⟩,(R u44 Z2242 44),Z3257,(R (R Z4852 u8 8) u72 72)⟩,⟨(R u24 (R u22 Z1203 22) 24),Z2443,Z3642,Z5390⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),(R (R (R Z6845 u34 34) u54 54) u98 98),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,(R u91 Z1591 91),(R u120 Z2781 120),Z4162⟩,⟨⟨Z707,(R (R Z7361 u34 34) u98 98),Z707,Z707⟩,(R u37 Z1962 37),(R u57 (R u27 Z3003 27) 57),Z4724⟩,⟨⟨Z924,Z7836,Z924,Z924⟩,(R u101 Z2320 101),Z3283,(R (R Z4882 u8 8) u72 72)⟩,⟨(R Z1357 u74 74),Z2469,Z3749,Z5735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5752,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1381 91),Z2477,Z3775⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6895 u6 6),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1606,Z2806,Z4258⟩,⟨⟨(R Z718 u74 74),(R (R (R Z7401 u18 18) u34 34) u98 98),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u37 Z1973 37),(R u121 (R u91 Z3038 91) 121),(R (R Z4737 u8 8) u72 72)⟩,⟨Z933,Z2342,(R u120 Z3305 120),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6110,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u27 Z1401 27),(R Z2591 u98 98),Z3866⟩,⟨⟨(R u10 Z482 10),(R (R (R (R Z6949 u6 6) u18 18) u34 34) u98 98),(R u10 Z482 10),(R u10 Z482 10)⟩,(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120),Z4412⟩,⟨⟨Z758,Z7478,Z758,Z758⟩,(R u121 Z2106 121),(R u121 Z3142 121),(R (R Z4775 u8 8) u72 72)⟩,⟨(R u24 Z1008 24),Z2388,Z3390,Z5112⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z6560 u34 34) u54 54) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1477,Z2647,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z596,(R (R Z7013 u6 6) u54 54),Z596,Z596⟩,(R (R Z1865 u98 98) u108 108),(R u121 Z2935 121),Z4548⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7693 u30 30) u34 34) u98 98),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2220 u108 108),Z3202,(R (R Z4798 u8 8) u72 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z2429 u103 103),Z3550,Z5356⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6789,(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1552 u86 86),Z2693,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z670,(R (R Z7133 u34 34) u98 98),Z670,Z670⟩,(R (R u101 Z1904 101) u103 103),(R u121 Z2973 121),Z4664⟩,⟨⟨(R Z825 u72 72),(R (R (R Z7763 u34 34) u54 54) u98 98),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z2278 37),Z3263,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u44 Z2448 44),Z3661,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5780 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1385 91),(R Z2487 u108 108),Z3818⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6917 u6 6),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R Z1629 u30 30),(R Z2830 u56 56),Z4272⟩,⟨⟨Z724,(R (R Z7445 u34 34) u98 98),Z724,Z724⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3074,(R (R Z4752 u8 8) u72 72)⟩,⟨(R u27 Z945 27),(R Z2353 u38 38),Z3313,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6276,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1423 91),Z2613,Z3875⟩,⟨⟨(R u91 Z546 91),(R (R (R Z6993 u6 6) u34 34) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1786 u36 36),(R u120 Z2897 120),Z4444⟩,⟨⟨Z765,(R (R (R Z7522 u18 18) u34 34) u98 98),Z765,Z765⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3150 121),(R (R Z4782 u8 8) u72 72)⟩,⟨Z1029,Z2403,Z3441,Z5147⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6720 u6 6) u30 30),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1499 u85 85),Z2662,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z7024 u6 6) u54 54),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R (R Z1870 u98 98) u108 108),(R u121 Z2941 121),(R Z4560 u36 36)⟩,⟨⟨(R Z803 u8 8),(R (R Z7735 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u44 Z2227 44),Z3211,(R (R Z4833 u8 8) u72 72)⟩,⟨Z1194,(R Z2434 u103 103),Z3572,Z5372⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6798 u18 18),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u27 Z1565 27),(R u37 (R u21 Z2720 21) 37),Z4088⟩,⟨⟨(R u10 Z678 10),Z7159,(R u10 Z678 10),(R u10 Z678 10)⟩,(R u101 Z1939 101),(R u121 Z2977 121),Z4672⟩,⟨⟨(R Z829 u72 72),(R (R (R Z7767 u34 34) u54 54) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z2304 101),Z3268,(R (R Z4868 u8 8) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u44 Z2452 44),Z3691,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5799,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1390 91),(R u121 Z2529 121),Z3830⟩,⟨⟨(R u65 Z443 65),(R Z6926 u6 6),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1648,(R u120 Z2836 120),Z4288⟩,⟨⟨Z733,(R (R (R Z7450 u34 34) u54 54) u98 98),Z733,Z733⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z3102 u108 108),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨(R u91 Z970 91),Z2366,Z3353,Z5022⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6364 u18 18) u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1427 91),Z2630,Z3882⟩,⟨⟨(R u91 Z557 91),(R (R (R (R Z6998 u6 6) u34 34) u54 54) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1811,(R u120 (R Z2909 u88 88) 120),Z4524⟩,⟨⟨Z771,(R (R (R Z7527 u18 18) u34 34) u98 98),Z771,Z771⟩,Z2170,(R Z3181 u30 30),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨(R Z1037 u88 88),Z2412,Z3469,Z5176⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6726 u6 6),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1532,(R u120 Z2684 120),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R Z640 u5 5),(R Z7029 u6 6),(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z2947 57),(R Z4588 u36 36)⟩,⟨⟨Z809,(R (R Z7744 u34 34) u98 98),Z809,Z809⟩,(R u44 Z2235 44),Z3245,(R (R Z4847 u8 8) u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z2438,Z3613,Z5382⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z6833 u30 30),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R u91 Z1585 91),(R u101 Z2740 101),Z4126⟩,⟨⟨Z701,(R (R Z7354 u34 34) u98 98),Z701,Z701⟩,(R u37 Z1959 37),(R u121 Z2981 121),Z4704⟩,⟨⟨Z913,Z7811,Z913,Z913⟩,(R u101 Z2313 101),Z3276,(R (R Z4876 u8 8) u72 72)⟩,⟨Z1351,Z2463,Z3724,Z5677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5852,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1394,(R (R (R Z2567 u18 18) u34 34) u54 54),Z3860⟩,⟨⟨(R u10 Z475 10),(R (R Z6935 u6 6) u30 30),(R u10 Z475 10),(R u10 Z475 10)⟩,(R Z1656 u88 88),Z2845,Z4312⟩,⟨⟨Z753,Z7463,Z753,Z753⟩,(R u121 Z2093 121),(R u121 Z3132 121),(R (R Z4762 u8 8) u72 72)⟩,⟨(R u91 Z980 91),Z2379,Z3384,Z5033⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6556 u34 34) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1446,Z2642,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),(R Z7008 u6 6),(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1817 u103 103),(R u57 Z2923 57),Z4536⟩,⟨⟨Z775,(R (R (R Z7688 u30 30) u34 34) u98 98),Z775,Z775⟩,Z2207,Z3193,(R (R Z4793 u8 8) u72 72)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z2420,Z3509,Z5201⟩⟩,⟨⟨⟨Z176,(R Z6779 u18 18),Z176,Z176⟩,(R Z1547 u86 86),Z2688,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z665,(R (R (R Z7085 u18 18) u34 34) u98 98),Z665,Z665⟩,(R u101 Z1898 101),(R u57 Z2951 57),Z4640⟩,⟨⟨Z816,(R (R (R Z7756 u34 34) u54 54) u98 98),Z816,Z816⟩,(R u44 (R Z2245 u36 36) 44),Z3258,(R (R Z4856 u8 8) u72 72)⟩,⟨(R u24 Z1206 24),Z2444,Z3645,Z5394⟩⟩,⟨⟨⟨(R Z298 u86 86),Z6870,(R Z298 u86 86),(R Z298 u86 86)⟩,(R u91 Z1592 91),(R u120 Z2790 120),Z4178⟩,⟨⟨Z711,Z7384,Z711,Z711⟩,(R u37 Z1969 37),(R u57 (R u27 Z3012 27) 57),Z4726⟩,⟨⟨Z929,(R Z7837 u54 54),Z929,Z929⟩,(R u101 Z2322 101),(R u120 Z3292 120),(R (R Z4883 u8 8) u72 72)⟩,⟨(R u27 Z1377 27),Z2470,Z3750,Z5736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16256 ok16256)
