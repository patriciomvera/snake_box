import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s17794 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964048269376) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 90170691190816) (lf 11745419399) (lf 11745419399)) (lf 14967038163) (lf 3408183)) (node (node (lf 7527046286980775231620) (lf 806232303356608520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 6936804533563976614036) (lf 64328745918501) (lf 3424633)) (node (node (lf 88520954912905) (lf 107764152565808) (lf 88520954912905) (lf 88520954912905)) (lf 103916399599773) (lf 16980582645) (lf 1035935127954047016)) (node (node (lf 105014166282383) (lf 87970325725196) (lf 105014166282383) (lf 105014166282383)) (lf 5436416069) (lf 3162371) (lf 1144037463741677664))) (node (node (node (lf 9463472261) (lf 9297861658262689251352) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 90167201890340) (lf 12416524453) (lf 12416524453)) (lf 16711950489) (lf 3227975)) (node (node (lf 14161191059) (lf 98415686320140) (lf 14161191059) (lf 14161191059)) (lf 2023575) (lf 1892581) (lf 13087522846)) (node (node (lf 10404369013426501148690) (lf 1466448) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341791) (lf 2023655) (lf 1035935128356700206)) (node (node (lf 10625756950164884652056) (lf 122055186694156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1679499) (lf 3178765) (lf 102265050841116))) (node (node (node (lf 9597689991) (lf 9371783744745506291740) (lf 9597689991) (lf 9597689991)) (node (lf 4228259887) (lf 12617121852) (lf 4228259887) (lf 4228259887)) (lf 14698569883) (lf 3424599)) (node (node (lf 117108525670547) (lf 9529876494) (lf 117108525670547) (lf 117108525670547)) (lf 12953526441) (lf 1007723) (lf 17047249022)) (node (node (lf 33537319477269) (lf 76974940848136) (lf 33537319477269) (lf 33537319477269)) (lf 35738221944865) (lf 17114816731) (lf 1144021520219095098)) (node (node (lf 303139) (lf 7231817312605183361044) (lf 303139) (lf 303139)) (lf 6375989263) (lf 3162395) (lf 138549069316126))) (node (node (node (lf 900803497552822404) (lf 954857689606422558) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 417827) (lf 14899052638) (lf 417827) (lf 417827)) (lf 9371954918370892693662) (lf 3539303)) (node (node (lf 10671546503) (lf 98416626335770) (lf 10671546503) (lf 10671546503)) (lf 1126004372998078618) (lf 2023635) (lf 1008913529384468508)) (node (node (lf 846763051944411276) (lf 999873890375827464) (lf 846763051944411276) (lf 846763051944411276)) (lf 55531042054213) (lf 14093889002893308837950) (lf 1135017070347386952)) (node (node (lf 125906229469349) (lf 9933160468) (lf 125906229469349) (lf 125906229469349)) (lf 8043744303020015894674) (lf 3457321) (lf 16912842876)))) (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 107762877497376) (lf 22542605918217) (lf 22542605918217)) (lf 16711868629) (lf 3440955)) (node (node (lf 1216014783430647814) (lf 98415418146824) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 9002857884217955877012) (lf 15369789637) (lf 3187075)) (node (node (lf 10268876937) (lf 974896) (lf 10268876937) (lf 10268876937)) (lf 106115557073053) (lf 16980549861) (lf 109964250415176)) (node (node (lf 105014032031887) (lf 90169349013516) (lf 105014032031887) (lf 105014032031887)) (lf 1646789) (lf 3293443) (lf 1144039662764933220))) (node (node (node (lf 10000375941) (lf 9297870667660967264284) (lf 10000375941) (lf 10000375941)) (node (lf 3959808035) (lf 11006902308) (lf 3959808035) (lf 3959808035)) (lf 1117015867253129368) (lf 3260747)) (node (node (lf 1220629) (lf 76971183071244) (lf 1220629) (lf 1220629)) (lf 3825639449) (lf 1892521) (lf 13087703092)) (node (node (lf 8043492070650799079562) (lf 16576774224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953575611) (lf 13872528070710259515448) (lf 954870335466537012)) (node (node (lf 88521357631641) (lf 84671925010446) (lf 88521357631641) (lf 88521357631641)) (lf 1925315) (lf 3293453) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 9150539909450900865052) (lf 11208351879) (lf 11208351879)) (node (lf 4228243471) (lf 13153992772) (lf 4228243471) (lf 4228243471)) (lf 53332690001951) (lf 3490139)) (node (node (lf 6641530511650192507012) (lf 98415821029390) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9150449853405299277976) (lf 200119438647402) (lf 900827138058944536)) (node (node (lf 88521223397525) (lf 693629114774667272) (lf 88521223397525) (lf 88521223397525)) (lf 106115691421857) (lf 2072701) (lf 1008913531800387648)) (node (node (lf 15235063971) (lf 720657309608706068) (lf 15235063971) (lf 15235063971)) (lf 1513262256791076936) (lf 3326235) (lf 117659019165736))) (node (node (node (lf 900812294652502148) (lf 1135012670757371968) (lf 900812294652502148) (lf 900812294652502148)) (lf 1466531) (lf 53332689952801) (lf 3260781)) (node (node (lf 1253401) (lf 98417028759584) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 9224480056518695862450) (lf 878300893987373086)) (node (node (lf 52229017165851) (lf 9127690248) (lf 52229017165851) (lf 52229017165851)) (lf 125908377247941) (lf 1148555360443547838) (lf 1035944475614822484)) (node (node (lf 8412526040113757855906) (lf 90170288537626) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1531287650685304852) (lf 3309867) (lf 105564793733166)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 122056528871456) (lf 31339370061833) (lf 31339370061833)) (lf 15101255833) (lf 3547567)) (node (node (lf 927837190347636870) (lf 9127780360) (lf 927837190347636870) (lf 927837190347636870)) (lf 1515671) (lf 16443547813) (lf 3416479)) (node (node (lf 12416393353) (lf 107764152664132) (lf 12416393353) (lf 12416393353)) (lf 139100905971885) (lf 16443416757) (lf 125357413204068)) (node (node (lf 7010483411371519295630) (lf 9395634188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 745551) (lf 3547567) (lf 1144050657881211000))) (node (node (node (lf 13221666949) (lf 783720903631814684) (lf 13221666949) (lf 13221666949)) (node (lf 163834346553378) (lf 107759387836464) (lf 163834346553378) (lf 163834346553378)) (lf 8255168603) (lf 3211601)) (node (node (lf 46731190542357) (lf 9395658764) (lf 46731190542357) (lf 46731190542357)) (lf 8120705081) (lf 16711983273) (lf 14228676692)) (node (node (lf 1286173) (lf 14899142750) (lf 1286173) (lf 1286173)) (lf 12819325087) (lf 2039993) (lf 1116999922052169780)) (node (node (lf 106113677893785) (lf 9529851918) (lf 106113677893785) (lf 106113677893785)) (lf 13758931085) (lf 3244303) (lf 139648446742556))) (node (node (node (lf 1188972293469052934) (lf 9150593952646429409308) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416622121) (lf 13154385988) (lf 35737416622121) (lf 35737416622121)) (lf 69825364418591) (lf 3514795)) (node (node (lf 1677910035) (lf 81371847065620) (lf 1677910035) (lf 1677910035)) (lf 8254890043) (lf 1144042963649282222) (lf 1116999920173121560)) (node (node (lf 103914386186389) (lf 738665111048454152) (lf 103914386186389) (lf 103914386186389)) (lf 869299194305118368) (lf 16980590836) (lf 1135014321366990912)) (node (node (lf 55528894308389) (lf 9932505108) (lf 55528894308389) (lf 55528894308389)) (lf 184724396580936) (lf 3277089) (lf 12483657786))) (node (node (node (lf 1155085) (lf 1144050656337707128) (lf 1155085) (lf 1155085)) (lf 93091568025198314593337380) (lf 15101321377) (lf 3359091)) (node (node (lf 31338296188949) (lf 10738393120) (lf 31338296188949) (lf 31338296188949)) (lf 68723839311901) (lf 8121131093) (lf 107213927809064)) (node (node (lf 52228882915343) (lf 7231790286609372577804) (lf 52228882915343) (lf 52228882915343)) (lf 8412670172895966150788) (lf 70927023808609) (lf 1008923977362178134)) (node (node (lf 8412526040113757855876) (lf 10335420442) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16443416773) (lf 3244337) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 999889283538354212) (lf 92919941079177) (lf 92919941079177)) (lf 15101239449) (lf 3293509)) (node (node (lf 1812111379) (lf 738667308125552652) (lf 1812111379) (lf 1812111379)) (lf 1564839) (lf 1892455) (lf 3441023)) (node (node (lf 50031738707987) (lf 16577495108) (lf 50031738707987) (lf 50031738707987)) (lf 9298023808194401697948) (lf 974951) (lf 900827139535339566)) (node (node (lf 35736342749209) (lf 9395896332) (lf 35736342749209) (lf 35736342749209)) (lf 1695949) (lf 3227913) (lf 11543969816))) (node (node (node (lf 73735) (lf 1144008873822109724) (lf 73735) (lf 73735)) (node (lf 12617883788) (lf 884784) (lf 12617883788) (lf 12617883788)) (lf 12765696389844703002650) (lf 3375445)) (node (node (lf 10182981046451145187346) (lf 806234502782550030) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12953526453) (lf 1117019166727536808) (lf 15302418532)) (node (node (lf 15944730714125) (lf 6051162634893771505672) (lf 15944730714125) (lf 15944730714125)) (lf 1581121) (lf 8389615675) (lf 900827140340645946)) (node (node (lf 1008894837821505688) (lf 9530114062) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6376005711) (lf 3227925) (lf 102265185058846))) (node (node (node (lf 92919001325703) (lf 9371972895929856196636) (lf 92919001325703) (lf 92919001325703)) (node (lf 167130062790696) (lf 1048656) (lf 167130062790696) (lf 167130062790696)) (lf 9371954918371161194702) (lf 3408231)) (node (node (lf 5838725143) (lf 806234503587856410) (lf 5838725143) (lf 5838725143)) (lf 105016045559963) (lf 2056437) (lf 107213927710748)) (node (node (lf 103914654638221) (lf 103363220307976) (lf 103914654638221) (lf 103914654638221)) (lf 1614019) (lf 139105000128700) (lf 1008916280780783688)) (node (node (lf 1315106070263562277) (lf 999880487445594132) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 6107619411) (lf 3227941) (lf 14362706006))) (node (node (node (lf 17985404941) (lf 806221308240166920) (lf 17985404941) (lf 17985404941)) (lf 101716973625493) (lf 1876069) (lf 3539315)) (node (node (lf 84122774184073) (lf 98417297195044) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187765) (lf 8389566517) (lf 954870334661230632)) (node (node (lf 105014166282395) (lf 84671790792716) (lf 105014166282395) (lf 105014166282395)) (lf 1468220762757857286) (lf 70926889590849) (lf 1026943873429831776)) (node (node (lf 6912598055) (lf 122056126218266) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 3473717) (lf 126456320278586))))) (node (node (node (node (node (lf 286727) (lf 123158187999296) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 738678307067035680) (lf 15503515783) (lf 15503515783)) (lf 14967038103) (lf 3424567)) (node (node (lf 1171471) (lf 806234502379896840) (lf 1171471) (lf 1171471)) (lf 9002857885867424759972) (lf 59930162274341) (lf 3449251)) (node (node (lf 101715631349909) (lf 12013142064) (lf 101715631349909) (lf 101715631349909)) (lf 106115557138605) (lf 16712114405) (lf 107214062059566)) (node (node (lf 122606352326799) (lf 738667307924226060) (lf 122606352326799) (lf 122606352326799)) (lf 4899512329) (lf 3195139) (lf 1035953271707844708))) (node (node (node (lf 10000343173) (lf 7895918118056491204636) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 90168544067620) (lf 11342749833) (lf 11342749833)) (lf 16711753881) (lf 3162443)) (node (node (lf 10403111059) (lf 76973800292364) (lf 10403111059) (lf 10403111059)) (lf 9076653869361316282518) (lf 15504023753) (lf 13087604776)) (node (node (lf 87421711769747) (lf 974928) (lf 87421711769747) (lf 87421711769747)) (lf 8523341883) (lf 2023639) (lf 1144021519413788718)) (node (node (lf 10625756967207516225564) (lf 9396125708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695939) (lf 3195149) (lf 105563585773596))) (node (node (node (lf 10134560903) (lf 9298059818845317169180) (lf 10134560903) (lf 10134560903)) (node (lf 3288719375) (lf 122058407919676) (lf 3288719375) (lf 3288719375)) (lf 16846119067) (lf 3473751)) (node (node (lf 99516339658901) (lf 12013649934) (lf 99516339658901) (lf 99516339658901)) (lf 12953526425) (lf 1925347) (lf 878287699444989976)) (node (node (lf 33537319477261) (lf 78074452492296) (lf 33537319477261) (lf 33537319477261)) (lf 70922862567473) (lf 17114816699) (lf 900827140743299136)) (node (node (lf 319523) (lf 693635711844433940) (lf 319523) (lf 319523)) (lf 1827023) (lf 3195163) (lf 139648580960286))) (node (node (node (lf 900812293645844612) (lf 8265042151815214858270) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 417811) (lf 14899216478) (lf 417811) (lf 417811)) (lf 9371950412022486253726) (lf 3178861)) (node (node (lf 14429708439) (lf 806234503990509600) (lf 14429708439) (lf 14429708439)) (lf 1548349) (lf 2056403) (lf 1116999920441557020)) (node (node (lf 846764701413179532) (lf 74774039101448) (lf 846764701413179532) (lf 846764701413179532)) (lf 178126521434181) (lf 17114816735) (lf 1144024269602144328)) (node (node (lf 125906229502117) (lf 720660608143589402) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 3522857) (lf 17047060606)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 10738073632) (lf 26940786663433) (lf 26940786663433)) (lf 14430150809) (lf 3522875)) (node (node (lf 1216014783430770703) (lf 135798813491208) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 93696104730989123072213014) (lf 15369789605) (lf 3219847)) (node (node (lf 101715631349897) (lf 2023472) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472877) (lf 16980549845) (lf 116561320181844)) (node (node (lf 122606218076303) (lf 738667313292935180) (lf 122606218076303) (lf 122606218076303)) (lf 13490495625) (lf 3318163) (lf 1135033563021803622))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 163831125229602) (lf 12616958000) (lf 163831125229602) (lf 163831125229602)) (lf 1117015867118911640) (lf 3293515)) (node (node (lf 29138736029715) (lf 98415686582284) (lf 29138736029715) (lf 29138736029715)) (lf 8120639541) (lf 2040037) (lf 13087752250)) (node (node (lf 8043618172539944263818) (lf 12013535312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953575599) (lf 1693419988264583224) (lf 963877534721294388)) (node (node (lf 106113677910173) (lf 87970459942926) (lf 106113677910173) (lf 106113677910173)) (lf 1925339) (lf 3326221) (lf 125354795368476))) (node (node (node (lf 747680011046158471) (lf 8265105201110486532124) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11745419407) (lf 107759387934788) (lf 11745419407) (lf 11745419407)) (lf 69825498701855) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 806234503185203220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 2089191) (lf 954870333587488792)) (node (node (lf 88521223397517) (lf 84671522357256) (lf 88521223397517) (lf 88521223397517)) (lf 106115557171361) (lf 70926889558125) (lf 1026927930309902400)) (node (node (lf 1017911383462019235) (lf 87970862596116) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1513262256791076936) (lf 3490077) (lf 123156577386536))) (node (node (node (lf 1155211) (lf 963886880033259604) (lf 1155211) (lf 1155211)) (lf 1466515) (lf 70925010329633) (lf 3309933)) (node (node (lf 13745439023113) (lf 87968916832288) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860061) (lf 2007157) (lf 878307491057238046)) (node (node (lf 18144022421519) (lf 9127854088) (lf 18144022421519) (lf 18144022421519)) (lf 7822338331541218279556) (lf 70927023841401) (lf 1117009268907638868)) (node (node (lf 8412490009117514285188) (lf 10335158298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1531287650685190164) (lf 3326251) (lf 123156980039726)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 10738303008) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14430052505) (lf 3178821)) (node (node (lf 927837191354310794) (lf 16577003528) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564851) (lf 15369543845) (lf 3441021)) (node (node (lf 6789122479188201341064) (lf 13153894451) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100905971869) (lf 9298276040562678857908) (lf 126456924831846)) (node (node (lf 8191210140627843072142) (lf 7231970430594467725324) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 876623) (lf 3383707) (lf 1144052856904466556))) (node (node (node (lf 13221798021) (lf 810742501396086812) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 655408) (lf 103915460010125) (lf 103915460010125)) (lf 6376087579) (lf 3244369)) (node (node (lf 46732801155093) (lf 12013633548) (lf 46732801155093) (lf 46732801155093)) (lf 3825541145) (lf 2040009) (lf 14362894422)) (node (node (lf 18143888236565) (lf 1466476) (lf 18143888236565) (lf 18143888236565)) (lf 17114325179) (lf 2056315) (lf 1135014320561684532)) (node (node (lf 123708011454621) (lf 103363622961166) (lf 123708011454621) (lf 123708011454621)) (lf 13758922892) (lf 3293455) (lf 92369580261406))) (node (node (node (lf 1188989885655097350) (lf 9298167905236374257692) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1369129474381430824) (lf 999906878006476868) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 140202833862871) (lf 3375461)) (node (node (lf 2080579607) (lf 12013699092) (lf 2080579607) (lf 2080579607)) (lf 4228341787) (lf 1007699) (lf 1135014318682636312)) (node (node (lf 103914386186381) (lf 90169080578056) (lf 103914386186381) (lf 103914386186381)) (lf 106115624304800) (lf 139105000128700) (lf 1144021520621748288)) (node (node (lf 1315079681179164706) (lf 103364025614356) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 5839167571) (lf 3326241) (lf 12886310976))) (node (node (node (lf 17985404941) (lf 8412724213885960978504) (lf 17985404941) (lf 17985404941)) (lf 93091568025198314593337364) (lf 15101313184) (lf 3391859)) (node (node (lf 31338296188937) (lf 16577200160) (lf 31338296188937) (lf 31338296188937)) (lf 68723570810909) (lf 8121131061) (lf 878297596123529256)) (node (node (lf 52228882882575) (lf 81373255860236) (lf 52228882882575) (lf 52228882882575)) (lf 6912925769) (lf 70927023808577) (lf 1026938375871692886)) (node (node (lf 1368103) (lf 999883785980477466) (lf 1368103) (lf 1368103)) (lf 14295802005) (lf 3309873) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 882795692287361060) (lf 11342766245) (lf 11342766245)) (lf 16711852185) (lf 3342661)) (node (node (lf 5570207763) (lf 806234502648332300) (lf 5570207763) (lf 5570207763)) (lf 1564823) (lf 1612353544697692198) (lf 3309953)) (node (node (lf 10404368998033204142098) (lf 999906881429028932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298010295745849426076) (lf 974935) (lf 954870335063883822)) (node (node (lf 53328528793625) (lf 999876089399083020) (lf 53328528793625) (lf 53328528793625)) (lf 1679555) (lf 3260681) (lf 86871887822876))) (node (node (node (lf 1543626759) (lf 8264979100320919928860) (lf 1543626759) (lf 1543626759)) (node (lf 103365704188044) (lf 1048624) (lf 103365704188044) (lf 103365704188044)) (lf 14967070931) (lf 3391829)) (node (node (lf 10182981059645284720658) (lf 846775145766289422) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416622761) (lf 8255283307) (lf 15436636262)) (node (node (lf 33537051025429) (lf 630578717843881992) (lf 33537051025429) (lf 33537051025429)) (lf 35738356260913) (lf 8523833403) (lf 954870335869190202)) (node (node (lf 8265006124671624773784) (lf 122055320911886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 5436465167) (lf 3375385) (lf 117658348077086))) (node (node (node (lf 92919001325701) (lf 9298275991627431346204) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 122053039210576) (lf 1466419) (lf 1466419)) (lf 8265145767599913156766) (lf 3424615)) (node (node (lf 10671562903) (lf 882803943590625306) (lf 10671562903) (lf 10671562903)) (lf 138001394393243) (lf 2007251) (lf 878300893853155356)) (node (node (lf 103914386137229) (lf 107761266884616) (lf 103914386137229) (lf 103914386137229)) (lf 1728707) (lf 16980541628) (lf 1026930679290298440)) (node (node (lf 99517413499043) (lf 81372451045396) (lf 99517413499043) (lf 99517413499043)) (lf 6107586579) (lf 3309861) (lf 15033794656))) (node (node (node (lf 774704907278172292) (lf 806222407751811080) (lf 774704907278172292) (lf 774704907278172292)) (lf 103915996881045) (lf 59930162520133) (lf 3252619)) (node (node (lf 10268893333) (lf 135800692539428) (lf 10268893333) (lf 10268893333)) (lf 106115557187757) (lf 7852564565) (lf 963877533915988008)) (node (node (lf 122606352326811) (lf 6051252709085342334988) (lf 122606352326811) (lf 122606352326811)) (lf 1468229558850879494) (lf 70926889394241) (lf 1035951072684589152)) (node (node (lf 11745435815) (lf 10335649818) (lf 11745435815) (lf 11745435815)) (lf 6376054867) (lf 3506485) (lf 136351925076026))))) (node (node (node (node (node (lf 286739) (lf 136352327729216) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 87966299324448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553951382) (lf 3522871)) (node (node (lf 1215997190170861574) (lf 846775145363636232) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 9002857885867424759956) (lf 64328208785445) (lf 3473785)) (node (node (lf 10805780629) (lf 417840) (lf 10805780629) (lf 10805780629)) (lf 106115557138589) (lf 16712114389) (lf 107214464712756)) (node (node (lf 122608365609119) (lf 7231862344203410636812) (lf 122608365609119) (lf 122608365609119)) (lf 5436416009) (lf 3227907) (lf 1117018065000661092))) (node (node (node (lf 11074084997) (lf 8264852999531353325596) (lf 11074084997) (lf 11074084997)) (node (lf 12416524425) (lf 122056797306916) (lf 12416524425) (lf 12416524425)) (lf 1008923978503880856) (lf 3195211)) (node (node (lf 14161240211) (lf 882803942651101196) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 2040039) (lf 1597612)) (node (node (lf 102815008792731) (lf 2023504) (lf 102815008792731) (lf 102815008792731)) (lf 4228243487) (lf 2039929) (lf 878307492533633076)) (node (node (lf 10625756967207516225560) (lf 9396289548) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1794255) (lf 3244301) (lf 109961632350236))) (node (node (node (lf 11208302727) (lf 8265096193911231774748) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 12617351228) (lf 34637904994319) (lf 34637904994319)) (lf 1826911) (lf 3490135)) (node (node (lf 99516071190661) (lf 9530433550) (lf 99516071190661) (lf 99516071190661)) (lf 16711688377) (lf 2056427) (lf 107213927677976)) (node (node (lf 33537050976269) (lf 666607517010395144) (lf 33537050976269) (lf 33537050976269)) (lf 70922862567457) (lf 16846250171) (lf 954870336271843392)) (node (node (lf 811043) (lf 84672327663636) (lf 811043) (lf 811043)) (lf 14966972559) (lf 3244315) (lf 11544100904))) (node (node (node (lf 7379454317793297612932) (lf 954857690277511208) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482931) (lf 1048684) (lf 1482931) (lf 1482931)) (lf 1843297) (lf 3195245)) (node (node (lf 14429642887) (lf 882803943993278496) (lf 14429642887) (lf 14429642887)) (lf 35738222026805) (lf 2056371) (lf 1135014318951071772)) (node (node (lf 1302559) (lf 74775381278728) (lf 1302559) (lf 1302559)) (lf 178127595176005) (lf 17114816703) (lf 963886881576763476)) (node (node (lf 125906229436549) (lf 87971265249306) (lf 125906229436549) (lf 125906229436549)) (lf 46734814781461) (lf 3162411) (lf 98967723868206)))) (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 999887084515360800) (lf 26940786647049) (lf 26940786647049)) (lf 15101255881) (lf 3277117)) (node (node (lf 96217938911367) (lf 9127223304) (lf 96217938911367) (lf 96217938911367)) (lf 1515699) (lf 125909316706469) (lf 3375485)) (node (node (lf 10805780617) (lf 882808893070671932) (lf 10805780617) (lf 10805780617)) (lf 139101174472861) (lf 16980549813) (lf 117660831809622)) (node (node (lf 122606218043535) (lf 882782497342357516) (lf 122606218043535) (lf 122606218043535)) (lf 13490495625) (lf 3326211) (lf 1144040762276560998))) (node (node (node (lf 13221601413) (lf 774711505353768988) (lf 13221601413) (lf 13221601413)) (node (lf 163834346455074) (lf 107757508788272) (lf 163834346455074) (lf 163834346455074)) (lf 1794139) (lf 3342667)) (node (node (lf 46730922074131) (lf 76973800554508) (lf 46730922074131) (lf 46730922074131)) (lf 4362543145) (lf 1876169) (lf 13087801408)) (node (node (lf 8043618171440365453450) (lf 16576938064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12953575583) (lf 1693423836756623416) (lf 1008913530995081268)) (node (node (lf 106113677910169) (lf 720654012952870926) (lf 106113677910169) (lf 106113677910169)) (lf 1794187) (lf 3162383) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 9371909845535072895004) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 122058944790596) (lf 12819226767) (lf 12819226767)) (lf 69825364451415) (lf 3375457)) (node (node (lf 7822230218758660702340) (lf 81369229582356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228358203) (lf 1892527) (lf 1008913529116033048)) (node (node (lf 103914654638235) (lf 720650712538939400) (lf 103914654638235) (lf 103914654638235)) (lf 869299194305118368) (lf 70926889492541) (lf 1035935129564659776)) (node (node (lf 1351717) (lf 738671708118220820) (lf 1351717) (lf 1351717)) (lf 184723389923400) (lf 3408159) (lf 11678351406))) (node (node (node (lf 1171595) (lf 1117009267364134996) (lf 1171595) (lf 1171595)) (lf 1482805) (lf 70925010214945) (lf 3285391)) (node (node (lf 18143619768329) (lf 135800424103968) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977629) (lf 8389599349) (lf 1008913529518686238)) (node (node (lf 52229017165839) (lf 7231763265011608305676) (lf 52229017165839) (lf 52229017165839)) (lf 8412634141899923931268) (lf 70927023841377) (lf 1135023667417153620)) (node (node (lf 8412526037914533249156) (lf 103364428267546) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295916741) (lf 3178801) (lf 102266661453876)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 10738466848) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16711868569) (lf 3195205)) (node (node (lf 7600842271574514024582) (lf 98415418376200) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1466535) (lf 134705543946405) (lf 3359103)) (node (node (lf 1269787) (lf 13154803780) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 991351) (lf 136352529481848)) (node (node (lf 1318945) (lf 103363488743436) (lf 1318945) (lf 1318945)) (lf 876635) (lf 3178761) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 1035922482765021212) (lf 1105927) (lf 1105927)) (node (lf 12617883812) (lf 7248412720) (lf 12617883812) (lf 12617883812)) (lf 6107586587) (lf 3293521)) (node (node (lf 46732801187861) (lf 16577036300) (lf 46732801187861) (lf 46732801187861)) (lf 8120639529) (lf 2039977) (lf 15033524320)) (node (node (lf 18143888236557) (lf 2023532) (lf 18143888236557) (lf 18143888236557)) (lf 12819226783) (lf 8523849851) (lf 1144021519816441908)) (node (node (lf 123708011454617) (lf 107761669537806) (lf 123708011454617) (lf 123708011454617)) (lf 1695823) (lf 3326223) (lf 11544018974))) (node (node (node (lf 1188989886728839174) (lf 9371954881531346681884) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 167129056133160) (lf 14898937936) (lf 167129056133160) (lf 167129056133160)) (lf 140202833862815) (lf 3391845)) (node (node (lf 5838675991) (lf 98416223682580) (lf 5838675991) (lf 5838675991)) (lf 8254873627) (lf 111830139851395718072385586) (lf 1144021517937393688)) (node (node (lf 88521223348365) (lf 9127198728) (lf 88521223348365) (lf 88521223348365)) (lf 106115624272032) (lf 139105000128700) (lf 954873085252239432)) (node (node (lf 1315106069458231330) (lf 107762072190996) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 6107603027) (lf 3178789) (lf 13423181896))) (node (node (node (lf 2195469) (lf 98415686901772) (lf 2195469) (lf 2195469)) (lf 93091568007182266614972436) (lf 6913040483) (lf 3424627)) (node (node (lf 10330428900450345598996) (lf 98417028988960) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11658900736126696767516) (lf 8389566565) (lf 878307491728326696)) (node (node (lf 86441664369572614550798358) (lf 7231817308207136849932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6912811015) (lf 70927023611969) (lf 1135024766928781398)) (node (node (lf 3154452519) (lf 84669643751450) (lf 3154452519) (lf 3154452519)) (lf 16443416725) (lf 3375413) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (node (lf 11342766217) (lf 107763145932836) (lf 11342766217) (lf 11342766217)) (lf 16711950537) (lf 3162439)) (node (node (lf 10134659219) (lf 738667312688955404) (lf 10134659219) (lf 10134659219)) (lf 2023615) (lf 1892579) (lf 13087473688)) (node (node (lf 10404369013426501156891) (lf 107764153057348) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9298023808193998979228) (lf 2040055) (lf 1008913530592428078)) (node (node (lf 53330676293657) (lf 76973062357004) (lf 53330676293657) (lf 53330676293657)) (lf 1794253) (lf 3293449) (lf 92369446043676))) (node (node (node (lf 122887) (lf 8412553052910864777244) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 122054381387824) (lf 1433647) (lf 1433647)) (lf 16846151899) (lf 3490133)) (node (node (lf 10182981059645553156114) (lf 882803942785318926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622745) (lf 893035) (lf 16644595832)) (node (node (lf 33537051025421) (lf 7231754255613330292744) (lf 33537051025421) (lf 33537051025421)) (lf 35738356162593) (lf 17114833147) (lf 1008913531397734458)) (node (node (lf 1008911880453079192) (lf 9530343438) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 778319) (lf 3490073) (lf 123155906297886))) (node (node (node (lf 110512261243017) (lf 9372062967922403770396) (lf 110512261243017) (lf 110512261243017)) (node (lf 434227) (lf 122054381387856) (lf 434227) (lf 434227)) (lf 9371954918371161194654) (lf 3457383)) (node (node (lf 10671546515) (lf 12013748250) (lf 10671546515) (lf 10671546515)) (lf 855787295844221082) (lf 2007219) (lf 954870333855924252)) (node (node (lf 6936696433977169445004) (lf 882780302345797640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1859779) (lf 2089087) (lf 1035937878545055816)) (node (node (lf 99517413531813) (lf 122055723565076) (lf 99517413531813) (lf 99517413531813)) (lf 14295916691) (lf 3326245) (lf 15302230116))) (node (node (node (lf 918820095354028164) (lf 666607515064238088) (lf 918820095354028164) (lf 918820095354028164)) (lf 134702859460773) (lf 59930162520101) (lf 3375481)) (node (node (lf 10805780631) (lf 12013830180) (lf 10805780631) (lf 10805780631)) (lf 103916399665325) (lf 7852564533) (lf 1008913530189774888)) (node (node (lf 88521357582479) (lf 7231844329804901122060) (lf 88521357582479) (lf 88521357582479)) (lf 1468229559387799558) (lf 70926620958785) (lf 1117015865977405536)) (node (node (lf 11745419427) (lf 10335813658) (lf 11745419427) (lf 11745419427)) (lf 6376054807) (lf 3522869) (lf 138550948364346))))) (node (node (node (node (node (lf 141839281831942) (lf 138551351017536) (lf 141839281831942) (lf 141839281831942)) (node (lf 1384489) (lf 10737811488) (lf 1384489) (lf 1384489)) (lf 15101255893) (lf 3391803)) (node (node (lf 1216014782356905990) (lf 882803942382665736) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 9002839869819446395028) (lf 13134604257418382426148) (lf 3539321)) (node (node (lf 101715094446217) (lf 1466416) (lf 101715094446217) (lf 101715094446217)) (lf 139101174472885) (lf 16712114357) (lf 107215270019136)) (node (node (lf 87421577519247) (lf 738667310071709708) (lf 87421577519247) (lf 87421577519247)) (lf 44535120437257) (lf 3252619) (lf 1135032463510175844))) (node (node (node (lf 13221568645) (lf 8412426952121298173980) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 11006738468) (lf 828755251310133384) (lf 828755251310133384)) (lf 1117010369560772760) (lf 3244363)) (node (node (lf 7748434236364146507923) (lf 1112496869495832588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639465) (lf 1892553) (lf 13087653934)) (node (node (lf 6862900449933387776138) (lf 12013371472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8523341855) (lf 1693423836756623476) (lf 900827139937992756)) (node (node (lf 10625756967207516209176) (lf 81373390077966) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1794243) (lf 3260685) (lf 116558702215196))) (node (node (node (lf 10134610055) (lf 8412670146501176623132) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 12617515068) (lf 3154436111) (lf 3154436111)) (lf 69825498701911) (lf 3539287)) (node (node (lf 117110136316053) (lf 16577052686) (lf 117110136316053) (lf 117110136316053)) (lf 12416524441) (lf 200118431989860) (lf 878300893584719896)) (node (node (lf 10478020867438799962132) (lf 81372987424776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 70922862469153) (lf 9372081034554964132026) (lf 963877535526600768)) (node (node (lf 11208532131) (lf 7231844334202947633172) (lf 11208532131) (lf 11208532131)) (lf 1695887) (lf 3277083) (lf 102265856147496))) (node (node (node (lf 900812294652502150) (lf 954865387127341114) (lf 900812294652502150) (lf 900812294652502150)) (lf 1532083) (lf 70925010329681) (lf 3244397)) (node (node (lf 7895918115861830975622) (lf 87966299349024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311931) (lf 1859763) (lf 107213927727134)) (node (node (lf 18144022454287) (lf 122054918258696) (lf 18144022454287) (lf 18144022454287)) (lf 178127595274309) (lf 17114587327) (lf 1008922877850550356)) (node (node (lf 6641602578041397330052) (lf 738675006653104154) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 64327135043605) (lf 3195179) (lf 102266258800686)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 87969520812064) (lf 31338833158153) (lf 31338833158153)) (lf 16711950551) (lf 3350935)) (node (node (lf 927828394254614662) (lf 12013600776) (lf 927828394254614662) (lf 927828394254614662)) (lf 1564857) (lf 16443547845) (lf 3391869)) (node (node (lf 12416458905) (lf 12617932860) (lf 12416458905) (lf 12416458905)) (lf 103915996946589) (lf 16443547829) (lf 123158389948512)) (node (node (lf 122608365592719) (lf 76971183046668) (lf 122608365592719) (lf 122608365592719)) (lf 1646729) (lf 3514795) (lf 1135043458626453624))) (node (node (node (lf 11074183301) (lf 9297915703657241051164) (lf 11074183301) (lf 11074183301)) (node (lf 163834346553390) (lf 13153894448) (lf 163834346553390) (lf 163834346553390)) (lf 6376087635) (lf 3178833)) (node (node (lf 29139004497941) (lf 135799081926668) (lf 29139004497941) (lf 29139004497941)) (lf 4362543129) (lf 1876137) (lf 13423370312)) (node (node (lf 8043618172539877081226) (lf 14898937907) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 17114341567) (lf 2040053) (lf 1035935128759353396)) (node (node (lf 123708011454623) (lf 90169483231246) (lf 123708011454623) (lf 123708011454623)) (lf 8634058124478226382986) (lf 3211535) (lf 138548935098396))) (node (node (node (lf 40134926082057) (lf 8412724189696705167388) (lf 40134926082057) (lf 40134926082057)) (node (lf 104465350049934) (lf 13154222148) (lf 104465350049934) (lf 104465350049934)) (lf 52232909938719) (lf 3440993)) (node (node (lf 7822230220957683957892) (lf 98416223453204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094124059) (lf 2089135) (lf 1026927927625547800)) (node (node (lf 86322065875085) (lf 87970057289736) (lf 86322065875085) (lf 86322065875085)) (lf 106115624304824) (lf 14020102025499227619388) (lf 1116999922857476160)) (node (node (lf 55528894275619) (lf 90169885884436) (lf 55528894275619) (lf 55528894275619)) (lf 184724396580942) (lf 3440927) (lf 12081004596))) (node (node (node (lf 1269899) (lf 1144030865128407124) (lf 1269899) (lf 1269899)) (lf 33538661720085) (lf 1585337444088922144) (lf 3482023)) (node (node (lf 18143619751945) (lf 12013797408) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311925) (lf 8121131109) (lf 1144021518340046878)) (node (node (lf 52231030448159) (lf 78074720927756) (lf 52231030448159) (lf 52231030448159)) (lf 8412670170696942895236) (lf 70927023841345) (lf 1144030866671910996)) (node (node (lf 8412526040113556504708) (lf 107762474844186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916693) (lf 3211569) (lf 105565196386356)))) (node (node (node (node (lf 1204363) (lf 139652339056726) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218145800) (lf 11006246948) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 16711950549) (lf 3227973)) (node (node (lf 1204243) (lf 806222408020246540) (lf 1204243) (lf 1204243)) (lf 1466519) (lf 1099004218327990436) (lf 3383707)) (node (node (lf 32437673631771) (lf 13154312260) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401697964) (lf 1040503) (lf 139651064365182)) (node (node (lf 18144022470681) (lf 107761535320076) (lf 18144022470681) (lf 18144022470681)) (lf 181426532859982) (lf 3211529) (lf 92369177608216))) (node (node (node (lf 1006706695) (lf 1116987276057837596) (lf 1006706695) (lf 1006706695)) (node (lf 11611177100) (lf 14898937904) (lf 11611177100) (lf 11611177100)) (lf 8255135771) (lf 3342673)) (node (node (lf 10182836931263069331474) (lf 806232303759261710) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8120639513) (lf 1646761) (lf 15033983072)) (node (node (lf 33537319477275) (lf 1466496) (lf 33537319477275) (lf 33537319477275)) (lf 17114325151) (lf 8389615707) (lf 878307492936286266)) (node (node (lf 864779649745649816) (lf 882783599538503694) (lf 864779649745649816) (lf 864779649745649816)) (lf 663631) (lf 3195157) (lf 95668115193886))) (node (node (node (lf 1188989886728962057) (lf 9150611967044938924060) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 167130062790702) (lf 884816) (lf 167130062790702) (lf 167130062790702)) (lf 140202699579551) (lf 3359079)) (node (node (lf 5838659603) (lf 135799619026964) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 2023669) (lf 878288799225069596)) (node (node (lf 103914654638229) (lf 7231970428395444469768) (lf 103914654638229) (lf 103914654638229)) (lf 106115490054304) (lf 16980590780) (lf 963880284506996808)) (node (node (lf 1315106070263537698) (lf 9932767252) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 5704933395) (lf 3195173) (lf 14228488276))) (node (node (node (lf 17985404941) (lf 12013461612) (lf 17985404941) (lf 17985404941)) (lf 103916265447589) (lf 8634112179769926238370) (lf 3506547)) (node (node (lf 88520954929301) (lf 882803944261713956) (lf 88520954929301) (lf 88520954929301)) (lf 11658900736126696718364) (lf 8389566549) (lf 900827139132686376)) (node (node (lf 88521357615247) (lf 693631313797922828) (lf 88521357615247) (lf 88521357615247)) (lf 1468229559387799624) (lf 70926889590881) (lf 1144031966183538774)) (node (node (lf 6912548903) (lf 84670985928730) (lf 6912548903) (lf 6912548903)) (lf 1098995421161226388) (lf 3391797) (lf 125356808634426)))) (node (node (node (node (lf 7158066364012550996100) (lf 139653010145376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 11006509092) (lf 101716168319113) (lf 101716168319113)) (lf 15101141145) (lf 3211591)) (node (node (lf 10403094675) (lf 76969236889612) (lf 10403094675) (lf 10403094675)) (lf 2023591) (lf 1892519) (lf 13087506460)) (node (node (lf 10404369013426366930962) (lf 655411) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4362592303) (lf 2089207) (lf 1026927929101942830)) (node (node (lf 10625612834976808796184) (lf 76974404534284) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1925325) (lf 3326217) (lf 11544002588))) (node (node (node (lf 188423) (lf 9150422815860589019164) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 107764756545596) (lf 3288719399) (lf 3288719399)) (lf 14967070875) (lf 3408215)) (node (node (lf 99516071190675) (lf 98415820800014) (lf 99516071190675) (lf 99516071190675)) (lf 16711622837) (lf 876643) (lf 16913031292)) (node (node (lf 18143888187405) (lf 630578719991365640) (lf 18143888187405) (lf 18143888187405)) (lf 70922862583857) (lf 16980598971) (lf 1026927929907249210)) (node (node (lf 1335331) (lf 9530507278) (lf 1335331) (lf 1335331)) (lf 647183) (lf 3522841) (lf 136350046027806))) (node (node (node (lf 756688309476966532) (lf 9372080982320913285148) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 483379) (lf 8590819408) (lf 483379) (lf 483379)) (lf 9371954918371161129118) (lf 3506535)) (node (node (lf 14429642899) (lf 16577151002) (lf 14429642899) (lf 14429642899)) (lf 1126004373065261234) (lf 2023651) (lf 963877533110681628)) (node (node (lf 720662262378037388) (lf 9127460872) (lf 720662262378037388) (lf 720662262378037388)) (lf 1613893) (lf 115457138711704186634616894) (lf 1117002671837872200)) (node (node (lf 125905692598437) (lf 9932996628) (lf 125905692598437) (lf 125905692598437)) (lf 14430134419) (lf 3375401) (lf 16644407416))) (node (node (node (lf 918828891447050372) (lf 666607519627640840) (lf 918828891447050372) (lf 918828891447050372)) (lf 134702322458773) (lf 64328745918533) (lf 3408249)) (node (node (lf 10268893321) (lf 16577232932) (lf 10268893321) (lf 10268893321)) (lf 139100906021045) (lf 7852433461) (lf 1026927928699289640)) (node (node (lf 122606352326807) (lf 720652911562194956) (lf 122606352326807) (lf 122606352326807)) (lf 1646665) (lf 14167680482238421467232) (lf 1135030264486920288)) (node (node (lf 15503515811) (lf 738678305187987488) (lf 15503515811) (lf 15503515811)) (lf 12618104422856248672278) (lf 3359031) (lf 139650460008506))))))
set_option maxRecDepth 524288 in
private def p17794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c400681e8812301b4024824b01211fb60c382a28f8f001408f466d871e0182334c2250545181614586110c09170e34585c28ccb2d34505465b8d02149a306c5970bcb1a2c2d145c1934e04ec4d4456180de2c62266c9a1027a27e21dac5410ad10e465a085e4867711e40f642f78082008c02f42f59012200c2b8880483bb15344df41438682095a049c3b70126290208ec49303d9024e1df83b7137204741de83b70126060c52a409383ba0edc03682f7023a0ed4047800900222c9c049823d0726095c2f7868b0cca0bd40a184c885eb0bd416789f483bb01b417b811d076a023c0048011164e024c12683b7077a0d0c52f833b06860b7411e839303ba13241a186630d12179459089f683bb0b9c17787d10fda08d426784cd03ba2bc43ff87f90f8e1fdc28b856103ee196c53342f7823a0ef41db82f702ca060c0bb89f3133604f41c885c085ef01b41de83b705ee29544cc8131027a05145a242f7876a2c741db82f7127e258c1da8b1d072625942a68a7485ef0edc52b8869076e01b41da839316962c5c26486650cd21a2c33685ef0c1a095c12c823d040e083404a82f7130d21a61a183b714b104761db811d148119ce33984d4823b0ef41db8a55023a0edc52b42f5872608f412b85ef0bce08ba08ec11d077e0edc43489b905ea0edc0c58b49169b04dc4f84b4985ea062c5a442f580d60efc1db8b4d05ea26e25a6c131026e05045a2c9f11632275a17ac34100d60e4c5a4843f1696132433286690d1619b42f7860d05ea0b2c0978011168a29b25a4c341076e0e4c5a48b4b876e050a5a4c4c90cd219b430682f5059e27c2507c01303d521a61db8a0a8be70d0c507411d877a0edc52a83bf076e26e41db8a0b06820ed408e83b714160d0411c835306ae21a40a1c54d14b104764ce81430b52192c2f98257047a2ce40b2818b13ea04dc1c8811d02852d1e332868b0c612d1611e82568b6f1a2c2db45b98cf616e25a1c099023d193e340864e96831a2430946418d06190216fc26705bd2cfe0208aa8967b010401080628ba7183c2e94b3b898a130c2744b3980da024a59bc34103452cd61ac802707160db2599c01b075d2cc607480ca965f159c22f4b2d86ba13a2595c24304ad2c9e0a58b2700f92c861c98b2096532a8c3314b27873a04a2592c10100c12c8e33482f50cda183234cc13d00ed174633685d085ef002400982f68cb7196c341869896430b3c1174b1b80d62c6a58fc359076200b4249836c963b01b458d42f785ee09b411c81e6963701040474143828601da58cc09f087e04a258bc39316052c56291851f08c52c4e1ce83991623148c28f8458961f0e841cc808e8b8f19b42e345c180ee04762d086890b820b3c08e4b0d804e0192581cb0300e92c2e0828b0987e6032a53ac4c914ea01da583c39b07422c161358269003d2c0e53a84c8833b03a40ce8065040e0962580c64b0be52bfe112810700c92bf609f807295f705f40c082a295f307dc5334af780f229d4263466b8c9619aa57ac3b101011186019836e88bb11841d2845c9587147c1998ac28ad3147c2b44af3804e0e2c1b74af183c608d2539c1c114e518b6316839695df18543184a8980ea0f2c2d5c5ab0c1e18da34ac2c51511166633d85988bff17fc34a4aed8b5e2bae345866495d3088c0f342d784be045c16b4ae784be0b5a572c291051e064234bc6970d292b8e219817102352b8614d835495bf06cc1a94ad595aa01d256ec5af0c2b1a2c30a4adb8b4201ca56cc11b14f6168256bc07306c62b562d5860f0c35271e03b8a7d010d14b628a852c93830cac56a4971938e25c409a89c088a7147c22985690536101256ac1fb049d2b4e086806095a304340dd4acf820a0322566c2c115130cbc1a745fd84260a2c54485de8b2316442fe427384ba09ca31dc6910c7519be13283070572143414245ff8d2e19f22f0c66f0bc10b86133854305c1164e14585ff0b2619f42954acb822e2712340c6830d010a261328288959317dc33f45558a1a1552563c32f06a92b16321865d8cde1972338c5930ce213522fbc6910bed2b0e2a185689583164c2ff828a8caf1a5c32b4abf8a1e0a1a2dec1351395163e2c785bc957b099c28f854309d10a0e1328282850f09941434abb8a7a154255cc10900c92ade11b830303d92ad61c780628b77195c34b85ba9567195c34b85de8ab712f42644557838e0812140c26505010d5e2ad84d90aad0b7613382dc86a70d5c147835295630cbc2b44aaf82aa01ac014807c8ccf199c30bc67b0c2d2ab614c834e94d700b45354aab80d600b41d8807e955301b40484aa784aa2a962d1868b0bdd2a8e34485e4954301d42c3c5a50b0e185c1b245e989060d922c5c58b0bd12a7e08080c8953b18642edc64b0bb5179e34585e68bab16b42ea4a9b811229de53b85e6953310fc1d74a7394e601d254bc20d152b0e0c549c03900a92a461618354951f0ffc26a863f151b1a44339461d8d121872545c4bd098d17d614585f515131a5c2ff4a8781de0682542c5e50d121682541c03d01112a06111806294ff02241c9822c94fb16842d6c6890b5929ee34485c094f3170c53bc68b0b5d29d6335864b0b5129ce0ea85a50bb319ec2ec4a7187a60ffa537c51f08aa15a2536c3c7012929ae1d8836c94d311d42434a6788ea126a293c5150a4d) (ReplayFast.packedGroup 6 0x19325cfc4f3173d2b5656a836297ff0edc1e64bfd806e01525fdc02f01912fe604e80c89777095c0498b0117752b8e09d8a4094f329e45714bf7933601925fac03d06f5038609a807681b7038406d806083f7018403181fb17312fce01e837897e30f1c58e45ab8b560f3a5f7c4bd04612fb601c837897d72bbc1b14be9878e2aa25f3c3c7167d2f9625581ea97c713bc2934be1887e04aa0fec01f160a07f41514bdf849a060459c4bdd87020f2a5edc4f30a552f660d9830506a12f5e05980f487270e4c5eac63307992f4e1dd83cd0b6a02225d8c17108662ec40434bd1977a01a2116c1c303f208b25e7cb270ca12f3632b8650979717842fc433186622be22ddc0f50b7619425e4c14f15f12f1e08780fd05452d465a88594978b05240bd8af896bf07045af4bc3878a060c04745b58b6a18da5e0c6010c5d2d3e04c8b4e977f167c31b4bbd8c4218ca5ddc63507992ee62d5807496b3060c5ac45ed8b5a17b25dbc00317410e461c885e8976b00440324bb3887e064a5d8c5b50c592b761df838310062b741b24561831615820f1c50f03c52ebe1c18b408c1708f43054b41952e120c5a04bad80520ec45c04bab887a0eba1b3c48306cd2ea601e83bf010d2cc61b1805307c62cc25d3c38f00cd078e0f1828297030e245c04ba596360cd459f4ba384862e8625e822c973f0aac2944b9d8132046a198c33102592e6e1df816710052d3e01e8167000e2d3a334c21d0cd12e6608880ff05452e5e15e8284972b092c12682a2972706340c782a29723027c0964545875e04b42a282de8c17059404a448986d60db424483f082d32b9c30584d4823705a4219811a971f093459c4b8d878e023a5c5c04700920a8a5c4c033073a110c220848d06e11fb60c487ec970f10d421b8b8587d218f43144b8387a60ffc1f4863b0c7d2e061f9836a9677004c0f642179582177c10b4a9996762a62323c6050c8d2ae60118ab896fb0f045be4b7f813202e25bec16d010d0f8620083e0938f00f41df8167026a271a54cc06f15312dee01b80528b0f161c0394b7981de014a53fc243038229fa16ac02100f90b4e16982d50fed02ae0e081d3015616120e7c1cf01792b660b88ad896a700945a94b77878205c40454b7586560d3a5b9c183078a2c725b8c3c701222bec58e46898d1201d25b7c20700a92c260188b0896cf0f045b34b6d803207aa5b4c20d16d22a4a324c1770129121e23a81f7093613ec32c8649090d2dae54b8b698c1a01d2585c03116152d9e0b880868d131a242d04b65878e2c6a5b1c041071a2b4a5b0c6830ff31fe42d74b5f8b022b6a5aec08f008e0a8a5adc38906d92d661e2845e87e30fb41f884e896af0dfc5694b4b804e0fcc5a54b558052033a5a9c22300bd0f761ee80a68bbb120c04c84bd03820e5c31686250b8e177430b811b03ae02d41b34b518b5a021a5a7c5af010d2d360e0822c95330f0c54c4b4b87160daa5a4c243168a16bc0444b45897a188a5a0cab306c92a6e1218a9b0d1d2cbe597822c96530704241822d1652131a597c5eb0c59122e1d8802d00f907260e4848a964f195432c4b2188e2116a58cc4d108ba12641fc837c892b08f404a448d891a1254274417382e6181257bc02f15ed2bfe1c6806695f3027c0944a71897a1802533c43315b1200e01b8086820703dc08182a28917122c34dc49d08ed1a461e38b38839f073c2c0468f897a150e121822e8667150c19982de8d1705c45718001010d1a262d6868384862a0a33dc0370cf3090c0444677876e200a034c3b700d119d60118afe8ce70f0c59746518a322be22dec1390b79189e28c8a668937146424d43ff8a360ffa308c51b14e114a628a85288a571454295455f8a2e157a138c25d04e109d612e82748c17184430545e38c22178a2dfc6110b7d183e341862685171a0c145458d8c1e16322f5c60f0bd5177630785dc8b93183c2e445b58c1e16d2311c68b0c45001e34580068baf1a2c2eb44398ca210e2322c6510c8918f6328863c8b9719442e546558d2219ca325c6910d1d192634886548c0f1a44303462b8c961a6a2c2c67b0b09188633d86208c031a2430045818d12160226ac67909a918a633b84d48c4f19d426a44398c9210e21cbc629072d189631383968c4718941cb46038c560e5a300c623072d0a2e301828a8b07180414540078b06001a2c6c58d000d16262c480068b0b161400345818b02001a58bc14b00fa0e740944a83877e2a0a579c35915e52bd60358af488c30d642304ab18a3e2ac2095c06f0255049e0378126825b01bc096412f80de04ba536c06d14d902560368094825301bc09443e186b60f82040c06b010101ee035807a86d70d641b540a784d6029a142c265050911de1ae847686e30d641b8436f86b20dba1b6c35906d9072e13481ca811f01b4047407f80d601fa03ec06b00f91016291840481230f1c0484a6b86b229aa56cc13901322b6403c4af78546040c578c27901912ace30a8596951b168c2d7448f8912123c2744a75897a2bda2d1c68b0b45297e2418aa08b47168c03a49f38b2e16bc029808701d205940dc499b8086011415145fd856617f2434cab30425199e33384c68fff1ffc1e6459f8c1e167a401c0690fff18c43fcc5e500e501a61c283cc80cf019c00480688fef0a2c26a8a8d0c0107c611082a283d3)) (q (ReplayFast.packedGroup 6 0x99413481ec9133125c241875a867b08cc19e421f871e329a07cccad01f20e3c1e3821e867b056c03d421f8042010403681fb0d5e2c1207cc8991345027601180f9013a032a0b7c33d02de068c05881a48433087c10c82a2913332b444c8ab50726260a44ec38f1571226665683b7156a22644bd8cbb0bd122661db804d195a322431886350c5e185430e85e9113208f46604899995a2ad40208a6d02ca0edc64486310c2a17a4317861d1132227431b85d3166e11b44c54cc583d607b413d8238998719143084ab5844600940208ab499832c042f38aeb18852eee1a08bba988712f45458ba104aa310c00181c3042a0dec2ef8657045932fe23c8a8a997b09e45fd4c6f871e31ba65dc6170c66322259bc6150bce170c57584bd1516188c264847b08fe0d8c29b83d50caa183c33886590c7e182431c822d07d20dec1bb8003007e2e845f783ff04822e745738141166d32e625e8b4c872717a424186170726199a656ccad070224924a8c951196f120c65ac66b1515321e1e2818b190e04ba656ccad07022482656c381195a32c2591c54d16461322659c43f02a608cc5f0812905b2028c0f88b6c83ab16640ea411f9482024c08f4cb18706257a0e3c1c70fd932b61bf8ca719592ca625e8b28995f0d1c23581a2995b0e044cc4cab846630ba0f8c21b03e132a625e8c92994f0f1c0fd4137808200940328223008204dc1258ca5893e155a09bc11117321fb45c7411f826e047a651c6070b05328604f814f0195307e04f815117f52d761198c1e94bb10fc5ae41fb808200840fd49f794ba276c5ce89f6993f295450589f1173a275a2dec5bd193e04fc4f24c9f8b7a27125b6c00b16d923a6132826903dd233e47488cf111203bc02b4b6f806a2dbc5074c9d831629b4008812e993705dc09542f782020bda64ccbb9079903ee023818d0806027407d80e6992f25144a48b9d12c132561dc8c9388661802648c26d04f6275c0778b790003000405b4c8f84d6099c0964c8d88d211b45314c8b87022ffa644c3810799321e008808e80bf087c02f4c85813e0544017827b019d320e0208b24985711a46154a8584be098454245eb8bd618da2d5c5ab00e532061e28183167130b61e28094983f09dc0f44b5d813e04ba141c50f05050c7657d8b5c862f148c07182a2824b0c5c092831c981b30b41b24aef87022bbc5ff4bb187822ec25a7c3bf169d12261c4848895b310cc56c4bf5827230325f9c3bf17e50576155815c97b30ae45ec453b877e2fd2191c3230a7518162798604970300c45c04bdb85562f6a5efc3c717bd0f8621d83e08ccf199c1b24c01805a307a261c2bd1801072626181c898ff2bbc1e64c7d8b02165402a4a8580ea2a141184aef95de0d9263dc34704ad31e61118066985f00bc617458d8776098c1308037070e0f342c6863695eb00b457a4c7787622cd2604c039181131d61db8385184505e60a682d902f2049a639c17b087e05340944c7182b60b52592c023164931be5cc806495a701045694c6d97720f3a635c235155531a61c085e898cf18bc2d686310bce090c5db867898cb04a41d2808e98c72d1431849f3806e27ca62dc3b918b5318601b8b7c965b0d6c5964b9d82662e7262fc389163d15860a7856096ff04cc5bf4c25984a01a20eac0510006075262ec3bd0c012f1621f8bc497ab185c5ea4b9f841a00dc5cf4c5b88d20f2a5f9c38317e52e7e02a8a7f8b2a16b42cb85e714fd05760ae8ac9173d316604f812698af100c22d4c558a72153a629c4fd04e530862248c20972f14440638b9698a307e43134c4f89de14a615a8528989b0ad4296465b8cb61a4a625c6810a51312620d80c8988f13e4139415d89e609c2061c0c302b91f1e5518a7b045e08ac1ca87c68c97192c33f453b8a76157a622c2bb0a1e07841434b47857e0a1258bcb4709911ad635b86b5003d2c3e0bb814b162e01f40088b0e954b2a9412b40db80c6036c3344aa5954a01da2f6c30906a5022e04585ed04ad310e12a82ad04ad1eae1e087aa9883090c33c85ed04a930ee0158c3a987f00ac119807e987b0ea42684c3b84660202619c039070a30cc0344281857a0a025e0cbc1079100ee01d816b010d30e6084806696a32d440294c3787ee10aa507c009141d30d61dd8037079a30ce5df8054954f2a9c03b4c3182b201ea617c27b03cd30b623c81e898570ee41e74b33804e0dba302c2ab04e9171e12f83210c090e5e037844305b62cca08fc4bd059e0e5c30185c70b16047c0028bee98530d0412c4c27897a0f3c612cb47098d2cfe1c3836283f72cfc5d281fa897711d425d8b270c4d08b61168626984700e41bd4bd785522f5a610c0d90c210fae27b83ea983f0ec41b546878d0e14aa60ec13d0d15306e01c838300a530661e983e88b27082c2c94c1785860d42595cb0116552cce599812c982b0e1c1e54c1380122cea608c02f019a00640f64819877e2fca407c3bb07951eae0b888028f4b1e943d383610f55202e405880f06c22062246c4f10a510a2e28a82b701a60a2a1b8c48d00660dc2607c03716a20152606c0991806047a605c449170530060638c0098130e1c0294c07917200dc4414b5584ca09ac5aa4c058c5e0f32345ca7b0b5a0f043454a9d953a076206fc0df003d300e2e385a700f130062888286810b00dc042464d8d2e) (ReplayFast.packedGroup 6 0x242c48389eb178e06e451d815905ba28ac1ab82cf0a9a1ff20d3c0f5034e0fbc1dc83cd0c6218541b2847b167e13ec31985990c5e18746198c7517da3024105851909360f4c1f443ef925e24c431e41a7888a2f0c01a83b700d218c431786330c2a18742cc8b3f034e0d9207aca39186601a410680f484f3000413c80ac862f08cc6184279878e09e408a83b7062e002401583ef15510c5e5878317129612f464a862f079210a6233896a862f0c5c4b38c8107df08f45948952862f02445ef83c7062d0cee291851f08b90c5e447889312ce0c745e3818308e22f0c11081bd00260ae419d866684f325a408ac021071e2b4a056c38113220edc08a8001134609e41e686310c2a0d9459f86330b3218bc30e8195007230cc5f6837b1812084428d83fd015909e61e686310c2a0d9459f86330b3218bc30e81c78072069e02a8bed06f6302406a887c822b04544a0411f98c60f32085c2770471017e012810b00bd045645988b5000203e608680f1871e019c1128b7080af08741c78669062e14742144001995a03e400085e91466282c4af8a571682015c50f40b79682287a02bc95f016e295c02b85970b2a185430e836508fe11ec52a891f124600e41de8bed10d20dea02bc95f016e295c02b80f114aa045407483ef14820d0425e802913e2027c0a780cb17f60f8c13c83630c26187404f809317da1804216844d15f204b40c48333069a202208ac03900a503c601c80f080af257c05b8a5700ae29041a08a550b3a166c2e889d701de05040d3846b14b1015e5a08a1f00ae27c42ce85970c2a0d9423c815318760e746478925022a086c11087ed025204ac05182d9054504560a98c3b073a323c119802b16da2d740f581c70251015e08a80570b2e170c64f4057846604544eb8c9f01de04cc2e280570b72185c1038c91181902de05b8a0a81e303c4559805500a6081c0748a96816f257c52b8b41143e02dc08f856113e1047e4af80b7023e186c2cf859d8b3a275a08fc36508f2047c520834101260f144eb89f101de05040c5843f00722de42ca859b0c3a17441bc81a707f2119422d411f805608cc474892513e2062c65940b792be295c5a08a1f12be295c4468445016e184c30d859f0c3a247c49181150072015402982070422082c07480ed152e2904049866506f2290408f82cf086a1f1c1ff82410c8d2a5e0ad827b195628f600c8bfa816f247c49180b706c603c41b2847f08f62e1c08f488d93ae02de05b861b0b3e167601c8b78816f026409980ef00560d9423c803916f2165c2ce85b7000e2c0405b81bf04da07bc0f68233040e30a452040f186ca0d8c23c83e301e121fe0018bee87df10cc08f40a187de0282434c3fb0bce12f45a2822d0ca710c459345e9800226622c7c003006a2aa411e8ba087c3004c662400181f232b400040f3887218a2000c58f00020f843298a07076e21fc31886150bd218c430a83650c661664317861d0072308c60480550ca207dc079886890ff305462d846d1479194e2c783e10002281c1db85e3182a111425e86310c2a0d9459f86330b3218bc30e85e717da308c60480d50c222b1411645e388da28ea2c7c00112a9121e20084e887c3000451c40f580720edc318862f0c66185430e8599167e0d94611848700a9000600085e307c201a4318861506ca2cfc31985990c5e18741db8c3317da308c60482110a360354056c6510cbe163c05680f487d3196431d83e9015b02b401c86310c2a0d9431984bd0b0a098432943e18bc6284a050c0a107c121f63088ac50ca1186654b8a268bc700041db86188a9f081c0f6444f87b22c9a000c001129d0cf6015833c847f0d0c5914001800225a41c9895280032ffc4b483b70001050e0e484e8800318c430a836508f60d8c27d8aeb097a188c26483d50a6e00040548891111a2e12078c02b0466331a000c631097a188c30a836315d6132429b83d506ca11ec27d800110fa21fc5c240018c6212f4311861506c62bac264853707aa0d9423d84fb0c5e187431a8b010b6e07342278959028630a40a0823f1122223426a86550bc6196410a849b01e20a9c000837a889f18c425e86230c2a0d8c57584c90a6e0f541b2847b09f618dc2e9862f0c3a18d458085e7039a0b8c448888d188618a432a860f047e191432c86930936153c1bd837708da00fc1ff844f166d331e0ad827b197b033c00c81ee989f02b42c04b91829e2e42534cc4f11331974342461980721862329c47b08fe01a41db8c330c6218bc57586150c4618742648b3f07aa14dc5e78c228c7b01a41db8c330c6218bc1058aeb0c2a187459f836518462fb427d847b0ca20f4c32c84bb0caa132429b86228c3301a461986310c5e18cc10586150c3a16641b1836518462fb45bc84fb0c4e306431e865e85df13ec0fdca690c4e195c32940f9995a03e40fd88af12520bbc66688fa83f703e4656890b126a2f9c11e804d076e0f3431886350c5e2bac2f38615160218742f48c4281f303e46568cc703f6332a273ccb50c310e461c88cb883f70f1c177838f004201041af806d03f613742738b05113223e2083c107197933362f48cb70c31332e07c899899930c3c0f64cc781f22674493821e8ccf12f43334cc195462e8265dc32d06120d32177c38f04462cf20aec2ef02b92ad60df8ba093170d1c23681a492f7))) (q (q (ReplayFast.packedGroup 6 0x8dc3ef87cf09e614ac33f85f716d61812046c10b00020e441e880ed026e046c1c18a5f13fe011c01a80090022000403a85a50c2e1664048807115aa297c02a805316620f8c47c88fb01d203341f4818d011a09343da82a303320ae43e9418d8f9a09443e9830506a504de000839101e20f4407680750b522c0403883c71552254411b823d0f8a08344ff8c7b1445042e076800107a20e4407880750b4a185c2d4858b00e202441e381371552042c4a88237047a089c2b082c705761e643e780ef01660d9c4ff413781da00041e8839100ea16942cc803502360e0c52f805313fe03bc4e6411b80020e44078807512a216a2085c00100ea16942cc85a90b1601c41e38aa912a208dc11e87c50ac208344ff80ef183503b600083d1072203c403a85a90b161684076813702160e0c08d410b826e0f4400080750b52162c3358071197e042a09bc0ed072203c400080750b4229ec09b8383044202441e3894d111622240c68b39011e093402381f0831b222444583fd0fda063464b413781da0e4407883d100020e0c03a85a70ba216942dc85a9160219ac4a68945027e04dc0048013151625341e3847906c207b44b2826d18f602f411e8099167225240b2818b195e258209bc0750b522c041e38aa9047a04da076c39101e20f4400080750b4a16642d085a90b1601c41e38aa108f203b408582070236163c02a411b844202441e3894d1116222408d804703e2093459c87ed031e25242ce896082fb0ef4649411b9112222c04883c7011e2aa43f6823d066a2e844a482a3000a046c07d8960821700bc1f0802f078e2aa4662823d156903b600083d1072203c4550847f08f201d42d285990b522c041e3810b1392251401c8a9300a6081c07689db18f60d1c11e8aa90012004c5b781ed02fa2004181835282fb0f1c11e8aa90026081c23c800903da01c44e489db068e084446888cd04720904181859309662012085c3d100020e440788aa108f611fc56a80750b4a16642d085a90b162c041e383e5038601d42d285990b4229ec04883c7006a011c085820704420154467894d11160ff45c781f08217011c01a8013001211e403a85a50b32168453d85a9160201c404883c7141e07b4132810b16f2014c47680b102fa2ce412683ee82fb00d403a85a50b3201541058b7911ce16840388239097a0c3c17e81a50f41042e009800903da0994507804700e202441e3894d02fa2ce408583fd91161fb4151818f192d070e0478aa9047a12f45428ba1045e000c0e1817d034b18745bc805500a623ac10880eb05a6278c0c58a0d077a308c30086530ca105f611e894d026f31ec4b240f1826e0e44078810d071e019c02080f5078e2f7c58e8aa902fa08f4594844c81e304dc0868391124e24a4078411b826a300c08d4137826e0e4400083d100ea16a41c7823f196e27fa09bc00107220f4403a85a90b420ff40d2855f02122c040208a6d047a32d463d844514f604dc291455f80020e442cd452398f6148a0d2c3fd00020f441c8855f00ea169c2e8816501d2069408485a9196a111403a85a114f604dc2e441a588d60d1c0d2413784460f1c1c7892d125604dc4fb45dd856e14aa2afc04116a60ff400083d10722157c2e4c38f00ea1684020848311f223ec1de85c9139a227433a821d0fda32a44f345c982ca01d42d385d1027e32bc291459d877a32a21fec3fd17e1166e02080750b522c04536823d18f601045a985230abd158665c89cc8abf01d465a85a88a47120c51143fd80020f4403a85a70ba216a41c883fd0212148c09f813513b2062c4e1452381d205940cf8347071e08fc65b8a2287fb00041e8839107f9113647c88fb0cd10ff60208b5300ea16a465b8a1e87df08e413b82a287d30c3c11d411b826a046a1e8ca5707230e041c843c98abe193423740f384ee0b2204dc09b013203ca1c8c0b700010c5e15c82a2847f010407a41c5871e03d20dcc46d07a103d60128a80816f2ee45ff40ad80560c5a000c0ad016e00041bf81b901ea32c20d3c02515a506060d38b0e816f02dc0e28181000206e40568b0f13e1060605b8181038b00245c64181837202dc1c880ad16ca06044af8a1f168228ca0c0c001037202dc1e3808f008e00440488bdf072202b418b8a41146624944908bc7054612f416781c514b2275c09d823e816f000405680b702ee27c205bc181015a28cc0dc802b00420e4405680b712bd06061c88001037202b40c043b982aa03220e2c15515e106060488183030228cc4928923123e248452a8afb178e10cc152811512be0ee411e84bd00720ef45a286010c062cbc30f86130b1607140e1837906c60d9411783fb07fa13ec16943b9924202444928afb054a060c52a83c702fa06040b28aa900220ee44eb81550196032457b83e304da287c1b18483041a2a721dcc3c7155200d448f892301320ef421984bd168a1804312862d0c3e184c2c285c906f20d8c0e281c302420fec1fe83e705a50e460568a5684f30f140c1809483732664056c381015903d60108ad2815b000405680f504f1069e004800b02ee052c63240f5878e03d40d381b9001200ac0148bc3011e2aa40b28177047a0e441dc83c887230e4450c43c993d6285c4e884330bb906e607a81a703722c3c1dc89eb08662d1431883c908ce28ea0dcca37161e02445ef818308e2) (ReplayFast.packedGroup 6 0x5c422f8a428cbb04341c78c788c9b0e3458f4055841a0152323c3cd177e2dea262c4c5091118f663383cc8c4b33240f545fb80160044031400d8026003403140f1848603c22fcc23d0f8d172e0208c2c8b8f059c5d443dd81a6171c343414784e6051c2e585fa82bb15e40ae427584e22f2c10a4123855202cc13a40dd8a3211d45e740c181ba048c06083dc8bd3009459d80648ac3055416a455980b624422a7cbd118e9130619783290a8d0f9e1d88aae877309941358ace8047008c54f431784ca09ac01483b883f70f9c0fd4269870202da133c381062d06461d8814b05a9056e03a85e50c6201a206bc65d0bf1022e036856080b723bc04585e50c620edc1e7846d126d016602d8059003d022e03a88b30322056c48380d704ce022c47284bf116d022e483815b0322035c133802109820b941db8269121a22f41a082430bd2022a134c26904ca0edc25f88c911763224318863515d62c045458c2908f2153a260c8f7117212fe1c0844d807a1132172c02104d209941198ae884cf0084035828d04ce09940208b07160a0b5403f83a30d561aa458d8cbb0d5a0b9400088f7187e24321ebc38f0d5d035e0ad8915120e070412d8001072623d443b88c9007a0e0434182430b5e16c42d685e70c2a001c310862f169a0d8c1b283d71032316c26084bf09f618a406b8cc287270e041c9419182b6241c0c885591106221c44a800110f6184e1218b288ab3241c0ad81910c2623dc1c380010ab1184e483860d841a30ca2acc8b9180e11361218bd2849f0d1c5234191920e0a4c1468191069a056c27284dd049e23942ac890c849f0a541498001049e01ac015844d160a241c000803505260a340c8834d0c1a0e1c440888510f60d04326460d920e0004149828d069a183413382650fca1f9c3f482e517a622ea306c293051a0d3427284dd048622dc2ac88ba889b241c149828d03220d340ad829507460054302844d049e099c13286ab0d521ab435382e504a230cc442444d920e000455488e5121a08f45dd419180560994134823303ce12bc0f7415b84d20994016864702b608cc24981ee82b7241c32383b10c3e0a54149829702b60104127860d032231c422688e31172236412181670f6d1136323861f02b60104306863d0c4a0a54149828d052e1134464861311c118360a9860c8ccb29dc65c4625920e187c0208035076218941db8cb50b6619e4461463d8c3e056c02089070c7a23d445b86830c5b32d42d9415b91de191c0ad862d051a0a54113888f120e0a5c146864702b6044c106879701de234a316c8e31196220c2cec3850b39056e0ad862c8ca70e145bc46478c8e243a326c2430fd1191e48388ef05260a341a684e509ba15661a085590c87099c13287ef0fe20ba4403463d88f231da316c3f316a9189623c8b348c3f01ac1ac802d1609185e1f98c008a270704289461383822d3a306c293052e099c13581271766323a2f4c26704d605940b3816d11b617a448d411d84d2099408e460587020e144434603887e321a2b0c0410ac117a621f812e8b93124c2ddc03107e60e241b7459d807201a45df8b788b370f8c1c48c00880f117c20384628b2710c41ff458f81322d7a2c3c02716c515861ac80271609157e23683ce8a471c140e887108a2709bc0eb444d91ae235415143fd89be072a0e1c17703850fbe4e9813d13890f4613d802f07a10e561ca823087d300dc5bc43e1976604b21e8c36506c611e41f18cbc84030edc5ee41fd83fa080415142c995ae161c2d085e50b5a187431882c8872310a44b3433588ce26fa18bc0750b4a185c1b285e50c62168430e85ad05922b52163c5ad0c3a0b1a17ac3c10349052604f814901910b4e2368a6485a311b44b542cd82da2ea2164c80f058f14ec40c8ba9150607e43138ac5184109fe1c78c388483054457c422f81aa2e0a0cdc265062d04de03a85e50c6216842d683bb026e200c0cd880e8453190c32e8c508443157417a85730aea206a0ddc3810375070e0a681b683770e0c4b241a5806e2d420c7c27b031d0666661865e831f28f4617418d936605144d3413780ea18345bd411b8596049a078c0750b5216842c585ad01e1042e5f583cc81e32edc04440ed84f6307a075c52f04fe0fd428940d1893212e202fc04100be2dc2046c43f193900061c88a3307a200041c8811b175e287a000c0ed011a03ac08281950001024e29882c88003000403a85a50b32168430e802f015201c41c18039152a2a8456a8053040e084423c83e31822331413d81bf012616041bd80d10b7503ae0788391031a257c4eb83d1011a0e0c024803500260024008800100ea16942cc85a1072201c45508ad500aa014c23c847f08f60f9408582070422082c09b80e901d602c450781ed04c208e417e830f0606049c0dd8471031e27c452a822908662fd20c6c0ed07060e444eb8be900020f4456a8aa108f611fc076808d07220f9411e80750b4a16642d085a90b1600e454980530216084410580eb016209840c68923031e12f411782cb0332053452082d1059a1fda0cccc9b17c210b462e8a54831f27c449182d30f8d06360b2818302ee27c45338a54826f07ac0f6823904ca09dc4928afa8217313c02940ed81e20e444af408d80020f440788391012203b408580a9011a089c1528531057601d42d4807112a2)) (q (ReplayFast.packedGroup 6 0x106402e82f90606219c0cd886d09da0a04061869286df06d423743238092042462242dd89da0b7462a41438286265a14cc5bd12f225cc0998980833712ac024c0490836066a0bac0d9089205d42e785cd0c82181c1ff84d305ad066e02e83030fbe1f7418387e100920be4171819a84fb00ac03d419b8832066a10dc5770fb5078e4d18997090626220a1c9d5027e2822037c32d065601ba024c1e30092017418182f9060e0b8c15e81b50fbe1f743f081430ad62b1c3f141e38092017418182f9060e0b8c3ef87dd0fc2066e3ed857709de192c5f1404980920174181830505f20af428e850703c609f40898287035a0d24230819b04362db409387d50fba1f443cf87d70f6a0d8408b89ee84fb01741838049082a0c0c17c80a9018a09ec1b787d50fb21f743f087d10fae146c1e984f504be14e41b083eb143a293c31c847d0ce1078e024850700ba0c0c15e810908960a1a024c42300ba0b8c18382f90606107c2098049104a1f643f087d10fb6143c27787e30d1a111c1914049857a0a64024835482871f843ef84ef09ea196a024c05d0606107c20981ad021a041402483c309ae092c43b4049857a0174181841f08260c1c0d68105021a065414f804909ae111422e845b0a8210ec13281e304fa050a0f1c28709d61f843ef87db0aee078a26bc29906fe0af407485ff09ae15a426c82870436127c2678a0f0aad17fe4b38a551376149e1dd86468a1f15dc2b6887085eb1f843ef87e30f6a1f6c2b582f489df1f843e887df09da31521d6c3ad074e007a237c32d06a90a3e14783548897088c1f0ca0f01e90f264d2813913c10dc63fe85770fe90d363de85770f810c9e3d485770f590126024808e85eb14d4225832707910b5e19082d685bb312c349428185d631520f1c5270c9e11ba02ec05d057a2ab20edc3a31879030e3408c4c80bb01742ff866e814b1e9c27887ac80df0104536405d80ba0a04061806f069a0cb441282dd172e0af433381e3031a1924052883d104e21644238857109e112c28781da814b19240c6805d0502030c037834d065a209416e8b9707c2029417a83710b8220fc42840a5972e01bc02e82810186192405283e189de13ec42440a5972e0b74412834d065a01bc02e82810186063432483e10f4202943d681db0f610f8642284fb014a0f821b8c85f06e2214c0ed885a8c930af432441db8ae2076a333c06f00ba0a04061879e8c93141c14285ff820a0d4a287c4f109ee216a191c6970645030e0d880c2891b0ad4246428186ae01bc1a6832d104a0d4c0d881b5057a041414082850056141c03e87bb0f521ebc28785c18aee15b442e450f814a298a26dca41070a255a1b8c8531052112c42f405d869a0cb416e805d073a0dc4095405d80ba0dc60d8835280bb06341a6832d00de209402e80a58f521e6c22587b080bb017416e834d065a04ac09382bd18b20a142878507172e0294221829d04ca0a041b8866f17c201bc3d287ad0f521ebc2bb8a5287c3214441d885503b7149c2ff832280bb0b741a6832d024e104c15e8c59050a141c005866f00de209402e81db0225017615e8c59050a143c093800b00ba01f411c881e83b70cb40da807d0f521ebc11c84da80df01bc0c6c1b506a501be0378352817f000c597406f82620d34196829d07c2209416e8b97057a09940828281050a143c037812702562e245f0800b00220e941ce864900fa1f0c0c689d713ba269c05f89e0831b17040c6814503b517064d089a5132e266426b84670826202a0edca471486290405fc46704861faa037c13100de0a0405f83ef005601f403d83990736076c59c801f006a1eec4088817106e199c2e089b2906f2b8c4f846678f76199c4fd89f913fa208e23387f68ccf1eec1ce83990276291c521866708ce1ef240bc9c513ae27744d389df08660eec5a448119456274409d89ea8f8728ac4e8814513211eee1cc839d08bd135e40884d70f86111c3dd44cd899a290a26bc4490896205a1a6c2bd06990f8615e832b069b0d3426b819a817f0af405f83e089b7117441184db106d21062b8885e907f15ac42a481f98b2049c5b6828080df01bc03583ef87de274c4f68139132904f64f88a41027a2662290c51d0a4212e2408c81f102211443de482b947e153452748258a3e0cbc0cd44db8aee298a26bc4d7020a0a121f7c3ef12e604ec4bc43ef828a0fba1f0c28509b6029a17ac83b107e15c442042df87c2049a16ec329182e06b40d882df06520bd457c82dc85eb0e941d382f49047208c412884b08a22152412c44b08922132411c8251046111c41542df857a0ca414284d905bd21de0248a6c90d3043457f4809821a2e9a2a2c06b0fe10bd61ce854482db05b417a480594fa2df2400c4ab08551fde1dd8c67079d09fe111827e875f13141d7454585ba0b7c04f84430a890a3e14c828f044d16d65d485b504011fc601684c507620f0c24447ef81aa2a3a244c35917561222262c39f098909361268a6c8883110c220848e8fd3133c22e415d83a205723f3cc5b0b6a2df23f2c039070a31f23e7cb7d0b6a30aa3e6c3b105a91f1e1068a9281d7124407547b784363292198c09f06610476019811c824713fc091479787862c6225dc47f09751516037854483d3009c249822306de07a45cb8b0c8d0f1124521431d81222f7c18e466782ca) (ReplayFast.packedGroup 6 0x1af2212c3730e8d10463c8856f0f1d0fae517824313690f5e28f853d16590f261d483a3069a0b0406c84d0874b1afc35e85790d59079e25881e6848b29242368a0884270ea41d382c509820d420f2c01d001e005400d86b482bb05741e4800114761a244df41c7874e0e920aec9a502ba296203fc39b001e01fa0ddc5110511057651d81bb142a0f241c081e5148e05740e382118736003c03f830900f905761c081e5148e0e6c007807f00fa1abc18a830f095a12dc25986bf0d521ae4351815d0d7907960dd82e306820d4c0e3c743095a12dc25384b30e961bd43a6874f14d219420b9c20b042207941b18365007a0eec034858d0a9e2f4c31786330a32194412285ad0c3a16640e3866102e6200a037c06f0bbe084a164c381059201ca049cbc7012506ee52c81bb07d60f5c4b543eb879206ec35783b718fe30cc2a7810b096613ec35e8529179a19f21ecc1c1041a1f920ddc35907b206ec1c2895c87b3003c00a8b5687930d6452843b585222b821d5c989018626421d2c01b02520c040974387829a05ee0bd8be086f304e44ea4371900a2bf21b5c0b305590d361608ac6864f0c1c15c8b74864708cc57a431f88aa11ca17ac32d06562ce2179c4f10a550b9606a8bd685bf0e2c58642dd818625a216ac9c5027225e215fc669071e2fda04acb8b01290ab61548c46851b02c4565428592e204e4142897c84eb13f40e88274850b04cc4ba4147822e051a140c2b906060d3a0a3c0af09f20bcc0a34217863e07d4156821684fb10ac212852f090d09ce1dd8c6c81b7009c1c680da827304e44f58139026204fc4f2807101520fbc139894b13e20e3c46f88dd00ea16a42d085e5160216b4318826913de009c1db83cf08ca04342c389a917520594568833906960d2412c820717ed09ce09c815b13e109ae05a827284b714341424221887e04a210dc38516d107961dd838717a90716249838908c103f618985548093012416180fd158d06f62838b4681cb141c15f828681bf039406f41ad860e0d3a0d4c3831845066e0d7808e824f102c1b5402384ca09ac011411995162bb433c40e38d82031e2b986bc811700040458910818b056424540a5814a031c4998921018a241c071835f0c0a046446140e3814a031c49080c5024e181414a829701c5049e0628907052a0a5c09380e31179049e4998119877618f2071c04b0c3d031602d893300020604062811909162aac62f80e28233247446d860512360edc25e846708662f02062c05b078e0004149828d1786060c6408009099e031423887bb00fe01f40ac834f046a06f462f84150826247430282211019031627284dd0aa2118c3f4839d00fe01f40ac8adf046a317c06240c79266248412d80c710ea21e41db8039070a153c03484bd0c6218bc6128aeb0bce2d1430e822d08ea156c29b83790cb213d41ec8654818f056c44740a5926602940128223023a25ec25680c7023200040d3855882330094111897b08f2047408c8127015a090c57788bc824f049c45588bf02eb0efc0784127876e049c1348c8918ce225a093c8bd0c5a2a0a08cc90315de2402063c22309ca13741728553051a0a4c1a7880900b6240c49580c71481031648e8901018e2432052c0a500420314000804116ca022c2ac8b070cda06a416a40e382b208d2062c0c5120d031e1a18642818b24cc46180c311f9029605280c5046e031c03680410d4a2c12063c0750b4216b44618683120d031649988a1113603140618896818b000404588a48187090c3328682814b24cc01380a5018609a448a40c39266240c47c891100022ca4056c243117d0296455889b0726229203dc457066e038c2b484e3080901be19280d3158101762f381c1168a001c08c8bee80930174181830500de0af40248113018e030c0cd82f9060e1f5c3cf87e10fa21f7c0e284f10cb60a02024c04900ba0c0c18282bd014a02b403d80c5157d029602e81ad0186066c0248105024e102c183830305f20c141a48c4505c602940ba81c58fc2086c3ef4175832a0f244fe8be102560ed417a40a5814a0c9c3d7412780920414622805d035a0654061819b06060c1417c830705c61e7c09387f50ff61fcc3dc837108920f244fe8be114c5049e09387b30f7e1f041a682b505b9049e08b8321038a05d4093881c838b2054093c539022e0b5c3048681024e206c40e87cb056a13b42954127864205d43e48813102a0ad42bb852c80df043403740a58f4e1e743d780a50f5a1e8462a864b091901be208805d07d609ec191804906060c1417c827d00de0cb4197832b038a004409341c584fa079403184a3053204ac1d283ab09a101be15e806f00ba0c1418183eb04fa104413d82f905320b7c00881c488470d6c1ac83f68823017418183050f3d01be037835487d7012415e8109157d0a3e2a38b2c818701240618c450212012406182bd03c206d41474127824e0a62061c05d06060c14061879e81b30cac1aa40c380ba0c0c18387e10186066c02e83030fbd030e02e830305f21f44061805d06061f1429c84f700ba0b8c06c82d70c121a041b7c2b50a55036602e8303057a0dbc3da40c38832066c02e830305f221944368867056a14e406c886f0ad6030a06cc41900ba0be4181886704be066c436851505c60af4412841106de07cc435886106420b5c06c8ca28187)))) (q (q (q (ReplayFast.packedGroup 6 0x7be23a85170cc21354628825d04be1c64393873905f22dd2072c5910b7e0dac17282e3032a0d4a067c55d00f602040ae81ef082e1d14255841d0e960d843a1407b8102057419c807b0aba15bc0f78411083a105c25587610eda0d843c3407b8d7e057403d80cf099e112a067c07b088e020420b84ab083a133c0a3407b888e0204067807b082e12d4072841d0956051a072c081081e115407285330842107425582170dee1d543ad87570e72132c27b83d304be03743ae421789960bc41b0871f0dfe1e0c3678773042e1cfa178c71b0df21da436587650e76085e1288519009e035410b41478ec61e241b0876e80f705742bd844b00f61dc425284b309a5033e223815d0af6051c38e86ed096a1bf4128815d08960d741ad84a509661dec3ac8519019e106c28286cd157a034c027873d042f097c10b4147888e040e20e86af082e0204358836109561ae2072c33714dd033e040876709560d843bc408182ba0d64081830f074a051c04080cf01ca07bc17889d5082e136a178c15d01ca124418780cf010215bc39982f1082a1b4a178c3a502ba051c0728103084207be22587530ea215b43a440e5874a1404067830f02620ea41cd8359001e0e8c1ab8551072e1372067c081074a0c3c098800f0036033a040c3a5061e04c4081815d074e0e6c1ac800f0036039417f812d06ae0c44040837908de07bc38385750e1d07be007801b0842116a072c0e502ba051c0f783a5094a12cc3c987610f1615d43bf840f04cb0dcc3ba40e586b205740a381ef07520e9c1d2851d04ca141c5968547061e0bc42248a3f05b603920f7c3a50a3a09942838b2d028e0c3c098810302ba0ea41cd835907461d4c3a8856d0e92039452783970a9a28fa0a3c3a5061e04c408183a706ba0d641ad801b091a051c0f78507157a04b439b89ef022e12cc25286eb0e861d3403d842483df0e941878131001e006c0f780cf9892033a0f7c103091a051c3928751074a0c3c098815d06ba0d641ad882b06322af428281ef0e89123624683a4828f0e941878131001e006c0a384d70836033c271830f0262003c0a3801b074a135c20d80cf06b21ccc0f7876c89af135c1878131028e003c00d80c909c7057418782f106b228fc2718a09068e28ba26bc30f0262051c007801b01921b4c3998415815e135a0a3c3a5061e04c40ae83a706ba0d64007835b0036141c55e812d01ca12942598415028e0de4065840909dd051e1878131028d10561d2815d082a13be27787750ec20dcc3c544ef8af61dc4269c75906070dcc3bd40e5874a0c3c098839b001e006c2108417019603940de8c3b0605115e28683d6874b057422b8103074912de1d3801b025a11540944411882215e42b9879288af134c22b810302ba0d5c188846f0ae61c1a237c2650a1a0f5c188871688af11bc22b44b18a3e14f40528b2c88df0c3c098800f0036033c285810302ba1544237853d096e12c43a44457861e040c1ac835b09de1c9415584f306ae0b8c5ed867f0bee09ac22b874489df05741ac835b0ae6115c187813107360d64007835709ae136c271807d0285138e1878131074e006c271812d09d731cc56144e382620e6c1ac800f09bb01f41bc44db8ede02d439a42ff8a1a14fc17f855289a7057418781030e9e134c098835906b60d5c26d850b07ee137423744db86ae0c3c26d84dd86221c5226dc76b0262003c00d8731019e02d426bc35913a9134e0988359001e006c25b851f0a7a0294596850b0a1a033c3b5873103df02d44ea41e7803a003c0f381ee896f12dc3c085730ef912de2be85750f2112c62b88752861f0c3c248c1030d590c3e34f835902ba12c441584b7061e111c2488233003a003c527899714ea11e40f6c4b503d9111e223815c892312440ae857b06b2287425a84c1094a12cc26981d10dfa1c0437b8373081e1bea269c72d0e5e1c9c1b9840f0e5513063bc84a509661e0c3ad8373081e1dca25bc15d0af6130425b84b506b2287424880150de21c3c291842101ca227425986c512b6013c38444c182ba15e42608715003a003c5f244c1896a12de0ae85790e2912c634f86bf06ae0c5435244a3802a0e8c2678aa889230d741ac8503092d12362808aba88471414211445b882e032a181c35906f108d618586a4828f0e6c007807c8207040c0a38234832f045c0cb89e4846b040c11a835302ba0e9c00d86a50bda0c0c17d830b025a123211ac103058a03642528ac703b5051e10883528207040c16284a5028e084434a8b7503b5051e352810304720074255800f096a2ada081c6a502060d5c081815d07360d6400e800f06b6051c22d832f159a0d3c14082c304722abc11a81ed095a124461b414786b2293c1cd800f002a06340d9807d0cda1afc2a689931482136c05b4103832a0574181830905f60c2c08181af036a1af434f86bf0d561aa434e86a10556051a081c01b06120e9c17d812d06160c0c1a480a506b2003c00a845b0946147c267821106f208dc06487b70205128e37286e30aee1b82246c359001e006c35e86bf0d3e15ac14286c10192121e1618ac688ab1154561446f801e006c0648419019d0de61bc899688b7116c23787810ad61dfa237c5710aee1e4a22dc78f0f2215b43be419b802a0e8c0cd44578a160fda225c4490f2615d43bf44498af615bc3c044478af2) (ReplayFast.packedGroup 6 0x29400a850b07ae035c071815c801f0f8c040800f00360074210807d01950076007801b003a103c055807d07c6035c040815d0d72051c1b085730ebd02ae00d801506b614f4229407d81ae057406380150a1202aa00ec00f07c6006c0cd8426801f035c00d841d081a107c00782af05621b42007c015001e007428486b8803b035c0ae801d0ae612b43c2401d814a00541eb84ad0f11003e00a807d001e02d405986c3019e1b12007c07d015211e400a801d001e02bc39886d10a1a02c437180cf0626096c14482bb03d502be06b815d0ae603640ae80d70ae602ba06cc0a5002a1b1c22b86d4815f005405886c10d3e1aa429e80fc80fb029400a807d0d7a02bc06c83d6815f057406b85730d8101f635e84fb01ae0054295867f0bee18ec62982ed022e1b7c067870c8037057400d80af0d5a01f435b40af802a140405786b681b3143435440d780361ab2057c01b0d5a00542ba80ab89621b0203ec57d0d79006e072801b05720d3c00a801b05720364360866f01ca02ac35880af0d3e0e6c007807d074e0d6c1d1829b065a0cc420386a1080a065c359401b81ae005405586b10a1602bc00d40e581ae005405586b10a1602bc183801b86b2003c1ad801b159e0fda06bc015046a0d4a057c015061a0d5a055c0d70156005429e851f06ba0d6c05284cb09d21aec28485010a1a1ae435e86a90ca222645ed40ab8d820f8c07286b70102035c00a835d06b2066c35e82b5015e142424b84ad0942073435786bb015607dc34285e107060852057c3e301ca1adc04086b90196048c35380af18a2129c35d40af87c6066c35e80150cae19f405786a50d3a0c2c0c6412387c6066c35e80d709e2081c00a832b064e06c435481ad0d3a048c56485dc833706bc04040e5810205742b886bd095612cc06540d78d46005405284a9096a0f240ae86bd01ca035c1eb40e58d82076c2b889c103361ada06bc0150a1a14242548acd099e0b8c186830b0e261c1438186d90e220aac0fc80e501ae189a0d8c1b5152106b635186a903a21ae20cbc4510999045e2788c1881cb13fc13540d9865e06b2067c31506ad02be15b82f2815713c41b7409b8052328202bc22500ad01fe2ec80aa80f7098c04d4049871a07a200ac6bf02ba01fc024801d001e005400d86bd0aee1ad2024c0af083e033c36080d902ca01ec024835301ca17b417d81c70d3a1aac0cb869e81cb01fc38a807b0092133c56382b9069a0a94276807b00920d4c17180af094e12b429587110cfa19fc32b85f701ca1c0462886f281cb148c32882710e5d036603d804901b2045c25b85ed063e1b9a06cc0cf0d8201ec0248ac709462b9435040af80fe01ec02480cf0102029405782c1069a12a406c83550f221e34391832d0652039428a84ed03f21bbc3a084af028e144439a82ab07ba06c2057c07f00f6012408b86a3090e1af427682b5158e0d4c15c869d0a5619fc2fb82e30d521a941568309015e1a7a0d8c4190da901fe040807f082e06be255841d01971ae435783610d6101fe03f84b30d5d01fe03d82c506fe01fc06584ab014a147403d8049019e02041d483a7028e1cd428281bd051d032e03d8049158d01fe1bf807b058a012425580cf010201fc20d8ac7028d01fe03d82c50092033c065807f158e1b52065c37f0956029428e808106ba1364282814704fa2ac203fc07b058a012406c84ab014a147406784b5165a129410982e30d4601fc563878880ff0aa4027827503ea07dc390404980f6085c024841700fe045c06584e508e22ac208bc0cf0d81032e1a482e30366006c20b81b5074e06bc09482c50a3a005420780e7054607cc17086ab01960a0435240cb8036003c06583a70252045c37486c70db60a3439441178036003c065839b00fa0e9c09481b105aa045c35041b184be1b7436b86c30dbe0c8415480d306d6146c2fa407f8366006c00781b501960e6c03e83a7035e04a423283ef03c9012610b80cf074e0d6c1d1804905360a4c197832d065203941a487810e821bbc22f8507080a1cd43bb82e90d0d01260528217058a0d3c02482810422085c255801d001e07b411b4049842e01fc2558081002a0e8c0248131036206ac1828157011e079c38787050e221b1437384f901a6108c38580b306c20d640f180790b4218746058819134d01260678217095607bc162851d07520e9c00e800f00360c6c28384b5094a12cc59681eb0a8e0a1c02480cb0e261c2420483730e1907be00d871709d607ba12ec17f18ad01ee03d86ac842f01ec356815d0d7a15dc067801d001e005400d86b502ba15dc0f28131074e006c0d781b502521a84360869d042e07bc355421784be14e4175832105ae182414584cb099e1aec0fc86a683cb07940d9869e83df0cbc17040cf819e1afc0ae856b0d7906f615c832905f20d42072c3a9074e0a74194828e819f12cc25580cf0f0e02043b083610eda129420482650f15033e255815d0ada1304259815d0ada033c07281bd0ece10243b884a5060506f620b840f0eca0dcc252876881cb1d6420b8754819f05742b680a5019e0b142ae808107c60d843ac84a5096a1d7437b81bd0e4e0394207875681cb0744153815d0ada02041b0875909ea14d41e981ef0b22039413886c905c606320dec51d07520e9c007801b0842141c596854706520be45ec80cb0379)) (q (ReplayFast.packedGroup 6 0x2f4c1e6810b18fe091c31782c708f616b430e801d093600ec0cc8818803f317c02d801f007f0dfc1c08385136a2464653895a803f062c06780d700b6007c4da8919043d007e1db8001118e231446089b1191618c4317863715d6179c30a861d0ba612f45a2855b151600fc216853709ea11ec4d4801f134e0d8c1f286550c52183c32c84390c1208b4234816f03ba0dec573887e803f00ac035814f013e2e4408383310596266c5f781bf003d00fe645862f0c3a18c42f38aeb076e12f45a2855b1516325421a843709ea11ec32a86590c7e08b41bd8377007e0ffa06bc3b70342245c48980d712b5068600088c5118203544a1418b819e062c62f81cd05a600f452783810fce298440785b5003a18c4317816502ce18542d689fb150610fc0fc8bc913be0d8c0fd8364831726f462f81738002293a069c385076e30cc0fb80d282a70e3411f41238762293a090c34718f608f42e5816503160a140d140e783f21844562849a8037048451d83451455001e003801b0756039a051c66515050176084809f02a22c2202ac3c70082016c21f818b0d222c54051401b81ce001c1db80cf12de01544a08001132e22d41c6805b078e264402080cf02e206341e786350c6e2c042e9801b00ba2c3407480ff02222e5434881651316269200dc18d12e625e414c838d008222d402d83cf0c6218dc2e185d3173a26840818b0d01d203fc08881a1172a006a02ec041024501564c4896f076e0e1401c81530bce070465c8bef00ba08f41658979011a268462d8039070a18cc2cc80551321054e1c2863101fb06e44d240e7800e268a051c24d049631bc5cc86690806028c073401b82ca172a003c01b019e03f4003815302e6016c061803d0f9e01ac48581ac82e7016c47f803d00d61f3c0b94153800e054c0d7ca17072628ba0a9c0c3097e2872003c05b144e06bc1d8838d166a28e423c8935007a0edc0e08679048616bc2eb85e704560b2c30b89df169e144c00389fb148a025c2208153025906be01e83b7149e0e043f381af0c6218bc30a85ad0c3a0d8c1b28a83007614ec40c82290c2106be1c083b705a60f2a07ec01b019e016c07e81b3036a0ec459a8479071a01ac1db81b1118e06bc61341b581fa0edc02d8393136a24645f38ca7047a0dfc65c85eb079906ce4d78001143a0ec41c68b35036312bc59e40fd80b624d44de8001149e0e3465340af82a6122a00dc01b019e03f405781b082db03bc0b640af815e0b744aa41b1807a01ac02d8953143a23fc1c287e702e71fc451240fd8036033c07e8172835f11a43f889ba81fb01ac067805b015e224c4a1895b01fa30ac3f8896681fb18c42e1802d076201ac067805b078e06bc4b3889307122e041b6894701fa2e744a541af91261512057c0af0b3218cc03441ad8fe228da057c039070a2de405789d1175a28ba0b9c953143a0ec42ce8b81139d006e06783810036066c01e87e702e6322a00dc0010702254c50b801b135d05ce31881730c2a31a44b4419b80020e4c4de419780162ed20c6c46d134905ce01c8381076e18c431786330c2a18742cc8b3f06ca2fb46048b79090a08ba090c341049d03ee2368a5081b701041c7889d0cea087402d80fb01b5045e2368a2882070f14020805b044a08745c9808e819f033c50340f582ca08f43cb40cf81ea045c0678175135503d608b80cf00ea16842d686831359036e5ca8120819f040c067894f008203d408180cf01b6045c509894f02e20edc50080750b52168405b8c6d02e6119c50a41739422272c478858b0cd608dc25e81c1196a156c65c82310c02120423e8537047a0b2c03d808d0b0228542de815f06ea15b441a84cb107105c61c580410b7612bc55c400f801e07f206fc00f01bd0166007805882bb003c5824147801e2a6200fc00f003d01f61c684930392088c07a8c79166a2ccc1f08c13073a0e7c5cb807d057a0c444cd83f10aca151a07ac38d01e9048e103821d044a09543f684948243016c5c98690822f036c4c0410381b626041348a0881cb29e45b340e38486039206dc11701b6038c0818a06822f045c50340e5859e10cc0b88b770b5e170c2f380e50241040e0818a12822f036c25f8a0881b7036c4d541038c9a030c50040e5800a08aa06dc0e316ca0f1c5d2804101ca016c47980da81fb003c22083ae81cb000450440e3819e253a06cc54d162e01a2037c54f03f20e146198527056601ba06ac3b7070a01a42a78c7f021630cc318862f0c6611d423f8651168a18742cc86590cbe0f545f68c1b0caa191406a859281af01a42a786310c5e2bac2f3861d097a156c5458b45045a2fb429b84f508ea113a069cc7f05de042a067c0cf00d218c42f280751301033e067860d140d033e06780d300d218c45758389197e29aa069cc5f1405032e0658068819f0edc5098a09140e00040348c671355021e01b83bb186a149c1e68bd30412083c318862f15d6179c2d6808701a60c942c181c1097a2fbc26484c70a7213d423e8655000e0f6c5a240cb806e0eec31786330b5a1664044808717fa2dec124824701a617f2063c26104c6160205ac51105760a1a059c2bb03c20a0a058c00f03fe080c00f40af870a1f1a055ca07026a27aa040c045040901f617e8b96803b0edc1008bbd06f5006e0b98c32802b0e0c1c08962801f006c081800f0d62) (ReplayFast.packedGroup 6 0x277c09f8c2b14c201540af805a810f161c4de407b8086001c0378a27043625a2037c3b700de01ec0438089019e26c451b85e3004e015405585aa8113161c4d8408780f60edc4d8858702e2033c23489d1027e16aa03dc3b712aa0e1464c406f8712008c1db806f004e01d463685a708ca174403d80cf08da26fc1e3804102e2323402a829902be016c150829f09be138458880a703960eb202dc04100b6040c03280e9022203fc5ca869102ca067c11b882d04a220c203dc07b076e31b403a85a90cd62c040438389021a161c2d285b90b42162c01389bb137e07042ad8cb517de07742bd8479059626cc12c8b330b760e1c10383e3134e26a40328139013200d40e740878b0e0cd203dc3b700f6033c08b8c6c80f7161c4d7406f82b60edc0378c6d00f60b44067407b80ea16a42d083b718da056c04384290b1619ac4488967097a07042ad8cb519722fbc30084f50a7211e423e823d059616ec13c808d128e00d409c807b16bd021e0ad894280df056c4a94007800e010c011806f12da2614452898d114e03e4306893c80df008c4c88007004601bc30680d50b0e25ba037c0231311010e0688043007a020c1db806f00ea16842d683eb011101be34480750b420edc4838087146e28ec139846508da01bc08680ce810f28ec233827280df16b45d4816506760f0c01384c5010e03d42b3856307da01bc1f8848f18ae036207ac38d10022cca06cc49d08ee19a400982de81a3008c4c880231312030c4d1405787860e34013803d021a11c424480d7073a158c3dd845902ca05fc0c2805707f20afc5d485310b6210ac310836901a20df2043c03d0b5a187404480f5175101be1ce843b091e2cd2021c06f12aa1a24021406f808601bc098867680df010c1c283b700dd010e02180498046268a021c0430092021a06bc3f104f903560118940809304c433b804880df01d409b8a890bca01bc06740438086021e04380c792aa028e1db80f0810f008c49c80c31275010e1c28043032a04dc00e4043870a0edc067804300462644011860d1311010e02180748093008c024860d132101261c28023089a260a021ca890bca01ba01fcb2b0b6500ee0b989bc804700fc01d802300e200740218181137900fe0438071003a19741bf8b1f01f500ee038801d007e021c08080870cba00fc04381cd007611344828909009100fe038801d00460604043803f18be26d201fc03f010e2c7c1bf80c6810f021c1c080d5149e0354043838106fe01c400e838512b604340108ad3014626d206ac07101ca0072063cc5f010f008c038801d0302031c04380d5128606440cd89b481ab021c0118071003a06044d8860d018f021c0118071135e060400e40c586ae1eba05ec14b0915021e038801d089a02f40218909120a021c50b40bd8046113405e819112a902f60d78043889a28e2011c071003a010c011810701ca010a011c043004627ac4a5860d18be27a2011c0d700860edc01180bd018a014e01c84bd076e01a408f86310c5e18cc2a78c25086610dc21a8aeb0c3a031c2cc851908ea156c5f6805309ea1fba062c95512a6047c22680fd079a10cc4a189590c5e259c09d82cf0bf2320205ec023017a031406a40bd8046031404c83b712b204ec13783cd0c6216dc2cd80bc8047008c4e889470c1a273c07e89d3097a03644f040d793f6010c06b809912d228e41ec8c5f144d035601c809903820f642c48a2b0b160b3c1ca80d481af008c4ef404380e2007402189ef01ae293c1db8a2f023e113421980d31369035e085804312b60edc517806918ce035a085c043149d041e555838b10d2077c53540fd82b20c8a072c0c518d5010e038801d01ca010c07e81018cba068207ec1cd089a242448280490cba00ea072c043000203940cd89ae81cb11341c98a1681ab04ec04c81c1059e16142e28b42819300f407240439472000425f89bc807f1134517403b800225542268942804701c41db801d004600ec1f38101007e0dfc1c08c83164a019c51889b7006a081c620403f80e2007401d85610046048c038801d007615841cf8399004605540148001137a010c3178c8a807700fc0118969007628e201fc02302462e04527402380e2007401f8561073e0e640aa8029076e008c06a8381180a010e08085ad0c3a2ea4541853b0cda059411e84990022010c02281b709a2209406440d5804601c400e803f02020f9c051c03d01060fac5e980a306fe31e450e402380e2007401f83e702aa008c06a819b0cba06ca06ac919136a2dc411282f6807f2eb40148071003a05541dc803f01f611344828909145e03544aa40fb87020e144ad403f807e035a069cb73149901be23289f2809300e41c283b7079a2f4c63f810b00de18bc16385b48077153c619820d01a5007e11c8048803b001c00e801f0076250407d862f116a016c03e8c8b132d03ee2d6896f0d06264201dc007003a007c067838501fa25bc1c280cf007a1f9c4d083c3076e18bc31985ad0c3a16642e38ba917da194c4bc816507f225cc52e843f08c60904199401f800e00741db80cf003e088c0208001132e0e3458680e9007606341e7403b9322269431b85d30c6a2c0463d898b02ca08f4348401f800e00740678941000216744cb85c912e50076067818b003e317c00e8381145e03ec3fb401d889a28bc01e87e7076e))) (q (q (ReplayFast.packedGroup 6 0xefc01b8089010e03d45d780db005605fc0c08156810f052c0bd82cb1535021622280fb07060efc07783e9034a165c2ca816b0c2a16b430e836506c62a0c5f981a908f6039a033c0670219020625e82430ab6198c2d68aa3010a150c0b2811a80cf00340448037027604dc0538003878202fc54d8b490046000c218842f06860cfc23f847b02d1003602981030042034457e85a10b5a2ea40b280831506021c11e803d06e204340ad807100ca0034111816e801b0f0c21f8b15071e019c2fd800d022203fc110812f01020a8c16c816281a31a24068402182660454010816e830b055c1ab835302f2201a0b7c16f01110086010806501f50086044802102ae0d0401e83bf004500860448021030308cc01e83bf0d06310400185af040e11e42f381eb037e2e8a099c03d077e0602064c0c301b1026604c813301910606032812b01aa090c33c85b3160231ec0914081893e02020bfc2cf0d1e2a8c33181790ab501ee0aa823307a2186c2cf8b7b00f62ff20bcc54d014d02fe25e8243017d05ce0ba808882e312f458140f981f22a343d540bf878210cc05f8bb082df045406180da826b04d407a415d84721f4a0adc9c701e904fe166810c819704fc081407b81d2032a00bc43b00f5002e00b800a81af0e2406b406f888601ba04ac20d01b90016137800503ad001e0038094827b001c09e401b800e006a045c0070115021e003808682b3001c4924157800e29020a9c0071155053e00388a8829b001c4564143800e267209dc007124504de003891e825b001c49f412b800e25fa094c00712ed048e003899e8243001c4b1411f800e288208ec00714b504660038a34822f001c5164115800e295a086c00714a9042e0038a4a820f001c4ec4103800e275a080c007128903f60038a0481f7001c50540f9800e270a07bc00713e903d600389f081e3001c4b240ed800e286a06fc0071445037600389fe81b7001c50f40d9800e261a06ac007131d034e00388ae81a3019450340038486000c54540cf838a07241f840c78686031a065c207031d02ee5388ada80cb01942c380ba80cb019400380bb13320e2c53584af10d10196003807100c902ee0038a33000e032c08a8a490cba02ec52b40cb9492000403240c7828a2a9205dc9b90c26287a05bc34b06920a8a032ca57146626e41df8064800b001405d40b5983a168434c40ad8906139c1b3409d95f20cc404e819280970a5c14a804b02b9000e08c866300063302055c015173d015602a85ba814f001c52c40a382ae2c2a04aca1f04de275a032c99901e226e200cc4c3016a0192005c0190015024e1038624811b05340954089800e28ca03dc40100f501f61e3831c803f193400f407b878a01f2005c00b00f5021e056890680ff146425d407d83062c8203dc3df01be101202dc05b00f601f452a405b80b6296203ec46b141501ee2368467142101a62e0884110b5017e0c4824c80b7323450a4057830a159c22e405588f229ca017c02f04f6055c07b8bf880a7001c4af4049800e2922022c0071331010e00389b8807f0614339403b8072083433c8a7f0b6201fc0284023807e19e200ec34704ae182c0d1401b9482006c2f98a04800f00740ad8023003a001c0638052800f01242d083b7000e007401180530b4618c4022837f007612f4300842d09260724230888f1126250c1e783f1072201ec02180ce80a7008c4b4404980ea0072007c00f012900ee011801d076e03ec64c4025820a03b2011c00704fe001c00e8023009200ec483838d0446124c29080530272051409f802480a700ec4e840259456033c111810d004a065c0bc403b809204c4011801d000e0e342498b35073a00ec09c8145027e01d406785a100b616b4111810d16a6065c2f48a0f025204b40b282fd175226ca01dc03b000e008c0a989a68093008c003801d076e1ffc1bf822309261484111811d00f9008e0248a2f004600ee01d80a30039012601182670039008e02a8053000e008c0a1804506fe012202ac2690039014e00e8055059228bc0298055800e01141bf8381009201141c0801d076e033c02a8076808b02dc00e403b8076001c111838d09261484499807c804b088c012838f021a2d4c5fb8045069609dc049403b8076293a029cb61003901260d389b480770074133803a803b01240ca801c809301240298385089a0e1400381cd0046227c45180ca80a701240118053132212fc4cb4053800e072402480cf00460edc019849307120db41d0839f134622d445989911282015c4d0882313490126011896f004600044cb804900be0e1400381c9019e008c1db803309260e240e2836d073a22d445888b307e201a4029853300f618d4317854f186625e44d0862b0c3a1264103817717da12e41fd89a50a4a105c233887310c60374228854b0afd017e06780070046017a03dc4710ac62d6202fc8b5116625bc02f894080df053416d812a80b70e340d340558bca18c42af8a508087157c4b54007800e2bbc021835f0046078a021c269000f01545178043000e015402d8023136a01bc06980cf1232293403a80db0b52169c58085d114a20914090406f80de033c03a85e50c6230aa037c919122a03e202dca2f143a086c4ad4055800e010c0378a390086001c0378389004601ec01380750b4e17942e88631010e033c4de893502e2) (ReplayFast.packedGroup 6 0x317c07280fa8017002c00380ef001d002e00f8001009200bc1d8802d000e0e241b6808908f2002c06d402b876a0b0c015401f8002007a017c089068e029a00ac15701120d0c0a282390f3e0054063815d047a06ac01b402b809a044a010c06500a5006e098802a8017083400540038006058a00cc035011900260068008802300d4037400f82060036008800f001a0352007c029175a00a42e4802f0032001c026803f0022036410682370f8a089c160800f0fa500460178019000e013c044801b009e036c0178019000e00e4044820d00ea16942cc805101d216a42ed8b010062013c0388b8107e616ec1cc847903b209b40668011007a08f41298347004100be0008047005d006e00d8048805f00a41f380450b7611e406d806500a629cc106808880330004024800d025600bc029804f01ba006402a404f8002011e2e48048805f00040178048801b00040064027808e2a42005c02704b1000e0058002809701f4001404785ea000a021c1c300050006000800280832f7c001403f8122000a01ecaa9000500ee1e38002806f2ce4001403582ee000a013c5ef0be2175c0ea4025821a10cc07a40178006016c2398b3902ca1ea4098815100e6169c2e8805b02062a1c07d40138006011c0c3808e800b000c05284710026158c0c1833b004a2f0c00b80048027060c19d802517862d6421e843b000b00140094009808a04e40814005808e0024008818308e20cec1e2810f004e0294002402788e2159c02b87bb0826049a009c0130012123c262869b01ad008e08781b6803b124c0198b5a8033025407e400780a6008c00180010092001c04580450716009c036804118be2d943e68b3d194e018401a80c100b1001e044800700a6000c000804900460fcc081400780a6000c020800100920e2c01383c700460fcc06580790b522c042d285b90b4e001c2e883e301ea2dfc0ce801d014d001e08a80530006008c000804907e6032c03c81590b4a16e42d48b0100e2001c0ab817114ea152423c8003000201241c5804100be008c1f9802701160f8c036801905be03a45cc841b0172025c05884b88033000c020805f0116000402480270046081c12a8259047a0ce43488187043208dc00c8124806b0a7c1fe4007800e014a017c3f30045007e62f8048800f000c00380db004a000c02082e3003d001e0e682e3032a014c0018023014a0564000804907e60e2c0dd80070206329c0a08163047620ca015c0770b52162c5d081bf0cd62a2c55384790125008e011802980060096000804880472bcc1c58003004e010425780628043037c5398122801f03541a381228007000c021400d975a0122005c3010c06057a002c06d001d000e08a80050006002c0148025001a020c00180050016008c0108071027a0584015806500a6040c06d80370b1d00ae1c4815700ca11c41e18033038a124c1b683a1073a2c4c025825d007e033c0f8856308b20d5c0bc840b0812210c4108853105e01a402780f08047000c002800b004600a61f9810508e20e2440085ba8047003400280650046009402980370042040c06d81390b1d008e0418003000a002c032803308e20f0c1c481c509260db41d0839d1626012c12e803f019e07c42b184590816102425c849f016e03cc151400b821a002c0068157004202d407a400b8006001401180a307e604141c485bb001612ac2134025804203d2011c021001a00140328025004603d2012c10701f20402011c00d15b20432006c023008a01ac001802d000a0194041804b0019008e001804507622e04001800518be0194081810d0112014c06d83c10075008601080230d120462011c1730043011400180bd000b04540448175000600140228159014a1512006c1590a89001607d810d000a00340298a8d18c10036002800d026a03d434585a101c10036001800d16960e741f98af30716042400280310106027c02e809d019a04c40598ab9006a1fe45be400d81f60014081810d007a0dc2002c003000a2eb402240058042011407d800d000602bc0ab8103021a04fc07785af02da16dc2eb837f180229ac1f18479163e001406d40218042014a006c103021a026407a4003801a000a00dcb6b01b500561a9801b0fa5003634480888007000c00a8045022a008c0068bc502ae02240bf80f48047008c012811701da030c0854025804601940128119024202ac08f4025804601940448053175e036a011c00d020a055418b8471187600bc54b839d162600fc0f84015800601140248023002a055c044802b02190056011800d00ca009408e8119024203dc3d585b10b321864090801500f500960118089021a02fc07a4023822a00940ab800d02aa0194006809f00a600dc044810d0782008c54d82e7010100960068029020a0524136809b07c601940128067023a0464090811f078208340e0867b0baa074a033c0ad01b5000e024800302de0454006833d00360612001c085000600340548143025605340a780d5077e0e0c033812902ce2e6c56e8c0f0b5e16c423f847b04161854310836303522fcc1e98b8700fe188a033c00d028603545d780d902a6034c05083b300ce051a042c00d025a03540a1827f0191019e1fa8c8506ae03aa001c11500060432015c0e301e9000e04481370276029c01e8002801b012408a810302e6019c0068085008a)) (q (ReplayFast.packedGroup 3 0x168401d803f0082012c1488015097a02dc5e3817d008603d2000c089001e000400680fb000e0d1c07787d300561e62000c003001e045400080490916011400b815702b20294006803b007e004400480cb002603ec05b804b006a008a008c03b003e000c00780890022001407d834701de1e8c013879480230004024800f022a122c022801702ae0564052810d077a08dc06780bb004a004402d84730f51005e171814502f20312001c00b047200ec00f800b008a0034001810d026201cc08a80290b4202241808237006612f400d801d02fa08f41ce80f50032005a00fc021000e03ea001c0050005002e00080490016) (ReplayFast.packedGroup 0 0x538001000a043408a800b008a0564052800f00ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17794 : (runProg 6 (evenMask 217) (s17794,get4 s17794 0) p17794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h35 h38 h46 h52 h55 h72 h85 h108 h110 h116 h119 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u118 := (R u120 (R u119 (R u116 Z2886 116) 119) 120)
  have u104 := (R u120 (R u119 (R u116 Z2891 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2892 116) 119) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s17794 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4849 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R (R Z7405 u46 46) u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2197 108),Z3574⟩,⟨⟨Z298,Z5970,Z298,Z298⟩,Z1354,Z2559,Z3860⟩,⟨⟨Z602,(R Z6454 u88 88),Z602,Z602⟩,Z1534,(R u121 Z2973 121),Z4296⟩,⟨⟨Z758,(R (R Z6940 u46 46) u110 110),Z758,Z758⟩,(R u35 Z1819 35),Z3317,Z4672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4919,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1030 116),(R (R Z7543 u104 104) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2268 108),Z3645⟩,⟨⟨(R u65 Z441 65),(R Z6054 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1392 91),(R u120 (R u116 Z2674 116) 120),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R Z644 u5 5),(R (R (R Z6606 u46 46) u104 104) u110 110),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u27 Z1565 27),(R u121 (R u91 Z3040 91) 121),Z4404⟩,⟨⟨(R Z799 u8 8),(R (R Z7022 u46 46) u110 110),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1893 101),Z3372,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5137,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1150 21),(R (R (R Z7706 u46 46) u104 104) u110 110),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u101 Z2320 101),Z3719⟩,⟨⟨Z492,(R (R Z6145 u46 46) u110 110),Z492,Z492⟩,(R u91 Z1425 91),(R u37 (R u21 Z2720 21) 37),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z683,(R (R Z6725 u46 46) u110 110),Z683,Z683⟩,Z1620,(R u121 Z3143 121),Z4512⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7178,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1973 37),Z3441,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5213 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7834 u46 46) u110 110) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2433,Z3792⟩,⟨⟨(R u91 Z555 91),(R Z6282 u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1499 u85 85),(R u121 Z2937 121),Z4164⟩,⟨⟨(R Z722 u110 110),(R Z6858 u104 104),(R Z722 u110 110),(R Z722 u110 110)⟩,Z1726,(R Z3236 u55 55),Z4584⟩,⟨⟨Z924,(R (R (R Z7282 u46 46) u110 110) u128 128),Z924,Z924⟩,Z2112,Z3512,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4858 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R (R Z7447 u46 46) u110 110),Z992,Z992⟩,(R u108 Z2252 108),Z3593⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5998 u104 104),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1358,(R u116 Z2570 116),Z3866⟩,⟨⟨(R u108 Z606 108),(R (R (R Z6471 u46 46) u88 88) u110 110),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1540,(R u121 Z2977 121),(R Z4332 u22 22)⟩,⟨⟨Z764,(R (R Z6953 u46 46) u110 110),Z764,Z764⟩,(R u116 (R u108 Z1858 108) 116),Z3325,Z4692⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1053 21),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u108 Z2274 108),Z3666⟩,⟨⟨Z459,(R Z6069 u104 104),Z459,Z459⟩,(R u27 Z1397 27),(R u120 (R u116 Z2680 116) 120),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z666,(R (R Z6620 u104 104) u118 118),Z666,Z666⟩,(R u91 Z1580 91),(R Z3074 u52 52),Z4436⟩,⟨⟨Z804,(R (R Z7062 u46 46) u110 110),Z804,Z804⟩,(R u101 Z1899 101),Z3378,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5162,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1162 21),(R (R (R Z7742 u46 46) u104 104) u110 110),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2389,Z3739⟩,⟨⟨Z506,(R Z6158 u118 118),Z506,Z506⟩,Z1446,(R (R (R Z2777 u22 22) u38 38) u56 56),Z4084⟩,⟨⟨Z698,(R Z6771 u104 104),Z698,Z698⟩,Z1635,Z3158,Z4528⟩,⟨⟨(R u65 Z866 65),(R Z7194 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R Z2032 u38 38) u56 56),Z3449,(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5462 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u121 (R u91 Z1295 91) 121),Z2444,Z3814⟩,⟨⟨Z565,(R Z6318 u104 104),Z565,Z565⟩,Z1507,(R u121 Z2945 121),Z4204⟩,⟨⟨Z728,(R (R (R Z6871 u46 46) u110 110) u118 118),Z728,Z728⟩,Z1755,(R Z3260 u128 128),Z4604⟩,⟨⟨Z931,(R (R Z7314 u46 46) u110 110),Z931,Z931⟩,(R (R Z2140 u44 44) u46 46),Z3524,(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4876 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R (R Z7474 u46 46) u110 110),Z1006,Z1006⟩,(R u108 Z2256 108),Z3620⟩,⟨⟨(R Z349 u72 72),(R (R Z6007 u46 46) u110 110),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u91 Z1381 91),(R u116 Z2582 116),Z3875⟩,⟨⟨(R u108 Z611 108),(R Z6538 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1544,(R u121 Z2982 121),(R Z4348 u22 22)⟩,⟨⟨Z771,(R (R (R Z6976 u46 46) u88 88) u110 110),Z771,Z771⟩,(R u37 Z1879 37),Z3339,Z4728⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5088 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7649 u88 88) u118 118),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u37 Z2290 37),Z3690⟩,⟨⟨Z472,(R (R Z6077 u46 46) u110 110),Z472,Z472⟩,(R u27 Z1401 27),(R u116 Z2688 116),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z6655 u46 46) u110 110),Z671,Z671⟩,(R u91 Z1591 91),(R u116 (R u108 Z3098 108) 116),Z4460⟩,⟨⟨Z815,(R (R (R Z7112 u46 46) u88 88) u110 110),Z815,Z815⟩,(R u101 Z1938 101),Z3385,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z5175,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1206,(R (R (R Z7758 u46 46) u110 110) u128 128),Z1206,Z1206⟩,Z2401,Z3763⟩,⟨⟨(R u27 Z515 27),(R Z6203 u104 104),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u21 Z1456 21),(R u119 Z2858 119),Z4112⟩,⟨⟨Z703,(R Z6798 u104 104),Z703,Z703⟩,(R Z1655 u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128),Z4548⟩,⟨⟨Z898,(R (R (R Z7232 u46 46) u88 88) u110 110),Z898,Z898⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3472,(R (R (R Z4801 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z5507 u22 22),Z247,Z247⟩,Z1329,(R u108 Z2468 108),Z3833⟩,⟨⟨Z577,(R (R Z6327 u46 46) u110 110),Z577,Z577⟩,Z1516,(R u57 Z2949 57),(R Z4256 u22 22)⟩,⟨⟨Z739,Z6907,Z739,Z739⟩,Z1763,Z3270,Z4624⟩,⟨⟨Z935,(R (R (R Z7371 u46 46) u104 104) u110 110),Z935,Z935⟩,(R u108 Z2157 108),Z3547,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4883 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z7507 u88 88),Z1018,Z1018⟩,(R u108 Z2262 108),Z3639⟩,⟨⟨(R u1 Z411 1),Z6045,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1387 91),Z2594,Z3883⟩,⟨⟨Z637,(R (R Z6548 u46 46) u110 110),Z637,Z637⟩,Z1549,(R u57 (R u27 Z3014 27) 57),Z4384⟩,⟨⟨Z783,(R (R (R Z7010 u46 46) u104 104) u110 110),Z783,Z783⟩,(R u101 Z1889 101),Z3353,(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z5101 u22 22),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R (R Z7675 u46 46) u88 88) u110 110) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,(R Z2299 u46 46),Z3707⟩,⟨⟨(R Z481 u2 2),Z6114,(R Z481 u2 2),(R Z481 u2 2)⟩,(R u91 Z1421 91),(R u116 Z2697 116),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z676,Z6717,Z676,Z676⟩,Z1606,(R u57 Z3112 57),Z4476⟩,⟨⟨(R Z825 u72 72),(R (R (R Z7146 u46 46) u104 104) u110 110),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z1960 37),Z3415,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5182,Z175,Z175⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,Z2429,Z3786⟩,⟨⟨(R u27 Z531 27),Z6238,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1476,(R u121 Z2931 121),(R Z4132 u22 22)⟩,⟨⟨Z711,(R (R Z6833 u46 46) u110 110),Z711,Z711⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z3209 u110 110) u118 118),Z4564⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R Z7267 u104 104),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,(R u57 Z2076 57),Z3491,(R (R (R Z4805 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z5954,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,Z1347,Z2541,Z3841⟩,⟨⟨Z593,(R Z6370 u104 104),Z593,Z593⟩,Z1527,(R u57 Z2953 57),Z4280⟩,⟨⟨Z753,(R (R Z6926 u46 46) u110 110),Z753,Z753⟩,(R u35 (R Z1787 u33 33) 35),Z3277,Z4652⟩,⟨⟨(R u27 Z954 27),(R (R Z7383 u46 46) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,Z3568,(R (R Z4844 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4852 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R Z7408 u118 118),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u108 Z2203 108),Z3575⟩,⟨⟨Z300,Z5974,Z300,Z300⟩,Z1355,Z2560,Z3861⟩,⟨⟨Z603,(R (R Z6462 u88 88) u104 104),Z603,Z603⟩,Z1537,(R u121 Z2974 121),(R Z4316 u22 22)⟩,⟨⟨Z759,(R Z6947 u88 88),Z759,Z759⟩,(R u35 Z1822 35),Z3319,Z4676⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1031 116),(R (R Z7545 u104 104) u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u108 Z2269 108),Z3661⟩,⟨⟨(R u65 Z443 65),(R Z6055 u88 88),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1393 91),(R u116 Z2676 116),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z645,(R (R (R Z6607 u46 46) u104 104) u110 110),Z645,Z645⟩,(R u27 Z1566 27),(R u121 (R u91 Z3041 91) 121),Z4420⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7024 u46 46) u110 110) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1894 101),Z3373,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5155,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1151 21),(R (R Z7718 u46 46) u110 110),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u101 Z2322 101),Z3721⟩,⟨⟨Z497,(R (R Z6146 u46 46) u110 110),Z497,Z497⟩,(R u91 Z1426 91),(R u119 (R u101 Z2738 101) 119),Z4052⟩,⟨⟨Z685,(R (R Z6742 u46 46) u110 110),Z685,Z685⟩,Z1621,(R u121 Z3144 121),Z4516⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7180 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u119 (R u101 Z1998 101) 119),Z3443,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5270,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2434,Z3810⟩,⟨⟨(R u91 Z557 91),Z6294,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1500,(R u121 Z2940 121),Z4180⟩,⟨⟨(R Z723 u110 110),(R (R Z6860 u104 104) u118 118),(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R (R Z1734 u2 2) u33 33) u38 38),(R u119 Z3251 119),Z4588⟩,⟨⟨Z927,(R Z7299 u104 104),Z927,Z927⟩,Z2117,Z3515,(R (R (R Z4812 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4861 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R (R (R Z7462 u46 46) u104 104) u110 110),Z995,Z995⟩,(R u108 Z2253 108),Z3596⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6000 u104 104),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u27 Z1377 27),(R u116 Z2571 116),Z3868⟩,⟨⟨Z608,(R (R (R Z6472 u46 46) u88 88) u110 110),Z608,Z608⟩,Z1541,(R u121 Z2978 121),(R Z4336 u22 22)⟩,⟨⟨Z765,(R Z6958 u128 128),Z765,Z765⟩,(R u108 Z1859 108),Z3326,Z4704⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z7637 u46 46) u88 88) u110 110),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R u108 Z2275 108),Z3668⟩,⟨⟨Z462,(R Z6070 u104 104),Z462,Z462⟩,(R u27 Z1398 27),(R u120 (R u116 Z2684 116) 120),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z668,(R (R Z6626 u104 104) u128 128),Z668,Z668⟩,(R u91 Z1584 91),(R (R Z3076 u44 44) u52 52),Z4440⟩,⟨⟨Z806,(R (R Z7076 u46 46) u110 110),Z806,Z806⟩,(R u101 Z1901 101),Z3380,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5165,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u119 Z1193 119),(R (R Z7745 u104 104) u118 118),(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2392,Z3756⟩,⟨⟨Z507,Z6178,Z507,Z507⟩,Z1447,(R u120 (R u119 Z2837 119) 120),Z4088⟩,⟨⟨Z699,(R (R Z6773 u46 46) u110 110),Z699,Z699⟩,Z1644,Z3169,Z4532⟩,⟨⟨(R Z878 u85 85),(R (R Z7196 u46 46) u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R Z2033 u8 8) u38 38),Z3456,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5473 u22 22),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u121 (R u91 Z1296 91) 121),Z2445,Z3816⟩,⟨⟨Z567,(R Z6319 u104 104),Z567,Z567⟩,Z1510,Z2946,Z4212⟩,⟨⟨Z729,(R (R (R Z6873 u46 46) u110 110) u128 128),Z729,Z729⟩,Z1760,Z3265,Z4612⟩,⟨⟨Z932,(R (R (R Z7337 u46 46) u88 88) u110 110),Z932,Z932⟩,(R (R Z2143 u44 44) u46 46),Z3525,(R (R Z4819 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4880 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u52 52),(R (R (R Z7476 u46 46) u110 110) u118 118),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2258 108),Z3632⟩,⟨⟨(R Z350 u72 72),(R (R Z6008 u46 46) u110 110),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u91 Z1383 91),(R u116 Z2583 116),Z3876⟩,⟨⟨Z612,(R (R Z6545 u46 46) u110 110),Z612,Z612⟩,Z1545,Z2998,(R Z4352 u22 22)⟩,⟨⟨Z775,Z6982,Z775,Z775⟩,(R u37 Z1880 37),Z3341,Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5089 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R (R (R (R Z7661 u46 46) u88 88) u104 104) u110 110),Z1138,Z1138⟩,(R u37 Z2291 37),Z3691⟩,⟨⟨Z475,(R (R Z6078 u46 46) u110 110),Z475,Z475⟩,(R u27 Z1402 27),(R u120 (R u116 Z2690 116) 120),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z672,(R (R (R Z6662 u46 46) u110 110) u118 118),Z672,Z672⟩,(R u91 Z1592 91),Z3105,Z4464⟩,⟨⟨Z819,(R (R Z7122 u46 46) u110 110),Z819,Z819⟩,(R (R (R Z1957 u104 104) u110 110) u118 118),Z3388,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z5176,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z7762 u128 128),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2414,Z3775⟩,⟨⟨(R u27 Z518 27),(R (R Z6210 u46 46) u110 110),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u21 Z1461 21),(R u57 Z2924 57),Z4116⟩,⟨⟨Z705,(R (R Z6800 u46 46) u110 110),Z705,Z705⟩,(R (R Z1656 u88 88) u128 128),(R (R Z3206 u118 118) u128 128),Z4552⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R (R Z7242 u46 46) u110 110),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,(R u57 Z2067 57),Z3475,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z5768,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,Z1330,(R (R (R Z2485 u104 104) u110 110) u128 128),Z3835⟩,⟨⟨Z582,(R (R Z6328 u46 46) u110 110),Z582,Z582⟩,Z1519,(R u57 Z2950 57),Z4260⟩,⟨⟨Z742,(R (R Z6911 u46 46) u110 110),Z742,Z742⟩,(R u35 Z1773 35),Z3271,Z4628⟩,⟨⟨Z936,(R Z7372 u104 104),Z936,Z936⟩,(R u108 Z2158 108),Z3550,(R (R Z4841 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4886 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),(R Z7523 u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u108 Z2265 108),Z3641⟩,⟨⟨(R u1 Z415 1),Z6046,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1388 91),(R (R Z2616 u52 52) u55 55),Z3891⟩,⟨⟨(R Z640 u5 5),Z6550,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1551,(R u57 (R u27 Z3015 27) 57),Z4388⟩,⟨⟨Z784,(R Z7011 u104 104),Z784,Z784⟩,(R u101 Z1890 101),Z3355,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5131,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R (R (R Z7677 u46 46) u88 88) u110 110) u128 128),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,(R u101 Z2313 101),Z3708⟩,⟨⟨(R Z483 u2 2),Z6126,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u91 Z1422 91),(R u37 Z2708 37),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z677,(R Z6719 u88 88),Z677,Z677⟩,Z1608,(R u57 Z3118 57),Z4480⟩,⟨⟨Z826,(R (R Z7158 u46 46) u110 110),Z826,Z826⟩,(R u37 Z1962 37),Z3432,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5190,Z181,Z181⟩,⟨Z1254,(R (R Z7809 u104 104) u118 118),Z1254,Z1254⟩,Z2430,Z3787⟩,⟨⟨(R u91 Z544 91),Z6254,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1483,(R u121 Z2933 121),Z4140⟩,⟨⟨Z714,(R (R Z6842 u46 46) u110 110),Z714,Z714⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3210 u110 110) u118 118) u128 128),Z4568⟩,⟨⟨Z914,(R (R Z7271 u104 104) u128 128),Z914,Z914⟩,(R u57 Z2083 57),Z3495,(R (R (R Z4806 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5958,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1350,Z2547,Z3854⟩,⟨⟨(R u108 Z595 108),(R Z6372 u104 104),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1528,(R u57 Z2954 57),Z4284⟩,⟨⟨Z754,Z6932,Z754,Z754⟩,(R u35 (R Z1788 u33 33) 35),Z3280,Z4656⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7385 u46 46) u110 110) u118 118),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u35 Z2181 35),Z3569,(R (R Z4846 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4856 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R (R Z7426 u88 88) u104 104),Z985,Z985⟩,(R Z2222 u99 99),Z3579⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5986,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1356,Z2561,Z3862⟩,⟨⟨(R u108 Z604 108),(R (R (R Z6469 u46 46) u88 88) u110 110),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1538,(R u121 Z2975 121),(R Z4320 u22 22)⟩,⟨⟨Z760,Z6949,Z760,Z760⟩,(R u35 Z1825 35),Z3321,Z4684⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5066,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1035 116),(R (R Z7552 u46 46) u110 110),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z2271 108),Z3663⟩,⟨⟨(R u65 Z450 65),Z6062,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,(R u120 (R u116 Z2678 116) 120),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨Z647,(R (R (R Z6608 u46 46) u104 104) u110 110),Z647,Z647⟩,(R u27 Z1570 27),Z3052,Z4428⟩,⟨⟨(R Z802 u8 8),(R (R (R Z7026 u46 46) u110 110) u128 128),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u101 Z1895 101),Z3375,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5158,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,(R (R (R Z7720 u46 46) u110 110) u118 118),Z1156,Z1156⟩,Z2382,Z3722⟩,⟨⟨Z499,(R (R Z6147 u46 46) u110 110),Z499,Z499⟩,(R u91 Z1427 91),(R u119 (R u101 Z2740 101) 119),(R Z4064 u22 22)⟩,⟨⟨Z688,(R Z6756 u104 104),Z688,Z688⟩,Z1622,(R u121 Z3149 121),Z4520⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7182 u46 46) u110 110),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u101 Z1999 101),Z3445,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z5318 u22 22),Z191,Z191⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R (R Z7841 u46 46) u110 110) u118 118) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2435,Z3811⟩,⟨⟨(R u91 Z558 91),Z6310,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1501,(R u121 Z2941 121),Z4184⟩,⟨⟨Z724,(R (R Z6862 u104 104) u128 128),Z724,Z724⟩,(R (R (R Z1735 u2 2) u33 33) u38 38),(R u119 Z3252 119),Z4592⟩,⟨⟨Z929,(R (R Z7301 u46 46) u110 110),Z929,Z929⟩,Z2126,Z3517,(R (R Z4813 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4867 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z7463 u104 104),Z1001,Z1001⟩,(R u108 Z2254 108),Z3602⟩,⟨⟨Z343,(R (R Z6005 u46 46) u110 110),Z343,Z343⟩,(R u91 Z1378 91),Z2577,Z3873⟩,⟨⟨(R u108 Z609 108),Z6494,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1542,(R u121 Z2979 121),(R Z4340 u22 22)⟩,⟨⟨Z768,(R Z6972 u88 88),Z768,Z768⟩,(R u116 Z1860 116),Z3327,Z4708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5073 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7644 u88 88) u104 104),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2276,Z3670⟩,⟨⟨Z463,(R Z6071 u104 104),Z463,Z463⟩,(R u27 Z1399 27),(R u120 (R u116 Z2685 116) 120),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z669,(R (R Z6628 u104 104) u128 128),Z669,Z669⟩,(R u91 Z1585 91),(R (R Z3077 u44 44) u52 52),Z4444⟩,⟨⟨Z809,(R Z7079 u118 118),Z809,Z809⟩,(R u101 Z1902 101),Z3382,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5171,Z141,Z141⟩,⟨(R u119 Z1194 119),(R (R Z7754 u46 46) u110 110),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2394,Z3758⟩,⟨⟨Z509,(R Z6201 u104 104),Z509,Z509⟩,(R u21 Z1449 21),(R u120 (R u119 Z2839 119) 120),Z4096⟩,⟨⟨Z700,(R Z6785 u104 104),Z700,Z700⟩,(R Z1653 u88 88),Z3173,Z4536⟩,⟨⟨Z883,(R Z7207 u104 104),Z883,Z883⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3462,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5478 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1307,Z2455,Z3823⟩,⟨⟨Z570,(R Z6320 u104 104),Z570,Z570⟩,Z1512,(R u57 Z2947 57),Z4228⟩,⟨⟨Z733,Z6891,Z733,Z733⟩,Z1761,Z3267,Z4616⟩,⟨⟨Z933,(R (R Z7347 u46 46) u110 110),Z933,Z933⟩,(R u108 Z2145 108),Z3545,(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4881 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1013 u52 52),(R (R (R Z7478 u46 46) u110 110) u128 128),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2259 108),Z3633⟩,⟨⟨Z352,(R Z6018 u118 118),Z352,Z352⟩,(R u91 Z1384 91),Z2587,Z3880⟩,⟨⟨Z618,(R (R Z6546 u46 46) u110 110),Z618,Z618⟩,Z1546,(R u57 (R u27 Z3003 27) 57),(R Z4360 u22 22)⟩,⟨⟨Z777,(R (R Z6986 u46 46) u110 110),Z777,Z777⟩,(R u37 Z1885 37),Z3351,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5097 u22 22),Z88,Z88⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z7664 u88 88) u104 104) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,(R u37 Z2294 37),Z3694⟩,⟨⟨Z478,(R (R Z6080 u46 46) u110 110),Z478,Z478⟩,(R u27 Z1403 27),(R u120 (R u116 Z2691 116) 120),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z673,(R (R (R Z6664 u46 46) u110 110) u118 118),Z673,Z673⟩,(R u91 Z1596 91),(R u57 Z3106 57),Z4468⟩,⟨⟨Z822,(R (R Z7131 u46 46) u110 110),Z822,Z822⟩,Z1958,Z3390,(R (R (R Z4769 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z5177,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z7803 u46 46) u104 104) u110 110),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,Z2418,Z3776⟩,⟨⟨(R u27 Z522 27),(R Z6222 u118 118),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1467 21),(R u57 Z2929 57),Z4120⟩,⟨⟨Z708,(R (R (R Z6823 u46 46) u88 88) u110 110),Z708,Z708⟩,(R (R Z1657 u88 88) u128 128),(R (R Z3207 u110 110) u128 128),Z4556⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R (R Z7251 u46 46) u110 110),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,(R u57 Z2070 57),Z3488,(R (R (R Z4803 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z5879,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,Z1331,(R u57 Z2490 57),Z3837⟩,⟨⟨(R Z588 u44 44),(R Z6338 u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1524 u22 22),(R u57 Z2951 57),Z4272⟩,⟨⟨Z747,Z6922,Z747,Z747⟩,(R u35 Z1775 35),Z3274,Z4644⟩,⟨⟨(R u27 Z941 27),(R (R Z7374 u104 104) u118 118),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2159 108),Z3563,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4887 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1025 116),(R (R Z7525 u46 46) u110 110),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u108 Z2266 108),Z3642⟩,⟨⟨(R u65 Z434 65),Z6047,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1389 91),(R u119 (R u116 Z2621 116) 119),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),(R Z6566 u128 128),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1552,(R u121 (R u91 Z3029 91) 121),Z4396⟩,⟨⟨Z796,(R (R Z7013 u104 104) u118 118),Z796,Z796⟩,(R u101 Z1891 101),Z3357,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z5132,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1148,(R (R Z7681 u88 88) u128 128),Z1148,Z1148⟩,(R u101 Z2316 101),Z3713⟩,⟨⟨(R Z484 u2 2),Z6130,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u91 Z1423 91),(R u37 (R u21 Z2710 21) 37),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z679,Z6721,Z679,Z679⟩,Z1614,(R u121 Z3132 121),Z4488⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7160 u46 46) u110 110) u118 118),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 (R u35 Z1969 35) 37),Z3437,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5191,Z187,Z187⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7811 u104 104) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2431,Z3789⟩,⟨⟨(R u91 Z550 91),(R (R Z6270 u46 46) u110 110),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1494 u85 85),(R u121 Z2934 121),Z4156⟩,⟨⟨Z718,(R Z6847 u128 128),Z718,Z718⟩,(R u101 (R u65 Z1704 65) 101),Z3211,Z4572⟩,⟨⟨Z920,(R (R Z7278 u46 46) u110 110),Z920,Z920⟩,(R u121 Z2100 121),Z3496,(R (R (R Z4807 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5961,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1351,Z2548,Z3858⟩,⟨⟨(R u108 Z598 108),(R (R Z6378 u46 46) u110 110),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1531,(R u57 Z2955 57),Z4288⟩,⟨⟨Z755,Z6936,Z755,Z755⟩,(R u35 (R Z1791 u33 33) 35),Z3283,Z4664⟩,⟨⟨(R u91 Z973 91),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u35 Z2188 35),Z3570,(R (R Z4847 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4857 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z989,(R (R (R Z7428 u46 46) u88 88) u110 110),Z989,Z989⟩,(R u108 Z2250 108),Z3591⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5990,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1357,(R Z2563 u52 52),Z3864⟩,⟨⟨Z605,(R (R (R Z6470 u46 46) u88 88) u110 110),Z605,Z605⟩,Z1539,(R u121 Z2976 121),(R Z4328 u22 22)⟩,⟨⟨Z761,(R Z6951 u104 104),Z761,Z761⟩,Z1831,Z3322,Z4688⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z7554 u46 46) u110 110) u118 118),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u108 Z2273 108),Z3665⟩,⟨⟨Z455,Z6064,Z455,Z455⟩,(R u27 Z1396 27),(R u120 (R u116 Z2679 116) 120),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z665,(R (R Z6618 u104 104) u118 118),Z665,Z665⟩,(R u27 Z1572 27),(R (R Z3073 u44 44) u52 52),Z4432⟩,⟨⟨(R Z803 u8 8),(R (R Z7047 u46 46) u110 110),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1898 101),Z3376,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5159,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),(R (R (R Z7722 u46 46) u110 110) u128 128),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2388,Z3724⟩,⟨⟨Z501,(R (R Z6148 u46 46) u110 110),Z501,Z501⟩,(R u91 Z1428 91),(R (R (R Z2776 u22 22) u38 38) u56 56),Z4072⟩,⟨⟨(R Z694 u46 46),(R (R Z6758 u46 46) u110 110),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1626,Z3155,Z4524⟩,⟨⟨(R u65 Z859 65),Z7192,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u119 (R u101 Z2000 101) 119),Z3446,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5445 u22 22),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u121 (R u91 Z1293 91) 121),Z2443,Z3813⟩,⟨⟨Z560,(R Z6317 u104 104),Z560,Z560⟩,Z1504,(R u121 Z2943 121),(R Z4196 u22 22)⟩,⟨⟨Z726,(R (R Z6869 u46 46) u110 110),Z726,Z726⟩,(R (R (R Z1737 u2 2) u33 33) u38 38),(R u119 Z3257 119),Z4596⟩,⟨⟨Z930,(R Z7312 u104 104),Z930,Z930⟩,Z2137,Z3519,(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4869 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z7467 u104 104) u128 128),Z1003,Z1003⟩,(R u108 Z2255 108),Z3613⟩,⟨⟨(R Z348 u72 72),(R (R Z6006 u46 46) u110 110),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u91 Z1379 91),(R u116 Z2581 116),Z3874⟩,⟨⟨(R u108 Z610 108),(R (R Z6510 u46 46) u110 110),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1543,(R u121 Z2981 121),(R Z4344 u22 22)⟩,⟨⟨Z770,(R (R Z6974 u88 88) u104 104),Z770,Z770⟩,(R u116 (R u108 Z1864 108) 116),Z3337,Z4724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5086,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z7646 u46 46) u88 88) u110 110),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R u37 Z2287 37),Z3689⟩,⟨⟨Z471,(R Z6072 u104 104),Z471,Z471⟩,(R u27 Z1400 27),(R u120 (R u116 Z2686 116) 120),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z670,(R (R Z6653 u46 46) u110 110),Z670,Z670⟩,(R u91 Z1586 91),(R u116 (R u108 Z3092 108) 116),Z4452⟩,⟨⟨Z813,(R (R Z7089 u46 46) u110 110),Z813,Z813⟩,(R u101 Z1904 101),Z3384,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z5172,Z161,Z161⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R (R Z7756 u46 46) u110 110) u118 118),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2395,Z3760⟩,⟨⟨Z510,(R Z6202 u104 104),Z510,Z510⟩,(R u21 Z1455 21),(R u120 (R u119 Z2841 119) 120),Z4100⟩,⟨⟨Z702,(R (R Z6787 u46 46) u110 110),Z702,Z702⟩,(R (R Z1654 u88 88) u128 128),(R Z3181 u46 46),Z4544⟩,⟨⟨Z892,(R (R Z7209 u46 46) u110 110),Z892,Z892⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3463,(R (R (R Z4800 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5480 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1324,(R (R Z2458 u44 44) u46 46),Z3830⟩,⟨⟨Z576,(R (R Z6326 u46 46) u110 110),Z576,Z576⟩,Z1513,(R u57 Z2948 57),Z4252⟩,⟨⟨Z734,(R (R Z6895 u46 46) u110 110),Z734,Z734⟩,Z1762,Z3268,Z4620⟩,⟨⟨Z934,(R (R Z7356 u46 46) u110 110),Z934,Z934⟩,(R u108 Z2147 108),Z3546,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4882 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1014 u52 52),(R (R (R Z7506 u46 46) u88 88) u110 110),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2261 108),Z3635⟩,⟨⟨Z406,Z6030,Z406,Z406⟩,(R u91 Z1385 91),(R Z2592 u118 118),Z3881⟩,⟨⟨Z621,(R (R Z6547 u46 46) u110 110),Z621,Z621⟩,Z1548,(R u57 (R u27 Z3012 27) 57),(R Z4368 u22 22)⟩,⟨⟨Z778,(R (R Z6995 u46 46) u110 110),Z778,Z778⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z3352,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5099 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z7673 u46 46) u88 88) u110 110),(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,(R u37 Z2296 37),Z3696⟩,⟨⟨(R Z480 u2 2),Z6110,(R Z480 u2 2),(R Z480 u2 2)⟩,(R u27 Z1404 27),(R u120 (R u116 Z2692 116) 120),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z674,(R (R (R Z6670 u46 46) u110 110) u128 128),Z674,Z674⟩,(R u91 Z1598 91),(R u57 Z3111 57),Z4472⟩,⟨⟨(R Z824 u72 72),(R Z7134 u118 118),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 (R u35 Z1959 35) 37),Z3413,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z5180,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R (R Z7805 u46 46) u104 104) u110 110) u118 118),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,Z2427,Z3784⟩,⟨⟨(R u27 Z528 27),(R Z6224 u118 118),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1470,(R u121 Z2930 121),Z4124⟩,⟨⟨Z709,Z6829,Z709,Z709⟩,(R (R Z1658 u88 88) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128),Z4560⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R (R Z7266 u46 46) u104 104) u110 110),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,(R u57 Z2074 57),Z3489,(R (R (R Z4804 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z5943 u118 118),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,Z1344,Z2537,Z3840⟩,⟨⟨Z592,Z6362,Z592,Z592⟩,(R Z1526 u22 22),(R u57 Z2952 57),Z4276⟩,⟨⟨Z752,(R Z6924 u104 104),Z752,Z752⟩,(R u35 (R Z1786 u33 33) 35),Z3276,Z4648⟩,⟨⟨(R u27 Z945 27),(R (R Z7376 u104 104) u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2168 u110 110),Z3564,(R (R Z4843 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4888 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,(R (R (R Z7540 u46 46) u104 104) u110 110),Z1029,Z1029⟩,(R u108 Z2267 108),Z3644⟩,⟨⟨(R u65 Z437 65),(R Z6053 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1391 91),(R u119 (R u116 Z2627 116) 119),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z643 u5 5),(R (R (R Z6605 u46 46) u104 104) u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u27 Z1558 27),(R u121 (R u91 Z3038 91) 121),Z4400⟩,⟨⟨(R Z798 u8 8),(R (R Z7015 u104 104) u128 128),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u101 Z1892 101),Z3359,(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z5135,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 Z1149 21),(R (R Z7691 u46 46) u110 110),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u101 Z2317 101),Z3718⟩,⟨⟨Z488,(R Z6138 u104 104),Z488,Z488⟩,(R u91 Z1424 91),(R u37 (R u21 Z2719 21) 37),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z682,(R Z6723 u104 104),Z682,Z682⟩,Z1615,(R u121 Z3138 121),Z4492⟩,⟨⟨Z830,(R (R (R Z7162 u46 46) u110 110) u128 128),Z830,Z830⟩,(R u37 (R u35 Z1971 35) 37),Z3439,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5192,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7816 u104 104) u118 118) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2432,Z3791⟩,⟨⟨(R u91 Z554 91),(R (R Z6272 u46 46) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1495 u85 85),(R u121 Z2936 121),Z4160⟩,⟨⟨(R Z719 u110 110),(R (R (R Z6857 u46 46) u104 104) u110 110),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1712,Z3234,Z4580⟩,⟨⟨Z922,(R (R (R Z7280 u46 46) u110 110) u118 118),Z922,Z922⟩,(R u121 Z2106 121),Z3508,(R (R (R Z4810 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5963,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1353,Z2558,Z3859⟩,⟨⟨(R u108 Z600 108),(R (R Z6380 u46 46) u110 110),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1533,(R u57 Z2956 57),Z4292⟩,⟨⟨Z757,(R Z6938 u104 104),Z757,Z757⟩,Z1818,(R Z3285 u56 56),Z4668⟩,⟨⟨(R u91 Z977 91),(R Z7403 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2193 u44 44),Z3572,(R (R Z4848 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17794 ok17794)
